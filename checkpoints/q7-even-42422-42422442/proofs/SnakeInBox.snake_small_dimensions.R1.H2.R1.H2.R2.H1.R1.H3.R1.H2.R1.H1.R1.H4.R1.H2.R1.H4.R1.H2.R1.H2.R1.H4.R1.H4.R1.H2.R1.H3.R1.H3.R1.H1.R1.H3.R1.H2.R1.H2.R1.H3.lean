import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 8781496949281563050026) (lf 57349)) (node (lf 11142328842320922066958) (lf 139651802185806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418185) (lf 1144052852273938490) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 8781587002582412951560) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 110512261111943) (lf 1335354) (lf 1099005860212703288) (lf 110512261111943)) (node (lf 65424767508519) (lf 1117024659184746608) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007643) (lf 950373879980359692) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 7231979437793722482700) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1144019871287656606) (lf 1117024659587399792) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443613413) (lf 950362886877184042) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529086) (lf 9445534687845413175316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 131952670539816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996939) (lf 1135043453861691438) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 1153051261945249900) (lf 16846250155) (lf 16846250155)) (node (lf 3473693) (lf 9003074047650059616292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3260777) (lf 9003074050948594499626) (lf 1335435)) (node (lf 133602945179827) (lf 12886196376) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 9298077857433082495048) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 6567779557548658819084) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 16913031292) (lf 8707746011679214305340) (lf 11476770955)) (node (lf 66524279136309) (lf 109961766567982) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1004406080526581774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956185305) (lf 8781713105571002810380) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84122707067016) (lf 138551552901244) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681079912863791333380) (lf 1080956277062320168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 950362887414054962) (lf 16040911015) (lf 16040911015)) (node (lf 70927023841393) (lf 9445831925420820168724) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 57728185999399) (lf 100067638165556) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531337228) (lf 1116998272784728116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104127590605) (lf 6272532570977943535624) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375405) (lf 855775192826708006) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9445579740334361378866) (lf 9463472261)) (node (lf 64324987412517) (lf 138548666662958) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 950350789967396872) (lf 680007) (lf 680007)) (node (lf 139104933028083) (lf 8560036924712169029644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593105863866925062) (lf 92369916772392) (lf 9445804925813288452156) (lf 9961593105863866925062)) (node (lf 94905178124558541550600218) (lf 900819991636017206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 1062965520469164052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1144052860663513322) (lf 8781451897892126474254) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 87421577519247) (lf 1573016) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503843527) (lf 900818886352863278) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 950373883201585212) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751857) (lf 6936777502612443775012) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3959808043) (lf 138550679928886) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 9372026952319524274228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 6936741458422261956616) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 1062952873400696888) (lf 11208302727)) (node (lf 99517816152213) (lf 109961363914810) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 1044957718224109576) (lf 1630359) (lf 1630359)) (node (lf 9298276040563618513108) (lf 7010564465713276665868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 138551552622716) (lf 9003056057440805912656) (lf 1220629)) (node (lf 16912982196) (lf 113262583857230) (lf 16912982196) (lf 16912982196)) (node (lf 8929278100447367282850) (lf 1153037514090479652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 7674584206371291693076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 13691502668) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 139646432919598) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 1062965523690389572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 7231970443788607258660) (lf 3350935) (lf 3350935))) (node (node (lf 7315365925) (lf 16913006716) (lf 7315365925) (lf 7315365925)) (node (lf 113813078204559) (lf 9372062982216054931510) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 1152996279987929096) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424585) (lf 9002812842170206535722) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 7674701312056231444522) (lf 155655)) (node (lf 1966248) (lf 139652204838996) (lf 1966248) (lf 1966248)) (node (lf 114912858317001) (lf 1117005970171428942) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248952559) (lf 9445795890026731372552) (lf 17248952559) (lf 17248952559))) (node (node (lf 110512261243017) (lf 1572931) (lf 1153051255569743928) (lf 110512261243017)) (node (lf 93696104730989123407855638) (lf 1144050654995529848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1062965519932293132) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 8781505939988143390732) (lf 2039929) (lf 2039929))) (node (node (lf 3691175943) (lf 100066497347638) (lf 3691175943) (lf 3691175943)) (node (lf 12953575613) (lf 1144050655398183032) (lf 12953575613) (lf 12953575613)) (node (lf 16443547813) (lf 950367284923760682) (lf 16443547813) (lf 16443547813)) (node (lf 141304358887615) (lf 1098959680723943444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875314855) (lf 12080021550) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 7527091336166825705524) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 5460866824533992112136) (lf 7584194661) (lf 7584194661)) (node (lf 3195173) (lf 765703199876530214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 936846584397103154) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 136350046290040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308436063486623812) (lf 9372062994310682837068) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16846315699) (lf 7674584201973245181964) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 13087522968) (lf 8560226102284798001212) (lf 13624270987)) (node (lf 11511308765289750364200) (lf 136350046027822) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138553297895628) (lf 1062965520066510862) (lf 138553297895628) (lf 138553297895628)) (node (lf 1121531563521933528) (lf 9445831921022773657612) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118757524684936) (lf 1144030866671910996) (lf 118757524684936) (lf 118757524684936)) (node (lf 125907840344261) (lf 9150485872852442087464) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 116011093688376) (lf 1908841) (lf 1908841)) (node (lf 8658083953) (lf 6567806592340562624548) (lf 8658083953) (lf 8658083953))) (node (node (lf 57727112224777) (lf 116560312827956) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 8855337974269622157364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416012) (lf 8781289765007005958152) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506479) (lf 7010609516003201613862) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 9445588747533616136242) (lf 10000375941)) (node (lf 64325524332597) (lf 105565197107252) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777875) (lf 950357387037261832) (lf 1777875) (lf 1777875)) (node (lf 139104664576181) (lf 9445480640251838119948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927828394254614662) (lf 100066498166838) (lf 9002893917958615629886) (lf 927828394254614662)) (node (lf 4094124085) (lf 1116992773750194230) (lf 4094124085) (lf 4094124085)) (node (lf 1876163) (lf 1004396186398179364) (lf 1876163) (lf 1876163)) (node (lf 70926889492541) (lf 7010609502809062080526) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459926) (lf 14228324436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 1116991671687872558) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 1062965523153518652) (lf 136904835915945) (lf 136904835915945)) (node (lf 1157564759124410608) (lf 8707664933691781955620) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11476942986) (lf 13825065018) (lf 11476942986) (lf 11476942986)) (node (lf 8707854107422429315212) (lf 1116992771199549494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 8560054936911655288840) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506491) (lf 9002947947960004640806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 936853181466918968) (lf 13355835527)) (node (lf 134702859460773) (lf 138548666662970) (lf 134702859460773) (lf 134702859460773)) (node (lf 729173) (lf 1004392886252634124) (lf 729173) (lf 729173)) (node (lf 9298262528114529304756) (lf 855760899175546892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704687637) (lf 107214463729710) (lf 9445795942803289505896) (lf 5704687637)) (node (lf 69823216705591) (lf 139650862923902) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 116009617260582) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 6936723450620822208532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229469349) (lf 16644292728) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668971721) (lf 136352327729198) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052578913616040) (lf 1071979320820219984) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211529) (lf 8781496945983028166692) (lf 3211529) (lf 3211529))) (node (node (lf 34637770743847) (lf 116561655005256) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 136352327729210) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 8560136001704948105224) (lf 62129856913489) (lf 62129856913489)) (node (lf 3490125) (lf 882798990016839722) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9445588743135569625130) (lf 1204357)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (node (lf 114912791199944) (lf 1135023667215827028) (lf 114912791199944) (lf 114912791199944)) (node (lf 17248952557) (lf 7010402336126691033100) (lf 17248952557) (lf 17248952557))) (node (node (lf 900812294652502150) (lf 13826023502) (lf 7674701321951836094524) (lf 900812294652502150)) (node (lf 105015642742935) (lf 105564391850024) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1152998479011405836) (lf 2056415) (lf 2056415)) (node (lf 70926621024313) (lf 8707745985290935238668) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282175639) (lf 1116999922186387510) (lf 12282175639) (lf 12282175639)) (node (lf 140750441922748) (lf 1080956277062221864) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 1044957720505810986) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 8560136008302017871892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035920284480454790) (lf 13422362670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 105565196337204) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 630578718380752904) (lf 8389501005) (lf 8389501005)) (node (lf 3326245) (lf 7674611237864660615206) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1098976173398360114) (lf 2483101701)) (node (lf 33538930286643) (lf 954855490180513832) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406084) (lf 9298276037806919712880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64329148440629) (lf 9002749775282748817420) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1155085) (lf 13087801496) (lf 8707908141265799938108) (lf 1155085)) (node (lf 1405189058262892584) (lf 900818892124389428) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1056849) (lf 950349691261059092) (lf 1056849) (lf 1056849)) (node (lf 8523849851) (lf 6936723447322287325198) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579283) (lf 1144050657881211000) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 9150539916047970631720) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 122609505796152) (lf 66528037642281) (lf 66528037642281)) (node (lf 8658034801) (lf 7231889378995314442276) (lf 8658034801) (lf 8658034801))) (node (node (lf 15637749927) (lf 139650057355316) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 8855355988668131672116) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 6936714436824497684488) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506485) (lf 8707709970787567370278) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 9445777898717966041138) (lf 13221666949)) (node (lf 33538661720085) (lf 100065759150134) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 1004406080123928584) (lf 1777815) (lf 1777815)) (node (lf 139104933028021) (lf 7010528436916257636364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 12886237342) (lf 9003074061943710777406) (lf 1204243)) (node (lf 8389107771) (lf 109961766567994) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 122606552809508) (lf 1892547) (lf 1892547)) (node (lf 14020102025499227553852) (lf 8707709957593427836942) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 303139) (lf 17046896766) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 954863182198259758) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1099000917242314812) (lf 136904835899593) (lf 136904835899593)) (node (lf 1157563659344281792) (lf 846766893926121508) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 128654337392778) (lf 16912449594) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028331806735) (lf 1116998272918945846) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 9445498652451324379144) (lf 140203773452495) (lf 140203773452495)) (node (lf 3350935) (lf 9445795906519405789222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 1294403) (lf 1153025966801928248) (lf 1122313)) (node (lf 1098981675319574692) (lf 131954281480304) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368585) (lf 950357387305697292) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 1152998479011184652) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 12885450798) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732696719070832541742) (lf 1080976071359070284) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7315693605) (lf 1044951123167608870) (lf 7315693605) (lf 7315693605)) (node (lf 9335178535360133824700) (lf 7231889370199221420052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026913085091496068) (lf 98967321215016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 1144024264971190318) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1071984269629177960) (lf 7449960491) (lf 7449960491)) (node (lf 3162383) (lf 9445588739837034741796) (lf 3162383) (lf 3162383))) (node (node (lf 61027123585067) (lf 139651399532616) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 1080973869248479290) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 9445579717244617195528) (lf 70926084186193) (lf 70926084186193)) (node (lf 3211601) (lf 1071950177184972842) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 8707908131370195288106) (lf 1204359)) (node (lf 92484965266054652776169490) (lf 10604445742) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131955422757064) (lf 1135043458425127032) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248952529) (lf 666609714423037964) (lf 17248952529) (lf 17248952529))) (node (node (lf 2885804043) (lf 16107724912) (lf 9002866895261339729980) (lf 2885804043)) (node (lf 1107989974220161174) (lf 98966650126382) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 950352989393338382) (lf 1728667) (lf 1728667)) (node (lf 113643749955258445145505848) (lf 8707800028486463782924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 136352529055802) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1071979318270083114) (lf 15638257863) (lf 15638257863)) (node (lf 9445881518900173848766) (lf 9445579723841686962196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31338833174565) (lf 16107044910) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1080962874132086836) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 7674476113383164837896) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309863) (lf 801731996895559718) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8560136024794692288562) (lf 4630618117)) (node (lf 33538661834789) (lf 12886147118) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 1004379691844468744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 6936723446222775697420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13691363466) (lf 136350381834360) (lf 8781713131959281877052) (lf 13691363466)) (node (lf 34638576115755) (lf 1135006072748081204) (lf 34638576115755) (lf 34638576115755)) (node (lf 827459) (lf 116008409301012) (lf 827459) (lf 827459)) (node (lf 16980599027) (lf 8560054940210190172174) (lf 16980599027) (lf 16980599027))) (node (node (lf 499733) (lf 1245230) (lf 499733) (lf 499733)) (node (lf 8412670172895966150788) (lf 9372062974519473537064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 129757338239032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002305) (lf 8781415881189735350308) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 128104447385737) (lf 112162400469046) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629957) (lf 8855392017465150701620) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 6936723444023752441864) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211577) (lf 7674701309857208188966) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 855787287454646328) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 954863186761908278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827015) (lf 1004410478170505224) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 8707628891700623392780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403111059) (lf 131952335372400) (lf 9445669822222513602628) (lf 10403111059)) (node (lf 139101174472885) (lf 131951999451194) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925283) (lf 1044957720103157796) (lf 1925283) (lf 1925283)) (node (lf 139105067245757) (lf 6272631656766815633428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351843) (lf 12215107638) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 113254932627502) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 1062972120357503038) (lf 136905372803241) (lf 136905372803241)) (node (lf 3219847) (lf 1071946878650089508) (lf 3219847) (lf 3219847))) (node (node (lf 4093992973) (lf 13825998926) (lf 4093992973) (lf 4093992973)) (node (lf 12322920481182758518798) (lf 9298077847537477845046) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1144046262788374734) (lf 846751500763332616) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3227973) (lf 7010564482205951082538) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989886728839174) (lf 12080930868) (lf 1098992666072973368) (lf 1188989886728839174)) (node (lf 34638441930803) (lf 918844285347528776) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564270233) (lf 1004406080392364044) (lf 14564270233) (lf 14564270233)) (node (lf 16712130791) (lf 8560136003903971360780) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 138549404860462) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117023) (lf 1144027565653999694) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 1071979318001647654) (lf 15906709733) (lf 15906709733)) (node (lf 14093889002893577470062) (lf 7010564470111323176980) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 1117009263874179118) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1071986468652433516) (lf 15906726059) (lf 15906726059)) (node (lf 3277077) (lf 8707908128071660404772) (lf 3277077) (lf 3277077))) (node (node (lf 61026049777679) (lf 136353133035596) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 1135039055815114810) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323242064) (lf 7674728314962298044424) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490133) (lf 7231970447087142141994) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9002857878166480322602) (lf 90117)) (node (lf 16174817449) (lf 131955623329876) (lf 16174817449) (lf 16174817449)) (node (lf 7583965261) (lf 954873085050912840) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 9002947931467330224136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 92919001325701) (lf 1597498) (lf 1153049056546455608) (lf 92919001325701)) (node (lf 34638307680295) (lf 1135039057694261360) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558312546783019034) (lf 1004417075508805644) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 17114783927) (lf 7674701295563557027852) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087049461892) (lf 878301994975412276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650863194270) (lf 1135039058096914544) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906676933) (lf 1004406082405629994) (lf 15906676933) (lf 15906676933)) (node (lf 141304358985975) (lf 846758097833099284) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1144050653250650158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 1153052361456877678) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 9445795905419894161444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3309929) (lf 9445795908718429044778) (lf 1597579)) (node (lf 133602945163411) (lf 109961767223368) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 9371864833728054919240) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 738667308461096972) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 17046986878) (lf 8781532987974186729532) (lf 13624254603)) (node (lf 66524279136297) (lf 112160789856302) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832804045) (lf 1004407180038225934) (lf 14832804045) (lf 14832804045)) (node (lf 9445854497302812360920) (lf 9003074034455920082956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972861642219094152) (lf 139651064529022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115941660810297348) (lf 927847087629516840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 950367285460631602) (lf 16577781927) (lf 16577781927)) (node (lf 8658083965) (lf 6272640672762163413028) (lf 8658083965) (lf 8658083965))) (node (node (lf 57727112241161) (lf 12080070708) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 1135012671294242868) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 6936615357632695353352) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457325) (lf 936839987327336486) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 7674701316454277955634) (lf 10000343173)) (node (lf 64324987412501) (lf 139648178307118) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 1004393985495842824) (lf 974919) (lf 974919)) (node (lf 136905641320661) (lf 8707610877302113878028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113810124955787) (lf 10940039214) (lf 9445831947411052724284) (lf 113810124955787)) (node (lf 94905178115550791936065562) (lf 918834390145531958) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892581) (lf 1098994317488193556) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 846754799298215950) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 13423018056) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 918833285130780718) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 1004417078730031164) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224751809) (lf 7010564478907416199204) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3959775243) (lf 139650191573046) (lf 3959775243) (lf 3959775243)) (node (lf 8117504253868195217548) (lf 9372062981116543303732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361574202983892762670) (lf 7010528434717234380808) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3391803) (lf 8707745999584586399782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 1071960072789655608) (lf 13355786375)) (node (lf 134702322573477) (lf 112160387203130) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 1062965519663857672) (lf 2023575) (lf 2023575)) (node (lf 9298276040563618513076) (lf 8707664920497642422284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704425491) (lf 139651064250494) (lf 9445777915210640457808) (lf 5704425491)) (node (lf 138551351550132) (lf 116561118740564) (lf 138551351550132) (lf 138551351550132)) (node (lf 1876069) (lf 1153044111160246308) (lf 1876069) (lf 1876069)) (node (lf 139104664527037) (lf 8707601874500905631764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557105701) (lf 13825720398) (lf 3557105701) (lf 3557105701)) (node (lf 114912455598217) (lf 109964048269358) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 1153037516237963332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3449251) (lf 7674692301558441803812) (lf 3449251) (lf 3449251))) (node (node (lf 7315169293) (lf 17047224446) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 113262583201850) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084202605) (lf 7010609499510527197192) (lf 70926084202605) (lf 70926084202605)) (node (lf 3195211) (lf 9445534699940041080874) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8560145027595900534826) (lf 77978150488493595035746308)) (node (lf 1966272) (lf 136355548954736) (lf 1966272) (lf 1966272)) (node (lf 132505178595533) (lf 1144027567935701070) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 9445831918823750402056) (lf 16175194321) (lf 16175194321))) (node (node (lf 756688309476966532) (lf 1597632) (lf 1153052355081388088) (lf 756688309476966532)) (node (lf 93696104730989123407757334) (lf 1144052854018785404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 1062972117002059788) (lf 2056413) (lf 2056413)) (node (lf 70926621122665) (lf 9002866868873060663308) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 105565331415094) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744829) (lf 1144052854421438588) (lf 141300197744829) (lf 141300197744829)) (node (lf 15369543845) (lf 950373881993625642) (lf 15369543845) (lf 15369543845)) (node (lf 140204578889967) (lf 1153002877057695764) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127005875298439) (lf 12214255662) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772278987) (lf 9150404814656219037748) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 6051162634893771505672) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1044932977064607794) (lf 1089541)) (node (lf 1089970077883973778) (lf 138549069545596) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544182333624451366932) (lf 9150666037728258162766) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9224480056519836713138) (lf 8560027917512914272268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 10939990062) (lf 8707800054874742849596) (lf 11476885643)) (node (lf 1405189058262908980) (lf 138549069316142) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827023) (lf 1062972117136277518) (lf 1827023) (lf 1827023)) (node (lf 1153058410315186392) (lf 6272631653468280750094) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 118757524668552) (lf 1135039060579942512) (lf 118757524668552) (lf 118757524668552)) (node (lf 125908377215173) (lf 9150503887250951602216) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 122608163455032) (lf 66527500754985) (lf 66527500754985)) (node (lf 70926889590897) (lf 765702100364902436) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 57728185999369) (lf 131953475846196) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 9298059832039456702516) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 6936642379230459625480) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522863) (lf 7231970444888118886438) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 8707800049377184710706) (lf 11074117765)) (node (lf 31339638464533) (lf 900818891721736244) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 116007603994632) (lf 1827033) (lf 1827033)) (node (lf 134706483601589) (lf 6567806579146423091212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113259295359110) (lf 107214598815798) (lf 8707800055974254477374) (lf 113259295359110)) (node (lf 68723570860085) (lf 1135007172259708982) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 950357388916310052) (lf 1876131) (lf 1876131)) (node (lf 68727329366077) (lf 7231970431693979353102) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581552459918) (lf 16107372656) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 1144013269854748718) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 1062972120223285308) (lf 128108608430249) (lf 128108608430249)) (node (lf 1157564759124410560) (lf 8781451909986754379812) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15704875170) (lf 14227767354) (lf 15704875170) (lf 15704875170)) (node (lf 8707854109071898083468) (lf 927847088569040950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058063) (lf 8707628889501600137224) (lf 132507192058063) (lf 132507192058063)) (node (lf 3522875) (lf 8707908129171172032550) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3277185) (lf 1062953972912341048) (lf 11208417415)) (node (lf 134702859460757) (lf 139648178307130) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 950350790235832332) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040562678857908) (lf 1044912086343680012) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 100066497314862) (lf 9445804950002544263272) (lf 10182981059645083369476)) (node (lf 69823216705583) (lf 918844285750181960) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 122606687027238) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 6567806583544469602324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905424130181) (lf 16912728188) (lf 125905424130181) (lf 125905424130181)) (node (lf 119311039013001) (lf 138551351017518) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 1153044114113036368) (lf 1925227) (lf 1925227)) (node (lf 3260681) (lf 9002857874867945439268) (lf 3260681) (lf 3260681))) (node (node (lf 25841409253391) (lf 131954818023496) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 138551351017530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084202577) (lf 8707709954294892953608) (lf 70926084202577) (lf 70926084202577)) (node (lf 3359055) (lf 936842186350592042) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 9002893906963499352106) (lf 1335429)) (node (lf 32439284441139) (lf 139654620758136) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080978823360118984) (lf 1117024661869101168) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177937) (lf 8707502790911056789516) (lf 16175177937) (lf 16175177937))) (node (node (lf 900812294652502148) (lf 14228414548) (lf 8560145037491505184828) (lf 900812294652502148)) (node (lf 135802505322663) (lf 927833892818894888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1153044109549633548) (lf 1826971) (lf 1826971)) (node (lf 113643749955258445950943320) (lf 8781532961585907662860) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10671546515) (lf 112161125400634) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 1116985074618056744) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1062965521945559082) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106334) (lf 8707709960891962720276) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322021408760414342) (lf 13690830894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 900818886352912436) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 6936606350433440595976) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162407) (lf 8560054953404329705510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 1153019369732112434) (lf 4630585349)) (node (lf 31339638579237) (lf 98966247473198) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 9372063014101892137072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 9445471633052583362572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 630797) (lf 116559172534356) (lf 8781695117560772362300) (lf 630797)) (node (lf 34638710399027) (lf 954862087652933684) (lf 34638710399027) (lf 34638710399027)) (node (lf 193522637144144) (lf 1004392886789505044) (lf 193522637144144) (lf 193522637144144)) (node (lf 8389615675) (lf 8781397854696597929998) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 1144052856904466556) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 9298239969427482083368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 127557509644344) (lf 66527500509225) (lf 66527500509225)) (node (lf 14167680482238421467248) (lf 7674611236765148987428) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 128104447402121) (lf 12214288438) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960662733) (lf 9150503893848021368884) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856929839) (lf 7674584199774221926408) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408183) (lf 8781496947082539794470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 9003074055346641010738) (lf 13221798021)) (node (lf 64325524299813) (lf 105565331324982) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 950363984107126792) (lf 1728711) (lf 1728711)) (node (lf 136905641205973) (lf 7231889365801174908940) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 13087801502) (lf 9445795919713545322558) (lf 3422724115)) (node (lf 499765) (lf 112160789856314) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 950362886474530852) (lf 1892515) (lf 1892515)) (node (lf 141304224768245) (lf 8781496933888400261134) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 319523) (lf 11275583528) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 1116992771199516718) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1153037515701092412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162371) (lf 855774093315080228) (lf 3162371) (lf 3162371))) (node (node (lf 4093992997) (lf 17046683706) (lf 4093992997) (lf 4093992997)) (node (lf 12322920481182758551622) (lf 1135012671428460598) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372026984762366017742) (lf 801715504221143048) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3547567) (lf 9003083055948826001446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 1597598) (lf 936856480001851448) (lf 1188972292462395396)) (node (lf 1098981675319574676) (lf 136352327991416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885013) (lf 116007872430092) (lf 16711885013) (lf 16711885013)) (node (lf 8523800631) (lf 7010609501709550452748) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 131952334995502) (lf 99516071190661) (lf 99516071190661)) (node (lf 1432213954964668462) (lf 1135019266887614540) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 7852564549) (lf 1044957720237375526) (lf 7852564549) (lf 7852564549)) (node (lf 9445872510601273245884) (lf 9002776801278559600660) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8412526037914533249156) (lf 100066832859176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 1117004865827602478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1099005866588143720) (lf 16040960235) (lf 16040960235)) (node (lf 3293455) (lf 8707800041680603316260) (lf 3293455) (lf 3293455))) (node (node (lf 61026049810447) (lf 113263388508236) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 1117002666804314170) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084153425) (lf 7674701293364533772296) (lf 70926084153425) (lf 70926084153425)) (node (lf 3375445) (lf 1098971775351849002) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 9003056036550084984874) (lf 1335431)) (node (lf 92487031319406406334308386) (lf 98966650945588) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 1144050657679884408) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 8559955859918876213260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5033517067) (lf 16644333688) (lf 9445588753031174275132) (lf 5033517067)) (node (lf 1107986125593821334) (lf 100066161770542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 1004396184921784334) (lf 2056395) (lf 2056395)) (node (lf 113643749955257345633878072) (lf 9445669791436188024844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6715326495144419672198) (lf 139648916504634) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 819747495050919976) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1098994318964588586) (lf 15638257831) (lf 15638257831)) (node (lf 9408965512754617893054) (lf 9003056024455457079316) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 16643981358) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1116991671687921716) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 8559919828922833928200) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326247) (lf 6936777503711955402790) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 8707709977384637136946) (lf 2483200005)) (node (lf 33538661834773) (lf 112160387203118) (lf 33538661834773) (lf 33538661834773)) (node (lf 729171) (lf 1004380791356112904) (lf 729171) (lf 729171)) (node (lf 112434676557187077582389300) (lf 7010510422517748121612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112159649513604) (lf 138549405089916) (lf 9003074060844199149628) (lf 112159649513604)) (node (lf 94902964506261946789871642) (lf 1144013272002838580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942183) (lf 950362885400789012) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 9002776797980024717326) (lf 16980599019) (lf 16980599019))) (node (node (lf 499725) (lf 12080840756) (lf 499725) (lf 499725)) (node (lf 13893181639) (lf 9372080988917983051816) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 134155384815672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304358969585) (lf 9002776810074652622884) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637749897) (lf 116560447045686) (lf 15637749897) (lf 15637749897)) (node (lf 121509793800333) (lf 9371900851529957670964) (lf 121509793800333) (lf 121509793800333)) (node (lf 61029808201775) (lf 7674593206973476683784) (lf 61029808201775) (lf 61029808201775)) (node (lf 3277113) (lf 8707718977986822127654) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 882808885621522488) (lf 2617319431)) (node (lf 103915996995749) (lf 1080963976328511542) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023647) (lf 936823494854443016) (lf 2023647) (lf 2023647)) (node (lf 139104664461493) (lf 8781415867995595816972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 131954482856048) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 12886450356) (lf 136350046027834) (lf 12886450356) (lf 12886450356)) (node (lf 1990851) (lf 1062965521542905892) (lf 1990851) (lf 1990851)) (node (lf 139105067180221) (lf 6567779561946705330196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 1294394) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 116553870164014) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 1071979319612260414) (lf 132506789159081) (lf 132506789159081)) (node (lf 3285391) (lf 1098968476816965668) (lf 3285391) (lf 3285391))) (node (node (lf 7315365931) (lf 14228652116) (lf 7315365931) (lf 7315365931)) (node (lf 114912858300559) (lf 8855392018564662329398) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788341966) (lf 936823494652919816) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3260741) (lf 7674647268860702900266) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188989886728839172) (lf 13087703092) (lf 1153035862406725688) (lf 1188989886728839172)) (node (lf 31339772796967) (lf 1144026465739718732) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 950363984375562252) (lf 16711884953) (lf 16711884953)) (node (lf 16712130743) (lf 8707709956493916209164) (lf 16712130743) (lf 16712130743))) (node (node (lf 810731505810817156) (lf 138551552344110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551833759) (lf 1080980469405581396) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 950357389318963242) (lf 16443580645) (lf 16443580645)) (node (lf 14093889002893577470014) (lf 7674647256766074994708) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 30239321546759) (lf 112161460944936) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 1117024657037197358) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1099008065611399276) (lf 16846282987) (lf 16846282987)) (node (lf 3293461) (lf 8781695104366632828964) (lf 3293461) (lf 3293461))) (node (node (lf 61027123585039) (lf 138552156323916) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434569) (lf 1144046255204073530) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 8781532959386884407304) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539285) (lf 7674692304856976687146) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 9445579735936314867754) (lf 155653)) (node (lf 1573032) (lf 136353669906516) (lf 1573032) (lf 1573032)) (node (lf 7583965257) (lf 1135017070146060360) (lf 7583965257) (lf 7583965257)) (node (lf 16175194349) (lf 9445669789237164769288) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187370117) (lf 1572899) (lf 1071986461069115448) (lf 110511187370117)) (node (lf 93694038668630720082395158) (lf 1144046256949018736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 1044951121422778380) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 8560145011103226118156) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087250813060) (lf 98966985719860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1144019871287656606) (lf 1144046257351671920) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 950363986388828202) (lf 15906676901) (lf 15906676901)) (node (lf 141304358985967) (lf 936830091722686484) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 1144052852273938478) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 1153055659186454644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 9445831934216913190948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3342697) (lf 846774590507515954) (lf 1335443)) (node (lf 819754100241744018) (lf 112160790478924) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403045515) (lf 17047249022) (lf 9002893916859104002108) (lf 10403045515)) (node (lf 66524279119913) (lf 113260301500462) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353237) (lf 1004417075643023374) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 9445795892225754628108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118757524684948) (lf 1117004870861127756) (lf 118757524684948) (lf 118757524684948)) (node (lf 97926681115943859833552900) (lf 1135012670488936488) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1044951123972915250) (lf 15503777959) (lf 15503777959)) (node (lf 70927023808625) (lf 747687701855387684) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 31338833158153) (lf 12886376500) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 7527172400960118521908) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399416036) (lf 7010402333927667777544) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506477) (lf 1062940778772758566) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 8707718984583891894322) (lf 11074084997)) (node (lf 33538930286629) (lf 819754098428919860) (lf 33538930286629) (lf 33538930286629)) (node (lf 974871) (lf 950352988990685192) (lf 974871) (lf 974871)) (node (lf 136905641320629) (lf 8781397853597086302220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113810124955783) (lf 98966986539060) (lf 7674728344649111994430) (lf 113810124955783)) (node (lf 1548349) (lf 927841589400289334) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1153037513016737812) (lf 1925349) (lf 1925349)) (node (lf 70926889558125) (lf 1044913185855307790) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 105014031999119) (lf 13691453516) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 954862082686615598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 1044951124644003900) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224686273) (lf 7674647265562168016932) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7181131819) (lf 1572922) (lf 7181131819) (lf 7181131819)) (node (lf 8707800064226900869260) (lf 105565330554934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 7231889363602151653384) (lf 140203907735787) (lf 140203907735787)) (node (lf 3440955) (lf 9002893904764476096550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 1098981670956531768) (lf 10134610055)) (node (lf 134702322573461) (lf 131951596798010) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 1004380791624548364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618382004) (lf 9445534683447366664204) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46732801122323) (lf 92369915953192) (lf 9445831958406169002064) (lf 46732801122323)) (node (lf 1564735) (lf 131954281529456) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437)) (node (lf 139104664395965) (lf 9002749779680795328532) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414891845003001860) (lf 14228373588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 113262583201838) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 1044957723055947856) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3383707) (lf 8560136017098110894116) (lf 3383707) (lf 3383707))) (node (node (lf 7315365901) (lf 112163608428616) (lf 7315365901) (lf 7315365901)) (node (lf 131405532684431) (lf 116561118134330) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 7231970428395444469768) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244363) (lf 846770192461004842) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 8707718980185845383210) (lf 1106053)) (node (lf 16107700392) (lf 138554572243056) (lf 16107700392) (lf 16107700392)) (node (lf 132505178595529) (lf 1080980471687282772) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177961) (lf 6051171644292049518604) (lf 16175177961) (lf 16175177961))) (node (node (lf 900803497552822404) (lf 13423370312) (lf 1153055653616320568) (lf 900803497552822404)) (node (lf 105015642841255) (lf 92369580310568) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 1071979316256817164) (lf 1810587) (lf 1810587)) (node (lf 70926621122617) (lf 9445588726642895208460) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10671562903) (lf 107215270101046) (lf 10671562903) (lf 10671562903)) (node (lf 17248559295) (lf 105564390932520) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 1004417077522071594) (lf 1892455) (lf 1892455)) (node (lf 140204578889919) (lf 7010609506107596963860) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 819747502366670982) (lf 475182) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 9297978767246163886132) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 6124949611188743929864) (lf 8389533805) (lf 8389533805)) (node (lf 3260709) (lf 7010528451209908797478) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3244399) (lf 1062947375842525234) (lf 872488965)) (node (lf 1089971177395601554) (lf 139648581173374) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308436063486623764) (lf 9150666041026793046100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 8707601870102859120652) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 98966986489908) (lf 8781587031169715273788) (lf 13624500363)) (node (lf 11511308765289750364200) (lf 139648580960302) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2089183) (lf 1071979316391034894) (lf 2089183) (lf 2089183)) (node (lf 1153058410180968664) (lf 6936714440123032567822) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 8855364989270316662824) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 116011227922488) (lf 66527500738601) (lf 66527500738601)) (node (lf 8658067577) (lf 6936741473815424745508) (lf 8658067577) (lf 8658067577))) (node (node (lf 11342766245) (lf 136351522422836) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 9371846808334429126708) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135039063399366860) (lf 7674512142180183867400) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3162419) (lf 7674692302657953431590) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8707908135768241799218) (lf 13221601413)) (node (lf 64325255864357) (lf 1116991673835913268) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 122604673761288) (lf 1777863) (lf 1777863)) (node (lf 139104933028069) (lf 765688906225369100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113260302033034) (lf 10940039226) (lf 9002947961154144174142) (lf 113260302033034)) (node (lf 499771) (lf 1144014371514466358) (lf 499771) (lf 499771)) (node (lf 1925351) (lf 1004400584444756004) (lf 1925351) (lf 1925351)) (node (lf 14020102025499227619436) (lf 7674692289463813898254) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 999903581552427150) (lf 16644243576) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 44535120437257) (lf 100059450884142) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1071979319478042684) (lf 136905372803301) (lf 136905372803301)) (node (lf 1157564759124345024) (lf 9002812838871671652388) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 128654337392778) (lf 16107044922) (lf 128654337392778) (lf 128654337392778)) (node (lf 1695823) (lf 954868686333313078) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8781415865796572561416) (lf 140203907735759) (lf 140203907735759)) (node (lf 3211583) (lf 9445777892120896274470) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13356032135) (lf 1597592) (lf 1071961172301299768) (lf 13356032135)) (node (lf 134702322458773) (lf 109964048924744) (lf 134702322458773) (lf 134702322458773)) (node (lf 729161) (lf 950352989259120652) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 1062926485121597452) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 10939220014) (lf 9445831973799331790956) (lf 99516071190675)) (node (lf 69823216672815) (lf 954873082769211464) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852630117) (lf 950362886608748582) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345000124) (lf 765693304271880212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810740302977712260) (lf 17046945918) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035209) (lf 139650862661678) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1062977069569114216) (lf 7449976939) (lf 7449976939)) (node (lf 3293449) (lf 9445579732637779984420) (lf 3293449) (lf 3293449))) (node (node (lf 61026049810471) (lf 136352864600136) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 139650862661690) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 8781496930589865377800) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 1044928579018096682) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 9445615764733333897258) (lf 1597573)) (node (lf 63225878470707) (lf 139654889193596) (lf 63225878470707) (lf 63225878470707)) (node (lf 131955422773452) (lf 1135039060378615920) (lf 131955422773452) (lf 131955422773452)) (node (lf 17248952553) (lf 6051198665889813790732) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 14228676692) (lf 8707718990081450033212) (lf 1138699)) (node (lf 855784546461073558) (lf 1080956280149770280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 1004392886386851854) (lf 1728715) (lf 1728715)) (node (lf 113643749955258445950943288) (lf 9002893890470824935436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671546503) (lf 131952334995514) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 1134999473395974184) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1062972119015325738) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099733975230) (lf 8781496937186935144468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981061849222) (lf 13825065006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 918833285130829876) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 7010393326728413020168) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211559) (lf 8707628905994274553894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 7010609522600271380530) (lf 1409392645)) (node (lf 31339638579221) (lf 100065759117358) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 9372081028500401651824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867061) (lf 6272640659568023879692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9463480452) (lf 131952335323248) (lf 9003056046445689634876) (lf 9463480452)) (node (lf 34638710399019) (lf 1080962877219536948) (lf 34638710399019) (lf 34638710399019)) (node (lf 843877) (lf 950350790772703252) (lf 843877) (lf 843877)) (node (lf 8523833403) (lf 765690005736996878) (lf 8523833403) (lf 8523833403))) (node (node (lf 86871821664394) (lf 1294488) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412634141899923931268) (lf 9372026945722454507560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 127558314950712) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304359002361) (lf 8560054952304818077732) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11342749833) (lf 12886392886) (lf 11342749833) (lf 11342749833)) (node (lf 121510062301325) (lf 9298077846437966217268) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574799) (lf 8707601867903835865096) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424567) (lf 9002857875967457067046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 9445795913116475555890) (lf 7231862348606289805445)) (node (lf 64325524299797) (lf 900819991233364022) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 1004407179635572744) (lf 2023635) (lf 2023635)) (node (lf 136905641205941) (lf 7674611223571009454092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 112163273556044) (lf 9003083069142965534782) (lf 10403094675)) (node (lf 8389107765) (lf 113260301500474) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1004406082002976804) (lf 1990891) (lf 1990891)) (node (lf 141304224768237) (lf 9445579720543152078862) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 352291) (lf 1294382) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 12885377070) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 1153044112770859068) (lf 128108474212521) (lf 128108474212521)) (node (lf 3187075) (lf 936838887815708708) (lf 3187075) (lf 3187075))) (node (node (lf 2885984269) (lf 13423345736) (lf 2885984269) (lf 2885984269)) (node (lf 12322785372643846045710) (lf 7527172402059630149686) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1144046262788374758) (lf 6936777487219280986120) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3178821) (lf 801734195918815274) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 1335342) (lf 1098986069003108408) (lf 9740205152082650513412)) (node (lf 1098981675319459988) (lf 138551351246972) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564368537) (lf 122604942196748) (lf 14564368537) (lf 14564368537)) (node (lf 16712130803) (lf 7231970430594467725324) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108257235077) (lf 136350381572142) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691372703) (lf 1144026466142371916) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564517) (lf 1062965521677123622) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 801722101290909716) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 11274764328) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 1144026463994478638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1153049062116687976) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 8781587017975575740452) (lf 3178773) (lf 3178773))) (node (node (lf 34637770711055) (lf 116561923440716) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 1080977167783411770) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991999184976) (lf 8707718961494147710984) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3391829) (lf 1153014971685601322) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 9445777894319919530026) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 100066162573366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 1144052856703139964) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 9002677717688710758412) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 16644595832) (lf 7674728343549600366652) (lf 9597722763)) (node (lf 1107989974220062870) (lf 10603675694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 122605076414478) (lf 1663131) (lf 1663131)) (node (lf 141303956283625) (lf 8707908114877520871436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 113262583201859) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1153037514493132842) (lf 16577847527) (lf 16577847527)) (node (lf 2105473) (lf 9003074038853966594068) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 16912449582) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1135006070465839156) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 9002641686692668473352) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162411) (lf 8707664934791293583398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 8781496953679609561138) (lf 4630683653)) (node (lf 64325524299827) (lf 131951596797998) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 950340894362599432) (lf 729159) (lf 729159)) (node (lf 112434528969722038816768052) (lf 7231871351402665394188) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13691363460) (lf 138551552573564) (lf 9445795918614033694780) (lf 13691363460)) (node (lf 94905178124558541550665770) (lf 100066161803318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 950367283447365652) (lf 942187) (lf 942187)) (node (lf 17114816755) (lf 801718802756026382) (lf 17114816755) (lf 17114816755))) (node (node (lf 4093812749) (lf 12215058486) (lf 4093812749) (lf 4093812749)) (node (lf 15503794375) (lf 819754091852234798) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 1004407183125233724) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304358969537) (lf 9445498667844487168036) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1044928033423917192) (lf 131953610063926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 9150666023434607001652) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 8707610875103090622472) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309881) (lf 8781505954281794551846) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 936852081955274808) (lf 2617368583)) (node (lf 103915996995733) (lf 1116992773347541046) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826967) (lf 950373879711924232) (lf 1826967) (lf 1826967)) (node (lf 139104664330421) (lf 9445498654650347634700) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013756563) (lf 136352529367160) (lf 9445795923012080205892) (lf 12013756563)) (node (lf 138551351550132) (lf 138549069316154) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990819) (lf 1062972118612672548) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 738671706507608084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 1573022) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 131948912001070) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 1153037515835310142) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293443) (lf 1153011673150717988) (lf 3293443) (lf 3293443))) (node (node (lf 7315218445) (lf 16107700336) (lf 7315218445) (lf 7315218445)) (node (lf 114912858267791) (lf 9372026953419035902006) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 1062924286098341896) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3293509) (lf 8560090984400371990570) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 1062977062656868408) (lf 92919001325703)) (node (lf 34638441930791) (lf 1117009266021957716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018828214424) (lf 1004407179904008204) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 17114783987) (lf 8781496932788888633356) (lf 17114783987) (lf 17114783987))) (node (node (lf 954846693886673028) (lf 139648916504622) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935550622) (lf 1117009266424610900) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241477) (lf 116009885696042) (lf 15638241477) (lf 15638241477)) (node (lf 14093889002893577404478) (lf 8707664924895688933396) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 88858040197222780681601030) (lf 113260972589096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 1135039055815114798) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819)) (node (lf 3375389) (lf 9445777891021384646692) (lf 3375389) (lf 3375389))) (node (node (lf 11142112669538808283150) (lf 139651667968076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965263) (lf 1135043453861691450) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188991568) (lf 8560226073697495678984) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3359063) (lf 8560136020396645777450) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 7231979454286396899370) (lf 90119)) (node (lf 16107700392) (lf 138552693194836) (lf 16107700392) (lf 16107700392)) (node (lf 12396716465226540220488) (lf 1144024269400817736) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194345) (lf 8707908112678497615880) (lf 16175194345) (lf 16175194345))) (node (node (lf 110512261111941) (lf 1573027) (lf 1099008059235991608) (lf 110512261111941)) (node (lf 93696104730989123407855654) (lf 1135043455740772472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 1044957718492545036) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 8707718963693170966540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237015) (lf 107214463778868) (lf 1237015) (lf 1237015)) (node (lf 139650796011678) (lf 1135043456143425656) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443547845) (lf 1004407181917274154) (lf 16443547845) (lf 16443547845)) (node (lf 141304358985919) (lf 1062930883168108564) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 100616656707719) (lf 139649252048936) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 819754092120686644) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1153055659991761012) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 6567806593440074252326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3195245) (lf 855781789896474674) (lf 1597587)) (node (lf 1089971177462849698) (lf 131951999778928) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135043605) (lf 9372062992111659581512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 7010501415318493364236) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 10940039320) (lf 9445615774628938547260) (lf 11476787339)) (node (lf 1405154423445291048) (lf 131951999451182) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16980353229) (lf 1044957718626762766) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284696) (lf 9445804899425009385484) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972861642219094152) (lf 1144026468625399884) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747322053) (lf 1144019869743693864) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 1062965522482430002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658083961) (lf 6936723459416915230756) (lf 8658083961) (lf 8658083961))) (node (node (lf 57728185999397) (lf 109963242962996) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 7822320306140008218676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 7674485120582419595272) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3457327) (lf 1153012772662345766) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8781505960878864318514) (lf 13221568645)) (node (lf 33538930286613) (lf 98966247522356) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557378146326) (lf 1004396184519131144) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 139104664576213) (lf 9002758782482003574796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86871016292486) (lf 107214464598068) (lf 8707746012778725933118) (lf 86871016292486)) (node (lf 4094124085) (lf 1080963976731164726) (lf 4094124085) (lf 4094124085)) (node (lf 1990885) (lf 950352990869733412) (lf 1990885) (lf 1990885)) (node (lf 70926889558077) (lf 1071934784022183950) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 999886538786652302) (lf 13825671246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 1080962874132037678) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1044957721713770556) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956250817) (lf 8560090981101837107236) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 90068884532267569981440010) (lf 13422362682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 1080963973643714614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090831) (lf 7674611221371986198536) (lf 132507192090831) (lf 132507192090831)) (node (lf 3473723) (lf 8707800042780114944038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 1153024867290284088) (lf 11208351879)) (node (lf 103915996881045) (lf 136349643374650) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 950340894631034892) (lf 1777753) (lf 1777753)) (node (lf 9150688575524852891828) (lf 846753699786588172) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5704425477) (lf 98966985670702) (lf 9003074085033454960744) (lf 5704425477)) (node (lf 34638576148527) (lf 136352328040568) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852597349) (lf 1004396186532397094) (lf 7852597349) (lf 7852597349)) (node (lf 139104127525053) (lf 9445471637450629873684) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517145063557) (lf 16107421808) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 131954281152558) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 1062972121565462608) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178761) (lf 8707709969688055742500) (lf 3178761) (lf 3178761))) (node (node (lf 1351139265865924620) (lf 113263120072776) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8781650092566125297862) (lf 131954281152570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202601) (lf 7674692286165279014920) (lf 70926084202601) (lf 70926084202601)) (node (lf 3457357) (lf 855777391849963562) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 9002866885365735079978) (lf 1138821)) (node (lf 16107700392) (lf 139654083887216) (lf 16107700392) (lf 16107700392)) (node (lf 132505178579145) (lf 1117009268706312276) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 6936615359831718608908) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 900812293645844612) (lf 13691805772) (lf 7231979464182001549372) (lf 900812293645844612)) (node (lf 135801968418983) (lf 92369580408872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1098994316951322636) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 7674728317161321299980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 1116992774085738550) (lf 10268893319) (lf 10268893319)) (node (lf 17248559293) (lf 927833887449923624) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 1044951123436044330) (lf 7449944167) (lf 7449944167)) (node (lf 140204578824383) (lf 7231970434992514236436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1035927981128999074) (lf 1572910) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 9371765743541136310324) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 6272523563778688778248) (lf 7584194637) (lf 7584194637)) (node (lf 3309861) (lf 7231889380094826070054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3260783) (lf 1071954575231483954) (lf 1409359877)) (node (lf 1482805) (lf 810740302104395816) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9298239993616737894484) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 8781388846397831544844) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 100066498117686) (lf 9445669817824467091516) (lf 7453250302387237781643)) (node (lf 1405189058262908968) (lf 98966650175540) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1826975) (lf 1153044109683851278) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 8707601871202370748430) (lf 2056315) (lf 2056315))) (node (node (lf 483355) (lf 1135043458626453624) (lf 483355) (lf 483355)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 116011630624824) (lf 66528037642313) (lf 66528037642313)) (node (lf 8658067569) (lf 7010528450110397169700) (lf 8658067569) (lf 8658067569))) (node (node (lf 11342766217) (lf 138550545711156) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323589) (lf 7822338320538517733428) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 8560136018197622521894) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 9003056040948131495986) (lf 11074183301)) (node (lf 64325255864341) (lf 1135006072345428020) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 950362884595482632) (lf 2023641) (lf 2023641)) (node (lf 139104933028053) (lf 6936741460621285212172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113260302033030) (lf 13087522874) (lf 8707908142365311565886) (lf 113260302033030)) (node (lf 8389107771) (lf 12886196282) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 116009483042852) (lf 1990887) (lf 1990887)) (node (lf 14020102025499227619388) (lf 8560136005003482988558) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8191210140077751713934) (lf 16912679036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745221) (lf 105565330522158) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 1098994320172548156) (lf 132506789388489) (lf 132506789388489)) (node (lf 1157564758855909568) (lf 9445534696641506197540) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 128654337392778) (lf 16643981370) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523139599) (lf 1080969475899916342) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773485263) (lf 9002776794681489833992) (lf 140203773485263) (lf 140203773485263)) (node (lf 3277119) (lf 9003074048749571244070) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7305658333200028598407) (lf 1335454) (lf 1098982770468175928) (lf 7305658333200028598407)) (node (lf 846776247694688404) (lf 112163072180300) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 991321) (lf 1004396184787566604) (lf 991321) (lf 991321)) (node (lf 8523817079) (lf 1071933684510556172) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 12886237230) (lf 9445831974898843418734) (lf 117108257235091)) (node (lf 1432179320012849198) (lf 1144024267119116360) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7315693637) (lf 1004406082137194534) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513899808129212) (lf 6936741465019331723284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026919682362613922) (lf 11274666024) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262142083443769540) (lf 1117002666804314158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1062977070374420584) (lf 7315742763) (lf 7315742763)) (node (lf 3326217) (lf 8707718976887310499876) (lf 3326217) (lf 3326217))) (node (node (lf 34637770743823) (lf 138551887888456) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 927851479636181050) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 9002857859474782650376) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457359) (lf 1062942977796014122) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 8707800044979138199594) (lf 1138823)) (node (lf 63225878437907) (lf 92369581178920) (lf 63225878437907) (lf 63225878437907)) (node (lf 131955422773448) (lf 1144046259633373296) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175145169) (lf 6567707499954620760076) (lf 16175145169) (lf 16175145169))) (node (node (lf 1006739467) (lf 16107462768) (lf 8781505966376422457404) (lf 1006739467)) (node (lf 1107989974220161190) (lf 1144006674933071912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 1004393985898496014) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445950812216) (lf 9445615748240659480588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282224791) (lf 136350381572154) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 1144006672784932904) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1071972721200316458) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099197104318) (lf 9002857866071852417044) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1384489) (lf 14227767342) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 954862082686664756) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 7231754255613330292744) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260711) (lf 9445498668943998795814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 7674692309255023198258) (lf 2483134469)) (node (lf 64325255864371) (lf 10201022510) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 9372081032898448162936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305913909) (lf 747674507715854348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112159649513604) (lf 131954482806896) (lf 9445777904215524180028) (lf 112159649513604)) (node (lf 33539064487979) (lf 1116991674238566452) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 950352989795991572) (lf 876645) (lf 876645)) (node (lf 17114833147) (lf 6936741461720796839950) (lf 17114833147) (lf 17114833147))) (node (node (lf 172045) (lf 11275534376) (lf 172045) (lf 172045)) (node (lf 8412670170696942895236) (lf 9298275998224501112872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 129756532932664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002353) (lf 8707628904894762926116) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637749925) (lf 109963377180726) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 6272640657369000624136) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178809) (lf 9445579733737291612198) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 3441021) (lf 9445831941913494585394) (lf 1105927)) (node (lf 64324987297813) (lf 918834389742878774) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 950367282642059272) (lf 1728663) (lf 1728663)) (node (lf 136905641074869) (lf 8560054939110678544396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12013707411) (lf 116561320067156) (lf 9445831948510564352062) (lf 12013707411)) (node (lf 1024061) (lf 116558836432954) (lf 1024061) (lf 1024061)) (node (lf 1925315) (lf 950373881590972452) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 9003056021156922195982) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 417827) (lf 12080889908) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 109955995090990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 1044951124778221630) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195139) (lf 1062939679261130788) (lf 3195139) (lf 3195139))) (node (node (lf 7315218469) (lf 13691781196) (lf 7315218469) (lf 7315218469)) (node (lf 12322920481182758551566) (lf 9298059833138968330294) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1080995317913796814) (lf 7674647250169005228040) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3195205) (lf 6936777505910978658346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152082650513412) (lf 1597486) (lf 1044949469739221048) (lf 9740205152082650513412)) (node (lf 1499191) (lf 139650862874750) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 950362884863918092) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 7674692288364302270476) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136316053) (lf 136352529055790) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200686117047) (lf 1080977170870698062) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 1062972118746890278) (lf 6778560549) (lf 6778560549)) (node (lf 70927023726655) (lf 6936777493816350752788) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1368103) (lf 12886278184) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 1144027563506122798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1071986467847127148) (lf 15906726091) (lf 15906726091)) (node (lf 3195157) (lf 9445669804630327558180) (lf 3195157) (lf 3195157))) (node (node (lf 61027123585063) (lf 131955086458956) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434573) (lf 1117024657037197370) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242088) (lf 8781505937789120135176) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424597) (lf 7010609518202224869418) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 8781713122063677227050) (lf 1204363)) (node (lf 100617462112403) (lf 10604445754) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 6272631652368769122316) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 16912769148) (lf 8560172059089269456956) (lf 10403029131)) (node (lf 31339772813353) (lf 12886196270) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056347) (lf 950362884998135822) (lf 2056347) (lf 2056347)) (node (lf 136905641238745) (lf 9445777877827245113356) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280490633) (lf 136352529645688) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412161093) (lf 900812289283145768) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1153044111562899498) (lf 16040911047) (lf 16040911047)) (node (lf 70927023841401) (lf 9445795896623801139220) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 31338833174537) (lf 17046683694) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124497688531386380) (lf 954868686199095348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091597) (lf 9445363544462503018504) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195179) (lf 846767993437749286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 29140480991253) (lf 136349643374638) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 112434676557187076642734132) (lf 7674593209172499939340) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1171471) (lf 139651064201342) (lf 9003083068043453907004) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 105565331374134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 1044951121959649300) (lf 942147) (lf 942147)) (node (lf 17114816747) (lf 6936777490517815869454) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279055281267048460) (lf 1245242) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 13490512007) (lf 98959939239982) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 950367286131720252) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358904001) (lf 801730897383931940) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 9298239976024551850036) (lf 130306960629901) (lf 130306960629901)) (node (lf 110621361578709332567834670) (lf 765686707202113544) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3326265) (lf 9445588740936546369574) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1044938474622779448) (lf 9597689991)) (node (lf 134702859460787) (lf 1135007171857055798) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 1044951121154342920) (lf 2023623) (lf 2023623)) (node (lf 134705544077493) (lf 6936777489418304241676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 138549405139068) (lf 9445831951809099235396) (lf 7748434236364146507923)) (node (lf 16913006781) (lf 139648580960314) (lf 16913006781) (lf 16913006781)) (node (lf 1597603) (lf 1071979317867429924) (lf 1597603) (lf 1597603)) (node (lf 141304224653533) (lf 6936714443421567451156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 13423067208) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 136347495383086) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 1153044112905076798) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3318163) (lf 7010609514903689986084) (lf 3318163) (lf 3318163))) (node (node (lf 4093943821) (lf 16644571256) (lf 4093943821) (lf 4093943821)) (node (lf 131405666967695) (lf 9298276005921082507318) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1098953083654176776) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 8707664936990316838954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 1071984262045827128) (lf 110511187370119)) (node (lf 31339772698647) (lf 1135023664531472468) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007691) (lf 950367282910494732) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 9445579719443640451084) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813074) (lf 139651063988270) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139650863194294) (lf 1135023664934125652) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241445) (lf 122606955462698) (lf 15638241445) (lf 15638241445)) (node (lf 14093889002893308969022) (lf 9002812830075578630164) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 88859811120685952419553314) (lf 116559507521576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7181279307) (lf 1144046255204073518) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1153051261139943532) (lf 16040943787) (lf 16040943787)) (node (lf 3391773) (lf 8781713118765142343716) (lf 3391773) (lf 3391773))) (node (node (lf 11142328850567594852390) (lf 131955220676686) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436448841) (lf 1144050653250650170) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 8707800026287440527368) (lf 132507192107241) (lf 132507192107241)) (node (lf 3424599) (lf 8707709972986590625834) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p32975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b46ed815903b23664025817504c6375c069827b056e086415482818f5a21343db427f8af2072a004cdbb043636b46ed815909da375c004827704fa37cc1408de704fe37f40db84ff0f1605c46fc802b0096109c6cc913b0c1a44cc186820684ff13b46eb82771bb609f46f982811bce09fc36586c71bfe3814186875e84ff376c0d085110d1e139c2768dd704ee0a0410d8dad097a14ec1a387770c7e20ec3aa879304fd0a060ac825b0b5909fe6ed868f09ce086c6d681a10a2212f429d83470eee18fc41f875b0fb614dc140827f04fa18b4384834f069237e21a7c31700a6142c19a4349843636b41a387771bb606842738c5b06260c7401e834f06920c9422387fd0ffe1d943b188070fda21941ea8dff0bda12ca1eac82b1026177c28884e702a614142d3856b0ae615e42608e011b8e15a430f85e7019e1bec2e1837d07a91c2610d8dad071e1c246fc8313007a0c92384cde71bb609f46f9821b1b5a317418b80530a160cdc251843508e61c246ff83bd0e9f04f46cc47098bbe17b42f08e051c020c34384874e8eef10942138df90c770c5c029850b066d12f66ed868f09ce13b46eb821b1b5a056440e8759104e20f431f863b084a109c25e861d1bf20c5c029850b067205d41c7825b1bce1ddc6ff859303ca076c2f08d991b8e380405085da8eef379c13b83bd1b3207641168dc7003e07423afc611041500266dd821b1b5a376c3af8197036e37f4273868f0a22002421284271bf20c5c029850b066e0d1c29d88210eb61eec3bd40099b761d7c0db8dfd1bb61a3c0cb8153043636b415487b70f721d543ac87930eee0de4000800901d51dee1568dda8ebf086c6d68ddb0f1637e418984f3007a109c89c8dfd0d1e14440d0913d0c7e1b0c3af87930eaa1f5440d83250a6e0e3c2ef858b0b5237fa3afcddb0342054c1bc80091b5a376c15487bd01d61d7c3bd513d834220f43ac87b9055144d66cc8159226944e62768dd702b213fc0b8816f0096096c6f39139227741d46cc513989fe13b46eb815902de096c0b8804b1b32379c007913583a207646e3479d909a1e72899cde709e60c4c6ed8e050d8e1a3431f883f0eb61f6c19281e503b20e3c6ff8dc720ff15e42d3507583ca37fa276c153043636b46ed80d30c4209ec10e87ad0eaa1f5441d84ed0f1637e418984f3007a109c31e83230d121a3c34683471bfa381430a856689db376c13d81530c42086c6d680d3043a1eb43aa87b7032e06dc6fe868f0559086e6ed8159009e13b46ff850502e205d40cb81ad036e08bc133826104da36ec6fe8de71bae380c0a9851104f6139c31091330d861b1c70286110b4a15cc2bc8e011b8e07b415b817f04362ece3ca884f0f5d13b60278ddb02b22ecc6cc907f045e099c130826d1bce375c70186cb02ae1884276913302e2130c26284ff1bfa1a3c31d883b0eaa1e4c3d691351b7644dc10d82b720ea371a89bc277031d44d60ab81a104f644d2899c62102ae44dc6ed507f976636640278ddb02b205d40b684c709c613fc28481ad1bfa380c6dd907f1b8e44cc11b8dd701ae43c408180fb022211d409451339c061a3c0cb80b50a22007c04e8da7019e1e4c3aa881b107614dc081858d084a18fa83fc15921e62ecc6cc9075814207325d9c587009e0564058913902ea05b483f84c709fe142c28481ad1bf20f141ce90751c06376c6fe868f176636ec6eb827b22662e2289cc26703ca379a89bc197035a06dc6dd8dfd04f61a3c31d883b0eaa1e4c3d6913586f2002410e51338cf60a6c22886a8a263005c0e643cb88a20a721e2c3cb09120f123ecc8410fb144be0258d99001e056426285051bfe07340ee8dc68f170564029850b02e1160e02580b4839f21043c540ad8b0602b40e7512d8c4a08aa83fd07f1b5a376c875c235049e375c70190df8a12422e312822b002205d283fc04f02ea131c2848ddb1c0608dc6eb907581ae08aa6f0cda71c02029c2ed45ad844a089c00884c702e916a62d484c50b591b6e36d85a4819f055402e81eb030103360668017019d100683a8de108020fcc4ff50759bc227ac1fb89e69bf726b45028639142137366e6835120ea1a4486f4df79bee1a3c345908a9bef43ac346907e9bc327cc4fb83fb13c9377e02d8511030137366e68de10d16377a6e6c6910d1e382a6e2c44b0892029405484a09b53029c0e8c57903a136966d28dc51b5207bc6e64dc583f607c46d04da59b8636940f98df68ad315a40f68e01069637ea2b4cdc7069637122b3c5690986159a895c6190419443e255910ea253054c0a881551e450d9605080b486b30d941ac846498f731ec63e8464a24f16040e65125a23a174a891d103029e4486099802886f314440c1437386f211341b9511f862e10bc2838338a23b15f42bd84a0a23711e4093511988f204a229fc8090a7b21543fa44b58a7e12d429e5117826602ba88ac8551011444e0ac815b03794446255833b070a10241f4510f86760fb2886c3850781442e314822a8bb715fc0e845d98bb613342ec51098d060c0a883c47b025104ae09782c9057d0486095845102411fc63eb884f0fe1441628785710b81440e0898131029d440627d855ea1ff166487ec5a109c143ee1098288a1f3117c227808906e943de2f485e5216143d604f80a3094143ce26c84c5009e05d2878c0d70451) (ReplayFast.packedGroup 6 0x191432a84e0a2c71cec33b84ad0c82193435b9162a2cf13ec33451658e7a0be418851638e2645862e285c909c1457e23d8124a2bb16dc37e515b895e0bd48acc1170291455e23d913aa2ab11dc2ab86aa8feb450c3fa5153900e4546430885ea29f129c2cf86eea29b2154429514b90ae451c21647f78fee1b3c4248856a29311ec8a0514790921fda8a2c853228721544315141821a049289fc5150e25445688a8852a27b19dc256854109c21afc2e28712a27704440925139883a194c88e84e0a26f190432684e08eff21543bf484b901e2044425513582221a0c14c51338d621b3a898c677225f195c88fc4730d4d43ae0998148a1bf128c19384328f2701d43c9884d0ecd422e292852308c941d62bf85d49c0b1a0c38a422b89aa136406e822a9c07136426680610321380602490f5016937fe27c85609bfb13ec2b04df989f2169a6f9c6f70bce16fa6f0c6e305bd317628d8c5c9baf1a442f385369b8f14842ea4dbb815612823cfc15f0f3d02f628086ec817302e400780bc9b5b11dc2324da788f6049a6ccc5210afe44c40ca4c5d80ce065262dc60d09f2146c0d8856084cb057c1324bb38a0e198a420c6070ac108b60af822c907f146c0d885ac907b18943bd483b818e019423248278a2a1752132c0d704ca44b240fc4770aba1aa240cc0a703991f7640287dc8fff12f43c347fd81761fb61d583bf09411ebe05081d0867f0cfc01447ad82be133426a8195003208b23cfc017003e0654267822c8ef7035c3bbc15f04551dd623884648ecb13ec2b1476380a210bc08146ad80a2447a352c6a5089e1ab23b0c841103d1d7e2b985a48eb7129c376475989aa17523a9c75300151d5e3ab800a8eab05140634339862e0ef419c474f862613cc213832487730564027826702e90e9e1dc83a709411bce42687ac8dd71bac24586f28e130c5c19c463f80da119231ec5150ac5187e28a85608b870564025816c8b5b019c0c8456982b2437a25fc1590b5912f64268792888f13043b0881887ab0c6403483e50a3e0d121a4c5750aee1282171c5730ba9062e27080290316138401486850437046414e421982b214243128175002208a2004c1591bb6086c6d68009045e43aa01ac84f0f3d002610d8dad1bb6056400481ad0f1637e41ea856909da371c01a8df3043205c40068191031a146c13b828d1bfa375c27480d305c60adc6f382691c06109c3478621097e0872171c00909da371c0d680351be6056410c8171001a0634146804b1b3209dc2b483d50f1637e410d82e304d207646f34035801215a40d683d5088e00d210cc21b1b5a14247018009035a1e2c27f83730eee376c6fe868f09c6130c2768dc70ad20f546fc803d062605640c7819100ae019c6d3809904320d246f9828d1bae034c310800b0c7a12f43a9421984ee086c6d685091c0600240d6878b09fe0dcc3bb8ddb1bfa1a3c271856907aa00d46f9828d043113b60d6815909d915a60d6815902aa371c276c4ed02e213140e544ed801a003c0c884cd0399111e0d683d502b20d246e381cb03921314007817086930ad415c834887ab05640b7912f02d900d600481ad02b200d4007801702e2130c0c843499bae096c6f34035843636b400481ad0f1637e401a8e03084e13cc6ed81590692012c0b884ff0a0a37f46ff868f07aa111c6f3825b0433375c3108219097f18f43d684bd909a20ea223cdad084e13cc6ed86cb0c7e20f43ac87b905550f562618009035a056489b4349801206b46ed8159069209dc13c8dd704b6379c89d850502e200340c64349843600240d6878b1bf200d4171825b1bce44d489d42e39b5a380c213803d1bae034c10c87ad0eaa1dd40754035801206b40ac850902e205bc007804b04d236646f381e503b237fc0e88dc68013086c6d68ddb02b236ec0a980091c06142401a8df304fa0b8c6f3826902de05d40cb81b7001e00446fe851106920f540bf87950eb21ebc10c912d1bad0866069821887ab07a425e8dc6869344b46eb82b906910b8e01a8df30012380c284815905c60acc6eb826321150b8e1ea8dc7088e366417184be86f318442d242e39b76376c01a8df304fa0024701850902a6086c6d68159001e029c0b881751b4e065c0db826300ba37f46eb837901a60b8a25fc159039a15e483a44bd83ee07d46f044479b76376c01a8df304fa0024701850902a6086c6d68159009602840b88175032e06dc1318dfd1bae144406982190f5e1d643ca817f03ee07342bf8e0087ab376c01a8df31b7609f40048e030a12054c10d8dad02b207a415a81d91b32012c0b88175032e06dc1318dfd1bae1444069817f05c72ecc10c40358012380c1718dff07aa379c01a81db1b8d00d60048e0305c60f546f385091b76054c10d8dad1bb60564223817102ea065c0db82631bfa375c069827b0392025405380a11b4e366402e803506f21e543ac87570f5e002c25f821c888f37fc02581e51b310f566ff850902b209a40ba800f009636640ee83498392371a171c0091c060d246f382690dc60c2417143498012380c284815907aa09fc6e381d91b32012c0b881970012380c0ac850903b236640258ddb02e206dc6fe83490d223814186820a87ab36ec10d8dad1bb6056430686111bfa38140d086910692371c2bc81cd01421d3a1a4c0091c0614246dd81530436)) (q (ReplayFast.packedGroup 6 0x86a2fac58b0be94856029850b02e9482e2e691d58d6e1c4a8c5d21f0e2546261be83d2a2ff0e141f4513d8b6e0bb437f513987461282891c55d06e537ce33d86a89bbf0cec1b74d998086011c219486b80c61192430c32d22dd215628085030d46117c1b7484f8c8644e2426c47b2415212639291d4908f045c8c44839822e462a419c4af224520c639d913c9057143c6f9482584aa4852408c40d22fd09fe0ad827e8fa7057413f46db82ba366210ec5750db5072e0d18dde838f056c0e5417d82a605f20abc157043906060a98180830b054c0c2417f82a605fa0aac155038d0c86189832086470c4c191432586260c92216c41b085910a620d842882cb05440b247cb8fa61f2a3c1c8110f05200642788008707213c1c14757909e1d5a3ebc84f0fad1e2642787888fcf20e43f347a390721e8a40bc849108d1f8e42a87e28907218424147c190c21f023e8c7d1106520163e888248fbf1f443ef4773900a1dca3b6c8050ed92056418886a8f9f20c43e747bb90621eea3bcc8310ef1130642684c08ea721343a94813909a20aa3b8c84d0ee1130640984c09007205c2604801902a1302241c80109051f8e401848287071f8c1c147e58fca0e0a91bc5110307054c0c152359b6613540e4801f0eed45ce23884a322e548ce086814886571294195513f895a44fa8f7c47b23dd43ae25790ea8127057c049474f807a1d3a62ec15b18b920660ae88188b5b056c2d64da982ba36a2896c15f225915a613185688433098c10c512782ba449a885c15f2215176e0ae85da82eb05640ba417382b205ca198c31706610cde18b83368c57108431540df8846037a0b7c15902dd05c60ac817082db05640b6419382b6064a0cac15b032907260ae81c88323056c0c8418f82b6063a0c6c15b031910e620e8438886710742194437883a10da199c31706650cd618b833487d312ac1f4434586320d126d9c15d039507360ae81cc87d712ac1f543e789560f9a1f6c4ab07d90fbe25583ee8e3712b438d4713895a1c4a38bc4ad0e2d00260048db28453057c114422582be0892113c15f044d43c60af90f0a4630444883414d895e05320a3c4af028d052625781488e2b12b438a4719895a1c628e6c6b7239946ce17b91b2a2f319f48bc47af82ba1eba41fc15b107d02b60ae80aca20712bc881522f808e0f0a8c8c6a70d4a10c433a9190a45b11dc2ab86a8a4571afc35e85c9227a45a4352414f895e053a914c33d08c9489e00c8100a44b155c351414b895e052a911c0410115488636e83c48657107432c832aa27f1a0489f521f8cb2191c8b0521d8b2a469290dc5170ac948662318124a42f12ac19d846486af01c4354852906ad485612782571ea1484e08b8298a29718e48a55211821a44623f4c8110fd1452e20d82d52295483e3fc885aa2971b3c074914aa41b05e47db520b8cee1a9c3558645227948260528134a40f11841bb520188de1cb49005205854619c434b52038cde1c7c35882d50c6a480642986ce908b211434951ff81ee46c28c6c159231947f635d86b909c147ee246849f0de11f8642487e0a3f3166c8fc51c98ca247223c2c7d30f0947e62ca84e09087192432d91608d331a64421885f90c2217c37d51f78b3e1baa8fac67b23e7194435351f184ca1aa28a1c6b505d219cc37d47c3a2861f0a8f7c67b0d5547b635a82e9233947ae32886a4a3d304c489051e7854619c434c519b88ea466a702c4af05f63812215c41b0855461e2399186a2db45b437551e582b209c28f1c6ab0a3211928f0c73523bb19dc35351c98e8247223aec27123ba09ca005c00b100a1d728cdc65d233510d620e84a50869477e20d80e1085947760278170a2ff0cec8bf51db88c2048a3fcc8110ff11fae43087eaa3b3194437651d7808202d28eac66f23a907460ae81d0a3ab16dc2fd86ff106b454441a5187883a461a8e9c41b08d603a431b842ca2e710748b950df883a437a41bc839106d474622884630d4d473e253859f0dd110c633c85410d450cae1958430a39b12b439a86770e29472637591c90d4d461e3279186a3973ec41cd8e38a3371074252919aa393166c2ca9180a38f1d048a751c5894e1bba3d5c7d30f55470e206910e8f4f20e43d351c1883a466a429c697052f0a5c42951bfa3521a5a078c0f901e200a28dec38509410a5e42a8844852b0a542318296a3771e0c408885aa3731acc31a91b785961b3a8dac73f062146ce34191a2a36304448d7c4750249468e2568739234546b620d8633085946ae1ef80cca2b312342429158a35314f4422428985120afc3d991a790aa1f0a8d2c67d0d02138221ac47508691fbe41c87eea3471adc38a51a18cba129437650fb8ce20a8487d519f88d6106c31986cf027210b28cec2130255466e07b8434a33311b420284b2a32f146c2b151958d721bb28c9c67b0d4d46462a684e1231f165435d86e8a31b13fc0b7518b895e0bd48c4805f0299462625782f522b643ac0988028a30f129421a5185893e1bb28c1c2531e9d1ed642487b4a30319e433a84e0a2ff17341f3517d895a0be438a849f029145ee35f86bd09c145e621086bd0c5545de20e84a3086945d620e8434a2e70c9c218517189f216928b7c41d0861203e408880ea2db129c8b5c5730bfe37e2049c0d704490246048800d012544f62a6913ca2d3) (ReplayFast.packedGroup 6 0x1294374865902de46cc9ac8f8726d24dc6816936f83ae3cfa9b4c2d9236624027c3c9011fa9296e8d1844f23660b6439c935908c61adc38b8a5b1f0d4d3687a934d01693e1e101902720663f5475e873113313af60f481ef1f324a5475e4a5b84064da47ec8fe30d223f740dd81b102523e1c13e873114b54da69b4898b054226229b4d369054207044d953698382268a95fc901205740ac15081c114a140ae0e08a46920328d41508a3291d346cc16c873926b2473437188e91fc63f84480868d1fa924069ac8fe11faa2404126824f1e523bac5cdc505077124065c58b9b26462d22474c7390d6e1c5c30282090e721adc38b86e70dc6468c22791b305b24d6423191cd11d204a409281bb0112020c483902b12024afc0818113139e43f60e08aa8920315cc340867d089e168487e8901062e45bc081502b922e070447a48e98d6e1c5c2b99359239a240c07f902b26d223a40ba904fa09e4dbc7a6824f1db54dbe126824b1dfd413e8188ef504ae3cfa815c4f9129a241e483903320ae1a3c8284907920e413c346902a920f1a4434590309207113c9aa916f0a0624060128027234923a647491a51202241499188e691d3240c483932311d14db6282816ea6d701240815369802600548d25367816604fa94ac52125294d96252859b0cb21ba29b1c7170e321a048bd523b8cde48ea9b0c40309654d7e06280c300514d7602780530865462e377918b0dd94d6e2808662a6ab45bc9aa9174a6b3089c31486270e294d5e8ba916f01ae4d5602880faa6a7422c0ca535186860fa29a7c38d0051437e23890dea69b01240268432a3171adc90e918a822b044c0a6814b022a44829a5d1a50e314d26025930ca68f1acc3675345813a032a9a1c6b502094d06228846106e94cfe3a2914ea623012c98841138262044c0a4533d84262b6a06fc13101bd43f62b990fc84b3474c07482c90426096299dca5f042629a299cc539266f01d499ac76d10454cce8f687c32285490e08a9242a663113c228917ca4ef123424582f924ee4cbe17c8714a65b1acc2c586d0a65713542d348538e5a214a994c2e70f63070480842598f620962993c21326454c962c886d0a6470b9c0e08fd890a718d44294c018e5a1c9c60053218abe133c3335227801a489a98fc04f263b14240ba531ba62e4c6654d82eb15794c5e98a82e915392126297884897c34c5c5e48be105d62d4a98bcaa9262b0b9c1768adea2a72d1c0e08b988dff1bfc8a984b286b70da41ad8464a627146428b8464a6234c3437786eb0d7214243334bc3a6162f0c3948bbca5db13ec97652fd8e622c128c1d2fd2622460c8205311847a09047b652fd9f0a4bf4861530f8b5e0fc41f34105820a12ca986c50502e94c2e398872717814c2625784ad060d4c1e33786711385361e6c086cb1b0d4c169079132a60718dc4d75301901e12ca97fc72714294bf611c90568f631fe43d852fb8c6e18d453f52f988a205225c6cb8b0c662e32429c85323714bde044811122314bd632d86eaa5e7167c886485f8cf64b4a082c85f100d03fe082801101fd1a5e3198696a45719dc38a922b0e314bc68a686cea5df029c01452ed89f21baa975c5290bf94ba61ef8416a5cf1ac48a552e58d6a0bac37d52e38e8a0b64970c65125bb4b7437552df81420732911c06124454b7630686a4a5b7011c38452d98636128296bc5090cc14b5618e83c2a5a71d1c8aa52d18b9a0f9a967c639236d4b3618f909ca59719ec39e92c505ee1aac38a87190caa4b2628a917aa2bb0bac8ae52c7a2f61c4a2aac04b02e9152e2a5855509c14b1639e91dca36f1acc8db52c38aba1aaa960c2f722f61c522e7c5d10b9e138295fd17522de1ba407a850306694af609980c3028d4aee1a28464a57303a478c51a9a3521a4a95bc4cf0cc54ad62838330a5670afc958c7cb10b94abe3118662a55b043c04752ab8b3e166c19a52a9813a02d2953c2a10d2d440628c9100a54b0cec1f352a3822204a223fd0ff23fa1ba21cfc47f073d4a860448120a53f1734389521d8b36487294ec37d09054a6e23d85590d55491e23483ff063e491a94cc5590d494a5e19b8503078d46463a09190a52b019c0ca510d88164432949c73b0cee1aaa948c7350d6e4a3e33b8712a3b711348ed528d8ce648fa945c55309c14a261c283eea50f142c384528588c604a2941c7ef10194a060868128a4ff15cc2d3526188e212942cf840f21be0c9c930527d85f6052293dc59f081e0f0424d86f0a37f46fc2165279a41e1b3293bc463029149d6206924ca4e7126c1e452718d060bec38d526f80be0232933c66f24cd49b68fe84a0a4d70edc05b51df8c5a477a934d26506e9499e2da86f8a4cb117c3555263808e01041e2526187820f141c4925f809202d292ec67f044218aa92dc47f0df1496687a80b68b8f13841c5c38b0b8e0f9a92bc863229a086a92ac6b10cde1be2929c043011949468d28712a49f1ad433787270df5493619d83e8886310c48fe86eca497011c19952498a021692910d173064e488229fc53f085148f631b923ca48f10ac29e9245901212ca921c11300514906337923f8d621bea335c38507cd199633584c70cc948f6259853f0859037e08980de900714840ca400b8016200a91dc6b50df548e63418714a43f13f419a421b8d660b443674187830e))) (q (q (ReplayFast.packedGroup 6 0x12b42578302a6f712ac2578aa4a6f312bc5465377895612b430285d8982b1c8c60a45d38a2a12ac25685730bfe174a9bac51303014dce25684af15594dc60d7829ca63712b4257931aa6df12bc54e5369869627529b2c0a70bb540ae32b902aa67b14e495fc8050f354a0e29085ac888b11ec3554287848e092c7b54285850e111414251f384e210bc137502980da019c1f44fdb8a0a3f6c3a285aa8c0715cc290860307be175a7aac7df0edd3d163a191f29e0b19bc39286f88523118c38987150a420a440ca4efb8c4a08a2770cee11e0a3d5411f90289dc33b8477d824b1e893b8611982351dc13d26941824b046a3d22941cf57047e40b2936c5730b45445e23984a50c9e45ba2e5c5cb06820f9a061c0c3222d490638f9240a347129c936515d86ce13f40238336a05711ec07b9177205610da87ec4f90a021a8a837c46d07f212ca834c0d5014a00a2826c46d09651fbe35a915c887b045c17a814c87a70ff42da843d0df210fc22184b325060f4a21ec86710d21fbc40783d3087a12ca825c46d080a0412815c67b0222409e3548127066b011c27e836706693f6e2bc85050b4d02ee02580ba9f4305e41768fa09f7320dc4064f29894a129c3844e5f8a06141c375457f8afe4b7a725c3e90bad38867108e5f1fae077c7254e5f83a6075472f4e219e523d040ec8e209f473e8c7b181d51ced3e8e0ec81d31c513e367fd8e5503be3cca7c3c2751cb3035c11649019cb2240472781d71c4924060ee89009cb339ec7b381d51ffd38b671681d903be3cda716ce5903a638b2731ce631f0e40340ec8e869f0f076c0f28e509cc742547fb81dd1ce537f6282817097b7399c3488e7e96432c8415c82b31ff92c8684982b720152c6e284816e94bb4bb42b046598e7219641884a3f816626e2480c1e31e5923a600980b490833c947d293491c6d196616c8a5d2366268458d8b2114ba28fc42091a305b21ce435b8717236623dc4b98163054a37f44748e6305723cac480816f0a1219645ed8ff29cc73d4c0b78f531202142432c8bdb20dd37f651f91b30e721adc38b91a30d0229745908973054a058c47b8607031e37f44d981c1131537f616c8f2b1f123fb40b68045034636fa5edc6370e622f6a58dcb2114ba28fc42091a305b21ce435b8717236623dc4d08e631bfa2c6c75ec163054a3d72731c2d90e7246cc480816d02de196402785091cc618dc52c4e63a11a08d47904dfd978e0ae46fe4b2194ba0b648d989a11642297442091a3089e118c39c86b70e2e46cc73181b5025224f2731c8f7178e37f415c89b29bfb41c41198f70978f3fd41198f3c8cb31294227815926ba05d426284c90cb12c868d98a3f14ba080c39889bc94bb28fc42091a3089e0b6423187390d6e1c5c8d98b211cc6080c47b8a5d1bfa2f1c14182791f124a540a68956978f23dc5e38fe69bfb1cc48a94bc791ee09ec3488dfd035e06c409492bf2015297647b8bc720e2404413d92bf14ba3efa5e3c2791fea0ae45e34e639082468c39c868123663af40c78f471f7e09ec7314f47850609e47d34ebd964228fc42091a305b21a0439c86b70e2e46cc0c788f71d7a0a0c13c8f890e62454c30584b11f453af639c86b70e2e23dc8d991a30d02063c5908a3f10820b646fe827b1fce28fc16c87390d6e1c5c39891530c1612c48344dfd91ee3e3439884b122a6182c7dc4b21947e210416c91a30e721adc38b91b31bfa0a843408b210c16063c73184b11f460a0c8344b218542084c0c78e630e622c845328b5d02c624040bc8f249cc741c41418fa69bfb210410991a3089e118c5e3c95b127e2204441811321d604a4481c08300fa00a232cc4a50d6e469432c89030dd129760d78128947f46cc8e682d91082273c4df8213135924660da816c92232adc99e8ac890831ce435b8717108223de2bf8db291d31cc45e34841922223a48d982d90e724d64420801f002205b405a891690830b648d9873911d2244442088f72345245e48c891703ae075473149179e92077471048f7a6b2473447b91cd26b2117c231844f0d6e1c5c1048a3f0b8a181c3058129024a010c08184a526ca1ba48d2842f00360dbc0474911908223a48d1844f23660b6439c935908c61adc38b91cd040628fc09481250112020c0da88f714ba040c4888917121e4c8c47a4a5d803e044c05a89cf21fa24667ef8f2903c6392a488c67d08aa113c35b84ad094a4d343748659085e46942e7857d082e0f24200904b1fb6075c7a248f79232244499188f6947f28fc52e932314cd296e00f81029203118c227816d008a013c09148419202296c47491a3089e46cc16c873926b21a0423186b70e2e473409481251082010c0b693711bfa181c7a381d720aa1a448264dfd9d7a4154348868d209a37f48294ebd808605b475e81d71e8f3d3c3488f469d7b010c0b685670ac20cac081801f016a07740eb8e209203296c47491b305b21ce49ac91a30d0219f435b8717239a3e1c4208901205a3af4813890709fe4dba813c1d70a123cfa75ec667204e181c4834901a3661ce435b871705b24d6475e8900a04f199c2b0890690833f8c7ea86910d1a3f747f084fb10813e1e39c82d914b647348d988e926b2468c34086b70e2e129437486591f0e3af47f18fd50d2221047ee4ebda0563af48134f8785b2296c35b88e90e72) (ReplayFast.packedGroup 6 0x5c4261850503221bc400b80611a62123c63e80b50d9206ac47c4c398096011424786c911f206ac69581d918e923e661c81d918a11b2664381d91a8d123e6238d11035633fa225c305095612bc247844b019a326a225c48f060a31bc6418c6526fe32bc2258c8d26fe3284364861303b632aa364d37f0956082420a81b5076e4f6c64a444ba6fe32bc255849108b21174242844b025212c46528c93195a1b241048417082a0edc1d886ef06ea23e40d88c968d9332bc64e8ca10922116c242844b0c26185c3778cab194e1aac3648691150d324e25584ad0c161762646c4b11949319625584af18ca07640668ca098df4dfc651448f817e0c1422c845b0896123c6498ce3191a07cc64b8cff1a3e340c683937d19ee345467c8cc903be31bc6a186ab1e8a43f430681b10a3616942d485631c060ef41db83709a8708bc62d8d110a1e179c34881a709d614dc4108d398f760ac267ccd1f19fe116c22e844b0a0a06b46ac81710d5634440278691024a253267bc0bf060a323464b81f31a06347c248845b090a112c2c381e10d921bbc6648d590d564bfa671c48f19260c14255849108b612b4242844b0bb24ddc30393db0dde36043558ce31a06345436492fe99c707ac67b81db19de338c66a4cf7a6ee33dc66e8ce3835a34f2646cd191a9a07ac0ec81d303b633e46468cdf1af206b46fe4c93860a320c6838d39095612b430485d8891f0c146b28d5b091e4dec1e893730b6a266430886191ace34340ed8d42891f0c146b28d5b09561174225848f1abe355468f8d8126fa07640e98c9319c6012c2828171040606d49b98999025216d44a3448f892212b4242848f11f21bb432888fba75e1c9c3948b7a91f323e425693a7170923e625687230e5e2dfa247c3051aca1244247845b089635c435386ab0a8213ec32886450c1a16149b9872311f223ec2704d8396da1c9c5b44d71a6e61c9c2578aa89acb12ac248845b095a121422585d926ee182430386ef1b021aac9cf93b09ab70c1422d845d0896356c68c8d4d26fa0c340ec81d303b6360c6468cdf1af2012c2828171040606d40db9373133204a435587251299356628d81ad09fe05c400681909a7b12ac25685210322177400693d69a7307cc6ad43058fa60c1269ac1b702e134c62578aaa98fb34e46954305a7aa34d41828d5118fa34c469e4d51895a12bc9d0931526362b3269ac305275613b46344c098b7a3022698c1e51ab1322e0e48db3001e4f5a63cc0a703910c16182800f03910c163e9830527aa31a40b884c51b6531a669a8c7918d207846454ce7a7322cea641c4ad095e0c341814305a6120c149c6844b08b60c3422e81b5025206b4248848505361f4c13186ef1aa10c1625684af1a620c149ea8d3104061214186849108ba112c3e986ef190606ec0948ce71a6a31e464586c92771339e649813b1aa9320e24284910dde35c422d844b037a1aac6b28089279a320c69a8c929907339c64153cd8956123c242836307921052673d3df19cd35c69e68d2a99cf12ac25685d91ae217ac67353df895a17cc34893b5986235ae3918c329acb12ac2478485082e0f1c2008c839a6a320a698c1af03624ed4101830d27aa34c414693089a6311742258129092209bc1388d310a0215e40e685a5001e007c8d080fc9a631214225845b0d56117409484910dde34c40288507085e03f4330801f09aa0732698c44b08b61aac22e81290956123c22c848507920dd420a84011ad6359469893dd8d2225329dac45d089606bc09493b4a7b74f6c68181d71a954f6e0e981e11a29072e0a981ca9aa335449dc53d980c2022a62cc353069631626c0cd551a3e076c6c04dfd809637f29ebc4c502e14f5605081c8a7a713fc9dfc04b02e131ee22c845b08ba112c9df8c7aa7a34f4463781d719154f460ea81e31a294f3e6348cc903ba33729e6cc7503be33429c6c4ad095e13b4182d38d06094f2e28d818ea79315643a641b989fe06e49e0c04502e134d69e081e303be352a61fcc3f1a6a33429e3c78f278b1db40394d35989a06a469a53c3899a169a9e0ccd503ca33729dfc1e31ab14ef6306820ea7770f444ff53b9895e28aa9dbc45d089604929dac4af1441064e28d8192a74f1ca45be52ff895a4bfc508538d88b611749be829ca71312b425793a727124e329d9c521031d4ec62568b850e4e2e029d7cb83275b1cc45bf4ce7895a2a1467385bd0e4e2dea673c4ab0e4e30aa61dc197193a32540d381a5194e361c61d4c97992e07e40f68c9a992f325c0f98ce6a757116c22e829ca753019c0c653a7895e2b3a9d2c72316fd4e8e2da8aa4a74312b4257931b155944161e89104a73f12b4391872d170533663918b6c987f30fc0d581a519b130fe63081a7187d34ee021808e9a7334ec3658d38a723146c9c8539d80c206429cdc0610319361e0308d7d8a3606426a8cd7d1aa235543628d4a9afb361c36486c71af94e663918727166d2c3e2db85b5161d2c4658885bd16594e5e02c8072a6f34de425684af151f2a5c1758a8ea72b4e5464d81fb1a314e560f881ef19594e4e3918b388fff1ffc9c04c0388da300a9c8c191003a13829c7c2e9159d4e362578a9ea717016c9ba538985d62ba29c3c1af00c214840c84c65a6fe31929c2c05b03054e0e2878538a70301740fc9374a6ff12ac25780cca6fb)) (q (ReplayFast.packedGroup 6 0x497234bc46b0d2d4fbe018816493f7281c4f7831f13f54a5e94b83c2a7db020c0798120a7d7118409453e980ce031a21fc533087d4abe9139252865b199424d848b255e0cb428083c087f7250c1fd8946976710cc5d99174a497492c0914fa3854a3e8a3d4c7f90f5148a634292288663140c19853e78112446a9f2c65b0c9213829f1d13f0abd3e8e298843e985f42741ce8e76977f30bc7d18bbe867f0c6419f53e1863a0e829efc50309f20dba9ebc4f90abd4f360e5805b0f25337e13a850119bd4ee631986cea47b1acc91e5341a6821d9a8c4c37d0fd6120c2209188a56f130c95b53b1a0ca09447ad53aba56646da9d3c4c909b6198a617cfa30c6e30ba343c4d109b61a1c6b84c9b89b6135c18d8c9aa747132c269855ea7431324268855ea73f4c4c2af4c9389a20c6426b831b19254e661838310a37f11ac8df538d813a4e329cac479011d4e460da9300a71b017c0635389853a0a5433f8776a50f014c943537f9cbe0cc252ed13f14b94df60278172a6f70db42b35379809e4c327c3cf8704e14dde04e80c6a6e7132c26c85a6a6df06340c7806b21154cae263932aa69f1ce494f521f86c2487a8d6c46b23594d0625e817ca64b0f6c250531f8aea1c6a52cca310546296298dc44f08a20a62311c6230d814c6626284d50cc51b3635886cca4730bdc91c5317898a13543304bdd8ce22f72980c509277d4bfe1198efca5a31a0c38c46cd8d9a4902966c62520414a9e1fa84b2a53f1adc377477589560cec3ba528b88de18dc29f527d8382401293dc73f253d48f691182cf038248f293cc2eb0209488e35992228797113c1e5523da5620b02911c2cf26492f763378bdca43319c4953513d835e40be030808e8a7f0ffc18f853f0965408628486629fbf0fac1f7833b08313f6e23892169f4718cc31a8bb89f1b05641374f4b87fe27aa6ccc1c1058136066cc81229af3003400780c69823408485d81d31f012e7e60886350c662e7a608cba30c6e3042159c2b3201a411415b9094856735e47ff82b31fbd35e615c82b5207535c618c841f08c9359e256841d094a1adc87a4d658892115c0914d5b898a13342b24d4d8892115c0924d47889e48626a1c10f00dd32b60af815b05351a6e22a84210eee0a6a34ac111195a04a203dc37706e213f4384407990c6469c15f400180f2000403d443f8d2a10fc34d448188d6120269ec27504de18941164835906a17e21e9c72907a534c6253927a9a5711bc91e485589f22152426c73b1099347e339913c9a3315e47ed4287849e0a1a53ec46f14f91f9698c86f5262d0c5618a87e487070c541c14cdd895a3372664c2d919910af628382bc9a2b06bc911429180d60a42061c38d018502ee05080ba9233011448c4d07822e49f2408c4ad1021340e31384d5099e175c314871a99f309b498f432b88e20caa37dc66f0df533de1f683eb06864d3a2fed199080a203441b85fc99c71a0433e917b22c21c5a3bac41d0ee9337e13a826f0c4a198266ec41f063211ec33b846499931d0c657c6510dd532ae6558caf0492094c7ab4cafa0c242ec1268f66995b113c14d4caba10e3e0412290ba994f4c0442d47f788d218cc39687f708591b36431914d0d99328e431914d2265328633b873d0889327618b84db099211d4219916f01ee198a64dc6c1094112063198480992f11ec962411d823a119264ad04f1e1208cc7724c938baa0fba646c1b502e1321e24f86ee990716e42da88fe98fb0c5c18c847906e931d69a0911898773e8c7c64923802a008c05a48e382c224040f08e2c8f0b1e1409f48dd895a107c18c88c78d06231a45fc3170636129c2cf83c887e70fcc96648b186360c6496848a98e3a1384398872f0e5222a445f88dd123e248c61c88b091bb138446e893111c6009c32886a505b20c4417a822d125f09c40db875c924306dc9e948dd9876196417c88dc917f24bc45f892091531ca42708731115231d246bc47b083e0c6433d88c782221192454c7290e5e1c74454892f117f24cc33b88e1117a04348be48a9802a0c6c20f8027004622fc25691b30cb21adc11482f9026a12842528103094a196417c91b30e3a237446788c711ae232c45486770592084c074847b1dee1b9435348bf8e520c5c00a80271262445c08188e3229222fa63ac91f124622c4256841f0cee0c6423d8465021a234a637c1170539319617b9134987f11dc9614c3b85b2194418b9117002a009c8d98c39045a03f41394c398ca211ec8f04b5996b230e47ac823920c530e611982311ed12d667a5902f048a40f247cc73b251d168e93685a30aea1c4a364c4690965120693c842c857b10bc19b42bb857a120415d44918a924a2a247c0170169112e0068017016d0ce6026850306710c1625584ad060a112c9c4937f091e080c2ec9395092212ac25685d9095e26649b79373056a4e8c6a64491895612b42ec9395095e34644cc93a326e5123e225830505ca35449d5937f02b6116c22e829904424de42478c3b092233fc66481a527b6069c6238d111c0613e49c84491a6f207bc6b2849100c2064428d86c9056a4dba364cd2b1a8e069c66a4491987e12440e98c51034a34aa248c4ab095a335466f81db056a33745b08b590c1a16d45ae448f8896124418282e526f235449d5937f08b6117414c84851a7a356413193951872) (ReplayFast.packedGroup 6 0x133c3bb4bc1824a4ab40904bbb9776092c11f903297773c2c1198f00977337c41a890a6976f008400980b6976b006400f80ca97630d4c4f54baf8e4e305a3c2c7850ff52eb606a813497572c243918b069753205c8f34ba78e5e2fda5d2c73116051bce0308194897712f437993850976055a5ccc4e906a200047aa8320972f21e45cb844f172a043417c8149091a044c32c8b191a8e005464e810290972c640a4469388de14bc8cc884b0d252e5e17c8659135e21e45cb82f9021a05248be873f172a26b4115887b135226ac319821b10b6203c58c919908f2269a5cbc10d05f2052424f871b093212348758113095e11d46c0846507aa21e419f4b95821a1cf433b917c972745f45a3c44f163108ae38e822a968b11ec58cc129024a017c02190688bf313fc0b9422b84561c9c39689af0cb226c2115c5f904560be49858309040631e45a288410e4e2e3c5a5817916312d163938b8f05462c62420cf9f1f12076c0e981d9108117e611585f904064ea25a1c423083a040a5a0cd751a661a346b945f980ce08ac94a810d032a063462e84c3099a133c291917d26162d041728b43061206bc0d681292422206423a8667168a2d1c29785e90bc217e45d34b47a16e3df40e9901c968b37dc8774b43821a019c0ca852322fa4c2c0bb80bf17322f0435a86fb10ce1e9c5a3915303f92d06086806704560654291917d2616063429284d1099e130c94a815b0292044c8758311091a127424f8029035e360490880cb05c2199c5a0422b821a456c17a848d093a127c0998131029a4e240ad806728e251cc9fc802928ea010c0949285089a0a643bb912d0456133c5a183111c0a064410180cb05c24c2c2ea8b418dd22d041f34b438e3a456c08682f5026604c40a6938900ce056ca389473005251d402192850252119c028804901c24fe424f849d091a2eac39c8745168a2d0c1e183c916830fc42c389ab0bf2505c5d345f98d92203441b94170bf22eb42db8b4096872e945ca8bb7176219bc35a904b05d62d0a5a2cb93172e2e9c5dd8bb90cde1ad482582eb16892e4e9238b93175a2ea433786b5080604141758b409757183c5d78bb5174e2e4ca3b8baa976b1c7492389a8975f2ebc5da8b9528ef1acc16887f68c1f0f0c1e486030c1e1c6c3a45475a2b604cc098810d05ea05349c4806702b651c4a3980291a8e048414c80830eee133c2d6547389b600543bb81031a8e0a62a38c10d05ea05348ad81312712019c0ad848d1b0221ec4234d8188ea03d46c046258c4a089aa37c6b70e6e38129bec26d26f951b602c946b805a01d2a34c4e50a220d4c2f78538a8cf13a40e5946586421f5c3ca51f7801e032a8e0c4752381419632e82d923ed40c68328f4d207e09148185065a8ca3dac1199064a8cb08c411c8f5aa8870564a2181748fd70a7c0bc82131f310f5e3f5915107ad518e17a8310a86b19e433a84e1226e50d2a30c5cd0d6e23e2a2fc3e707d60d0c063545d88f61a9a76ecedd04863d6a95dd08b257516062c08db29bbf10246ef525b81aa03ea221c41d084219a21ecc6830e350f5e1ec83d70886496aa2dc10d0299516601684e5073a3c261a883209e073c0c78482531db9515e8f7919304ca06ec6c3829aa8ab19dc39d929a90a711bc42952d7a5ae09ca9fcc1112232021441c46cd88de19bc3959241020a1b3443285ef27f12f3e5e7872f17a5242e4858cad822219ec6565453a2c650022a3c5510a8e45eaa28c74122a930166028723180d513e00d8021018d513639793f490c3194c239886090ab11dc42a47ad88d210b23cfc46908510a36146879f0f5a07329a6c41d2699412e394904aa4571cec91552c18d064b025facbf50785512e1c38584a88f11cca2354498c4a19a2a23c7430c9e464a932c44d24c951160d8820c95072a0c5455443802a1382a20c5470d5550fe35886d0a87b108c2108228983b306c3948c12982b305460e872f182d30563948c14a877282c3978a109ad70d041f44a838e521c8c5414a8195121ca45404c37986e1cbc6b54c3798621ca461b54398b1a1b428bbc47322ed50de00e80230632031c1f454358a9a1a922a1c54f0a86138296cc41f25b14b5e96b826ea8670f241e28385082d50c679e8f8303ba38caa17c3f913b150b62cf840f07813e360af8f8ca85727848cd89daa8530e141f55115a22a1b429fac6b30b1a4fd2a13c38508160f1a8dec4ab237950961978432a8470edc1d583e6a84344442af541f8a720c84a0ec7d71039506e1c284092549506634182f70e31505e29785fca823504443151a9a35210b2a0ac2d326cd45e68bc9160a3cf14c48f354138d6e1cdc8a748438d6e1cdca0088430e2511c6009802501f50d3e8ba843908e20d3a671cce30e2950468d382c0a81f4e8c88947098a061c22a06c011098e1ddaa05c03109e20592a04c0d7009e040a15ec05105794a162279284a80f1f443cd46998cde1a62a02c04f02d9497692e90ff0de1500e3c4816481cf3ee42fd400b81ce002aa00c7370d6e473a901c2a524054ffe058813ea7fb140c280916ea43318d490c53fb809203f25fac5030b492fc626685a497df2fbc20283f917e92fbe5f783fd17e14fe640b8692a5ab203c3fc84b308520fc496a443f854a10fa9fbc4d90b494fd616786d0a7e70c9c1e153f190b6203c8cc464b8c96)))) (q (q (q (ReplayFast.packedGroup 6 0x14249be549993021ca44c3549788ca0d7c094549582be056c14a549383ee1bdc58b4f0989d23c22a48c459089a1184229931303760d7c2b1548f9ffa3ebc0f58ecea91b060495f8536a917128c19383c0a913430480281ed1f6d055e11b8156a90f18dc8df53c9a23e4f2435454858e46284aa41c72313c5512633d847b23de1a9c27d9448a90318a4250547f81124462a3ec10b01da457a975c74319921a942c392ea95ff006c01080ca95672bfc559547b88421ddaa3ac1bb024150e60308d3aa76304340a34ac7956a2b641098ac6a62f2bfc55b4ab395662ae2981c0a901952bfe57f8b070c722bf257fc6350c6e2bfa559c6331565231e25688c690d7043c4354dfb89862fc2618d31724912be66fd8af901cd303e5cf8c19181e18e45d04c2d89ea4fba5dfcbbf18622ef431c8c2c969b0ae40f4828316992be6319930295ef2bdc57c85b916092bde2de85b715ed4c9630c820aa5eb050c9924dad8b0223dc38945618ac6158433d8daca423484487b90a90bc242aa908d0ad216617bc85c520f88e6129428b51ad8c66086c90791aca3eb419c7b681991f6d47263039476a217022490850f18266051a4edc26d13b543be008822ca0d30bd41164f039e061a4434690b49e07430c34790b6972706940cf8f2694bb14542b988a894133eb40cc8f62940f1adc52e48259e0620949d8425384a63cfa11ec23d206128165028237049a3d02502cf5104824092501c1b7231927d617b8683226a442c38a49e9895a0bdc3418465092e1c524edc12104064f022cdc59b25e9272e22284fb192d0f961f280cc850311ec9614157855a0a040ab49bb8f762082191c02f09ce0d442138323283a14ea4d4c7290cde1a4a4cbc67b0531259616b943892931d0c8f548958cea43c2449d145265920e605c82cd21dd088617582cf0f864b92073c94912ca088450489db135220e439e8a050e3a265c5018895112648cc086849f029a2c6422784790e3627a42d78405233214bc07349a9844228244ed82f912c920e64ed82211412225444988391291265e4a482211412276c39f8895112620e64b285f785f204349198b930299088641c89db112a224c11087230e521c9c5038a03140a0b648e489488443265c4e582211376450c43191a705d21ad46cc89ca844325242fb8a0312ca04444ed88391396225444982f527f248cc0a690eb22b227a424e8b19089a113c14e829900ce088442393ed01e6048402389a905b2281c8be89f520d2032a8bec46d07fe329c91149a982220bd40a692331632113c14e8067093a43ac18880cb032218642e545f79352281c4cb89cb05d617dc4a449a9932e272c3f7897f90c64534a2648399396276c4d4917d12fe280c4a4947514121ca44cb82eb10712d165a2814c92ff25fc8be89db12ca0bd44a487470cf60444a2e844525360a7414c854103220064896517d940a25944a491f5140e272c4d4897f28f645f4504899705d617da8fac9cb135225fca3d917d14120b24097894923ea0bac4cb517d88de276c08b889511263c043418a072372216c4a4917d101e4fe439f84b313d21014501547b93b61cb43938a071e0228224bfc9a9139626ec4b2812f059225fc50282a113b6214c5038f0114121ad4174872700f125fe4d489cb059225244b2810d13b626ec109947508f6457c0948a090126010c35a82e90ce647b408191a70226218c38089970b6e280c18489db204a080c4bf4079842601e48a148398bee281c4e582d112ca04bc4ed8895112604348fa8a0528ea11ec8af8a090252010c41c89bb251a1f0c8f651f58d66276c8dc863510a24eac95991511376084437d82f5226a28222fbc9cb13b617dc50289651e02282435a86fb1f7f218c8d38d99825e0b346cc4c5da43a18148ea45f792ca3174433883710c6469c4ed9475141211ec3a189cb112a224c08681250252010c41c89bb1f7e280c2db91ed135233248f585870a5217da7dfc893112a043423d89db025204940218839137651d450489cb1f7e47b44d4497f853e25fa7dfc2d9239135766ae936f1f7d31764ed9475141211ec3a189cb112a224c8a187ef25ca26ec501866d022247d494d896505ea31740a642cf8d660b3c6cc42bf8d660b4409782bea8b70c241879070a39311ec8e44e059c0a127c683484b9096516aa3cc06d032151de41886bd11f1214e3388852a5671acc95986cea7571acc10982cb275551d65ca896487af0f5c40345178dda1a94353851723f951ce3a19471a0823db41199066a617043c03f9118a55b42f48a9cf6d221b075c80250ef816639fa834c40b221a0e2c2e5859d8b3a13827b5c6551e9b13e43524eff87ea12cc94e88069db719dc38c4c1d872e0d34190435b8c2e0d6c2b34baf983a1cc45d747ff96d61cb45b444138ffe059212bc3ef0825095605a809f028d094600b800f011d08ee11d825104ae094c11c8efe84773b6c11d8f6b04863d0211dc23b04aa3d3276dcedb1dbe08f4772425784a23bdc1208f1684a3095c128823f207d38b6393872d1429022e00b800f011524064808e2d03ca076c70f4f0fa0d200ec01f8f0ea0d33b7c01e8f6082af18840ab4f7d89d6059225dc27b09753c2e0cc8164867f11e419f802900fe0dc2780c2f90cb137de8a887ee9aeb017c9a24c5d85ea045c919813116324e2422785ad0532) (ReplayFast.packedGroup 6 0x1a443468fdd1d72406c59085ad0dc606bc094872d151509a65c186910d1a3f7480d826916410bc637b871d03e22e0c3488b61056a0ae481c890704d31b8c8f241cf8cf61bdc34188eb11ce07c49d7867b18b6184c0e784b120ed073e33d86830dee23ac47381f1170615c462d871d051e19fc13b8523105620b441781cf0f9e0bc415a82b9204a241c28086e30cc608bc13582691dea3cfc01d84eb02ca065c0d4939d1ba523ae33d8c5b0dee1c74341867f0a46117c227815b1b5215e40e680170046064427081af0a0614041ba8b5312fe080c60d88eb180d2d4e7628b5183f6267a4bfc71d0bce30cc61288eb8d163732473c67b18b61bdc341867f0a46056c7f685e711ce23ac619892d0d1613842808ff291d719ec62d85af0d06148c22f86131fd623ac2d68eb507da25fa473c67b18b63fb437b86830a46117c473861307163fac47585ad1d6a25fe0fd83d116ed23ae7f58fed0d06117c22781af040636fc1bb8353180d239e2f386f70d06283a434c34922e1219e027826702d921561268c2c80030d4c000480da23211e49034725809e05c203cc2f9133e471c4cc80790e460bd44c6898b0a2f25fc8a140798a2e01e44ce91c705ea0be4172893923362634a8d898b2a3a267a03cc5170e4a26744cd84a505ea0be43a1864f230e445c18b80790dda397c35c8e59241e056447e8729230647cc4734079a22e0c5c3278743094a0b9416c911f0d4a539c94286750cf213f419a847f11fa23ac47688e70e5201e2392d1c71331145e8e3899905f2267c392899d0e520bd491d851710ce2d444068b528a2f0b641f88403080a21dc43a899b132626443a18cc90ca2129c23b88550a2d219e394886722862d6c5af880d8d921944406883725d5219e4338869106e203c3648b790ca24baa91dc98905ea1ca4172898d00f2262a392c46f131a0b94392923b10ca205c35a866f05ea262c49c904b23ce04344c8947f12dd47de081800d23ed471e4c68939238e52ea920c71f248218cc92b54bb821a0bd417c94bb235e548c172899b133e1ad4393952105b2080ca8f82cd20cd548e172871d0e8a267c8d786b52a43266c37d88630a7a45344ce919f01cd547e4c582a312dd46be07b91aea9770b94a5d899eaa3b01e44c454bb9316266c4c4872700f1471e8e387470612080c17a82f91272043423d812922924e6c4cf898d12de1c8c16891f519f252ea8e3c309133a471c49c443188620c5c88b51c7aa3a1d1c101810d08f604a48a4854100864b74326864f0206006401280270262023c8fe8147238e2ed420692daaa3b1d1c970443188e610c2a8dc727275947968f287270e5a2e128f2cb830e462e023aed1e50eb9111e0a98513088d420e5b883f916ed41467a48f069a07340c1144f6b8e86194466482d90d4a3dac4974fcda0a2420c13d8fcc80f304bc35a82c900f14f963a2950287af0ff42da83d68ba317449f2525989420e9492c5519801e05d2a4bd4970d5110de07b8436a2ef03dc8bb55178112441aa8ac2fb25a13b5e348868d1dad544e9ae931caa23117c33a85c6a57718fc95d52db8aae11ec222845f0d4a0dbc1bb864f0c9a4b6aa87c3092089543633986b523da1f0e3e18700aa1719d4a2e4d878366361a979c4a725e55426184814c9f4304447ccc265053508e60bc829f1f423c947cc830904723e7aa83c111273a04a2087c10f0251150633c85410d5554161348b1aa1f3118c87c80890d5a446aa73c4a5083a445c32791870d4a447c18b84fd00a211c422d86790cea496c27091fd29cd34d672c822d04ea004469a475b8d721d6c9954685899e1a143bb8298aa070b64a315191894a11cc327919084b318dc1508258aa030c2432c4f0980663c22a7fc01d004e046c6b854fd85ee0a72a7dd3310d5553e633b84770a8e1aaaa7bcb931b7153d613b8179053e084ca7a8f98a59319dc76d92c90e2951de33b9477088953d625693b326de125c947433380a20cca955d2ab0dd110c688b864f094a397c21854f3831e4ecc34091d4a9e305340a58463093e4cbaa77c18f27520634268800d02294b660118027026a4b62a76c40d254953ae9b68b1b0dd5462e25286b7231553a63219160a9cf0d2437443f3868e0cc41f954e589f217fc2d254e380b20d4403a94e1a66a12d2a6fc5730c0a4922a6ec5730c0a169aa6dc143014a517ea2f80cca43f0ec490f54d9876202e2a46c511034201740f5948ca9af00bc03b52bf8a224afaa6ac50f0a72206c25e81ed0395534e28881a3257f14e495f80cea9a311d48b754cf8c321d4299ec1a32679533602092a8a67b14441a8803309de519c0e5858f267912ee06984baa997016c28881a30305465e0d89196a9931f7ca63c76f00ed531603b87690ede1f5c40283210b1e14e26fcc60d1bf1530e288948c991b011464654c1816627daa5fc39913c952f60598944a66f4cdc29d49f9816627e2a5dc1b90d4952e6a0e84b4a96f09a498e54b5a7da00a2a59c62d08e645d2934c47724d14b0e23b867b258552c641f86a4a95f341c24f9270a95b490c23247658cf611ec8f787650d4d52ae341829c87af0f5c36454a985d63662a53c4730cae4b128bbc65722ed52762ae949ca94b129425051bba37604faa51c65723813efe1758fbea94311dc355549f861a4012a4ec47706ed526e1ef85d8a6fb)) (q (ReplayFast.packedGroup 6 0x1ac31f4a8f8cf2146c2224a8985b226c253dd0e91f0606a4704497f85fe01e4183493384be0374896492d83da07dc7f3492b89465092494c2831e7d249e25784a108ae0522491c4a705c1241e1fa89fe90db31e443649018ce6412a47fce191c3a08dc70b489194ae298c9998a7a911f19ec3a4486d885e052a419d0e521c61a3c83d482b930e1c8c4c245dd822e4e2226fc47b25011216234914a87a74e9c07d843886fb0df435883d2887716d433986f88193220c064889d10da2244445848509be20cc23783fd0966201c8a8888f1012453406488ff105624cc21d821b0bba2402415c8ff1122222c24284df08de20cc1fe84b31012453429e80c91056177426f8906905723fc448888b090a137c237883307fa12cc404914d0a7a032441582f92466123464e89079142039c359919e91ff222c493888b1122121426f883308de0ff4259880722a2223c452453f895a14fa447c6b524cd20ce242889889bf135c26d84df09a2132445488ff0e4e24b478088da890b1214436453f9e0214fa343c66f08de1ad43939278890b121444580c9111e21cc34388a5106622fe49188be9067177445080e724820bac43b46878046007439f8928890b121423c888b01922244439812f095e1a1c237883311421234359872d193a3bfc20d80e6906720cc473c2f924651216448888b071e104424288e7120d24a617c80cb29e1249e7808872920f0c5c439888d07ea0c7c86c872d0e4e228478088a491cf11ac20d871d0e8a1cfc2fc812f1dfd121644580c901ce11d447387450e7e3274242848d106621ca473c0e711160324483847510e61a1e44580c9095e0434780868705ea239a483c0e7193a11d4439848d090a49dc419d15b106523fe26b84db09be134426488fe920324a4319893291ff1cb4454892a91c718cc219484588f2231a419c10d0d0d1c067c18ea503aa408a2eec4a31939150e20f831908ea231a29fc6b725b110ce367914d10890fe6234853e879f1cf400a8027079e44c407d43cf8cee1cf4256831708e610cc2458715265e0bdca7f42f18a86413c11b82411db903264368891062e135c26d80270046134400e847b019209dc116888b10e612bc5ca810d1ae219b4452812f0d6a0ba441987012a1a218c43d843701ce106c23487e3032a032c2ee83f9079e041439182f1114120ce5ca88a5112216f403c88e687f33b04763827b1d65094e4718900839f3ef413d906c839b40c40e6825314090736818824914090326445847b1122135c20f83190046134400e883310fe231c46b867b039e23ac06481cd0bba241c20b88ff07f20ff44f549078112157463e48ff9ad232946868c8303e62662475c7472535239e011801d021a032c0a648d58e7a3b6a419c87f09b6009c268801d0222235c33d915703220a6c3bb825d060920b63a3847b0cf6455ca838fa1232520ae46a88e10cc70b44996443b87fa249c49985f9025e0b4494e932d0876329a2fcc6b50d6624ca2b2c10d19b910de32b8475086d153e07487f68a87413c64a8235047e3d6a1c6c2f706210bc601384db045a137c7b541cf8cf6073a149c7232665073e25781171ae1053e7118e4d03ae39b203dc6830a460bc403d85ad0dee053c3988a0e829f080c4f1407b852619ec341807b05e2118c1c68baf0c2e1bdc5b681cf15d2053c217c13303910e36291868300f60bc437b838d0c2e080c0c880170392073c4cf438d85261a0c17886f708c6053497e428f891a321a0e7c1fb03e210ba03dc5af0526118c03d8067039e033487580ca839f0a4c22f846307ce12741c6814927d101ee17881cf0dee1c742d7868300f6186c9d68293039e0bc42d7871d00f6186c0fd81f1085e056c14781c6885f3ae43488eb4851f135c2d7845f07da1a0c23181c9002e003c4198af680f716bc22f82f1039e1bdc38e86830cfe19ec149852308c6113c0ad81b1105601ec0fd81f103224e740068017003a0a3c217854f0a860dc48fe8f290dde463ca8281c91b4a161475a8eab093a06940a78a8e885f15946ad84fb039a3ad43468eba851f1a0c716407b8d0619ec8f2868311fe06c422f83ed0e3a19ec416921b051e2db40ad852323fa19fc33d845f089e06449ce800d06e201ec794847f267e0b64333428f8cf606c490d871d0cfe148c227815b094a239c32e828f26ba17e2147c28f0d06148c22f844f0cc60c9c2178b7716962dd41fa8ee091cf12948c7916f062e1382416c1b10e3a113c2a784ff09fa13ec976882d105f12948b7482d8d062db414786830a46118c22782d903224e7484181291696489c770482b836219ec291845f08b61154231844f0ac2159c27e8663a73a0dc2178c6f70d0619ec5094269816627f20e7c67b0dee1a0c1348bff02b6148c33d867f0d06316c0e786f705e215e40e6802316a2198a178c1cf0d1a1a4433d8683051e316c17882691056406c38e868318020a4c371831090571bdc5f646639b5215e476b850109c109a6149867b0d060a3c62d81cf05e21bdc13f826918361a443468fdd20363784590426984fe0a4c33d867f0d060a3c62d81cf05e2161c37b852308c6113c0ad826903f6198c4988b09025e20ac87f8c29059a02cc0f387a50f0604fc0708125151120ae341867b0526148c231814d0b5a080c61b466384fe19ec62d828f0d060a4c2918463089e) (ReplayFast.packedGroup 6 0x261a260cec7005633940cb81af03623114687803109d6143c7be8791100a13046eb8d1c898300ac67281b11a1e065c76381af188a00c47be8791100a1e1c28784eb015e16bc0a88499092e125422a8457090e112450b812901a60c3438d8215924e28b2069c50f0b5e125c210842308aa034c38d84f516ca23c454f85b109820bec5a7822d042a2d5227ac5af08aa125c38d8421084616cc2dc891d15c2130417d8bcb045a2f8c10ac21519f5034e2878b6d181616e460b85390c320d4c68540af815e16bc0158ce5092a114c22b844901a6347427a83e70c3244ac0d78129147216dc53844f5815e034c68e802b19ca13d468781a70a1e1a6c5b285b5149606bc5864a4b834e285e27580051a023b1c20e8a168d3713d4687850f034e13ac0028d011d8e00ac672841d0b7a16dc34d81af142f31140188f7d0f22201429b85390d1e0d1c1a983511a36342c68492b5075e3aea34dc1a7000a340425c8b2c89eb00ac672851b036218549ce8c45034a2c3c58840d38056339406984f50a3606c49ce8c45034a2c342de8b2289eb1c7422a84491a1e1aac3488c0916d1034e38e85af0056339424a845308aa11241f7883f1a1e1aac34889de815f16bc763802b19ca12542298455089202bc682830d1a3a034c1f7883f1a1e1aac27581a70d22143c2f38537130620740d7878927de3112069c0af1a0a0c3468e802b19ca126422a84570892034c0a3915b00f2019c41f818d0b7a16dc68786ab04061a4461540d3815e34141868d1d0dea001468080d315ee12c468586131d75034e224830d1a3a115425887270e52342c5548aa70c2e1aaa057c5af000a340424c845705ca1bdc68e8149015e0bac0698aa50b6a2a9c25cc6111d75034e0028d010056339424a845307de4fa404e81df18d902be2d7849508a62a742de85b715aa2b6430c83e6800b034c20e8423015e012407e92a90d3609ac68d825d0932125c22a8457000a0c3c18481471a3a5174682871505321a345f04005815e034c02480b5002e1a6c1358d1b09ea097467d8ec700563394102820b032e06bc0d885df188a343c42a868f000a1e4413b8805032a143429b40d38056339434d80af1a9a32dc68a8c45034a034c01d8ec708aa112410281b11a1e3df43c7876d0002342c9928d1d0d561a4453940d38932125c22a845708920b6418783091a3a1c540a48a171c5a06c4355894c815f1a6c05780d3149a343c22a8457089209ac68d86a90d1e04a44a640d3815e31140d28c6d006e1a6c763802b19ca20fc64c8059012e321c0a887670ed21e240b28c2d0972346c3a9825f04d633ec0698cb6815f00ac6728061035e292c0158ce50d3606bc030815b0932125420f8423149a09ac02180291dca20fc0574ee59a3611542248d0f0d523b763478982949b3b746364a2f86a22ca234dcee51a9a00ac672869b188a018476381af145e292e0d38d7d1a1d1a6e7728ec70056339422b844900e206940938a2f0d3606c468d84550892343c354868f14991a6e76384491dca115c0388127196e069401d802b19ca1a6c689940b0f1e1db477a8c6d14964e5c64c4a4b80e2056c20f842308a61124033809d00520134684883f1a1e0dd41a88a4a9deb1a6c0f18d129dcb107407f84570892108c081804302513b1e210822f049608cc65b877b19f538660248b428d371b8c70c402b82ee00ac117869b1d8d00ae2108423005609dc13d822d19f53b5e0dd8204805700ac3c687bb1dad3b7609b8cb69d8b016c039402b9d8a126420e84571dba3c2c015803f006e342463683391d7634049548309028e257276ec177083a115422b84e309ee13c427a84eb1a12344c68d8d0f067231b40ef8d010c1a1b8c2d48443180e30c41d7825f1a2e1a74685829b19f6347413d85eb13793b5e0cc82a69d8f08bc119943d19f53b16682827d08aa115c0bb829d0932125c24a8487124e2562760cebb19b6076c6634ebb83c2074c68947f1833600c412593c71e15101e19087f1080d17062899381280e1702759c4bb0ecd1dce1e893810f321dcc060455b869a0e644bd855b13c93aae30c84189cb30f9ca6d83e09c3314042214e17898613142ea4de1803a008c0634dd3a0f2439434890e09b9b100c4f24dad88be1c441f34a05869a52fa1f0c4ab08a60f842504825814e031a143c8251b5a0a1c76f824d1e2d07360e68a05206108f600c801f018d073611e81cc9b5b2094143824504923b926d2c1ed271535c688482fc8bb7447438785d487d708242ed80ad18f20faa2edd3650bb602b493a82509ad339f47b481e32171343606b80fc994b173c9484c9b81c2491a62ec73718b932560199466973300cc5cc46cd8d621b32349c7310d25324e3a092dc908722fc4214c87805a4e5a218c7410861320e17c94f098fb0444a554c5b8d0636b2614c8bf28a530762778c1c939719dc4e548538542214a612c74520c91a6e211869a969713dc5a54855834a2152603c57329c9300638f9254975f1cdc90542ad86360ab25c1cc93019121862518860916322c40644b77894e49725bac46925a9062ea4a818a96c311ac8d44b5b8e62505a1fdc3fb12952d4e20f8c9a8d37115c34d4b51894e50b2156d4370191055e3919132800b1a3c2738157055a0014a0187b8969700fc19245fb8bf63ee43644b21972a2a6231fd309032a))) (q (q (ReplayFast.packedGroup 6 0x291c4ae82d10d7e127c24b84ad021a341c91981470e0e1c3c3868aa51032277c396885329122d3a2a7c9a50d6e0b740838a4705a21af424f86af181e19942a78d072466089c383903f21861cb4527454f95ce153c5714a4f9742084c5e8472b8e5646e2523c9c5152e127c5238ad911ce29923d9c4730f65291e0838a47159e293c59182d5093e1abc31a872d14a21b3c4738475109e2c5a56bc319019237842e683ee959f291c0838ad71646293e56786bd119e23345278a1e95af127c357872d14a212144738ad69647127c53388e715b5291e24f8b2d148d2a5e54b8b2317222abc5ca8a468f671ecc32986a29647041c16a81070e5e2a5c35789c51646233c4668a1f192e328431685470d9e4fc45684b23952e2b3e5ca893e952f041c24f86af152e2fa45c886350e560b543678857102e2b3c23792191a0e2f1254bc49f152e2c8c596c8e7155d2c8e5238a97820e1cbc54b8a6714a30b5424f86af0c6a11bc3678857143e205c683921914a12a5e39786bd0d6e127c24588e71646216c58b87f905ee44d43bd8a9715b6474c56b4b238e5e0b5435786cf0c6a2b6a58bc857102e2b6c237921915792c4631a872f0a5e46648408f1b1012091c9784a7f8366159a527c8311941293617b89f593ea5062517d1150965213e35e82f714991c2e33b86bd0d6e12b41139449109e2472144c2130e5e4102142c49f09160524089845126a904ae09293950241041e24f81070e16239c083870b021a127c5178a4f0d6e2fac16482dd020e1c2c08682890d7a1afc3578497095a54541138bd3042640f453f82e50e1a04ac5b58a170f8a3e6c3da8aa5050a11ec1508c1894ff1c2c54681068f6713f427d916e8e171adc4b541078512293c35b849f14d229d451582f911aa2a1c58b8a5f0e161ecc0a48107164643ea385c6b714d21abc8d38b2323390a2635b8b1114561af424f82891a0e089a144cb110e161c3c52786b72426297c99d86b7162229fc5438a69025e293c164870f093e1abc15086710292041c591828894ff2c4435b88bb117a1c2c38284ad14fe213e24f848b08e6447c3558515109d29fe58886b7149e2c5c99d8a5f0d7a089c534870f01fe29fc0748ef916470b9c5204b178d6e127c6838a2a96231adc387849f246625aa4facc7d13ea44d406b8af7a70e0482527c6b7093e2bdc55c9233149d2c3e008808e95ef1adc5d182f915712b8613d8fb6954b422c31f4a9d8a1245ea478c8f11f5d2a5e23a8bb2952704bc8dd821a951b127c9194a718d7a11ec526c111226a1dec0924a4b84663db251cc1eb03e63eca518cbf50b5128be3838148942f07e40f68ebf10323f5a48ec6bd0d7e125c256811108f647bca7c947709224c4c3b248f183523c9a34dc42328f516ee07f92b88b6b108420e86dd0cc116c62d88d6c8b6733046bd84271ac116c66bd868f1a6d13d63658d7289cf125420e8487250e18ec1b083c689831eec3cb44b98e3a1a445a0441f8ae6140436e85a48647507429c421588ae11240944127883a114c224837506ee0ec4943402f82520402002c005198e049c67c8cb7005e54149808d01027a31b2017c215188a0014663812719f232dc0178197035a06dc6728cfd1a1e016c28883231a120d4403b8767097a060c13b827b043233ea191c05b000a331c67c8cb7005e107431d9215068e08bc13180771d6633ea093c215000a331c20e84530892346c0938323032e06b40db8ce519fa343c273868f083e4a1c31d850b06ee0ee41d783b11a02344c0f28c6c883f343c2888c4500b634240198351266d0c8e0028cc7009e346c622845308aa11243c581711a1233f427f8d0f0d520dd434781ab145d049e67e8215188a32dc0178005198e107422b8449024e107c0cb81ad036e3394687805b0a22139c34783231a1218ec1a39336883f08546228005198e10743c58d09084e28c40cf81ab19ca3564687421599fa001466381b5092e11542438449042a4df468d8c8d0372219c26185051a1e1aa468086f11a261a3c3658b3703424e746724215996e33f40028cc7008a06d420e8455089232340dc878b0a12343c6848d1b0d52109c3478b31034233946a693d8800b001467e40af86a23252015c25101690016763802b19ca056c210841f015e345c2909387188a00c40d280050ae6138427184f90a0205946878d1b0f1a1a3c69c4005800a3aec68040d38c0a15cc2eb40af8b5e00ac6728497092a114c22a8449015e034c1f7883f1a1e069c10a8d1d0e261aac34885e7167230cc1018c1a842b114c24a85af01a60f9c057849708aa085438d830d264908560158ce508a612541f783e7107e343c0d384b9035e4c9424c8497092a115c2438449061a04a410a44b98932125c22a93a922560c348ad871b152d034e05784c109ea12e462281a501a62cbc58b85bb0b722cd450b86151a1d034e25c8c45034a02bc26084f50b5e00ac672849708aa1c6c18680d31a1e18549e59271151a2a4c2dc8a9481a712e462281a5006202bc26084f51d8e0544275850f142e3df43c38791100a034a25cc0af098213d42d780050056339424b8455273a4e6c28d8d0f034e12e438d9271061a2a4225ccd01165e2c5c2dc84b9166913d62d7802b19ca125c22a84491a3a1c4c27a939d0a36343c35581a70d222ce227ac5af092e11543898c45034a) (ReplayFast.packedGroup 6 0x193c35281bb06ce34ea0fec10d1e022cfc16c8b41151207f403c814d04562d220fec1fd16d20bd453f87290e4e080c5de41fd85d604345a781c10d6a0b1413b8309022605240a68fe7044a04b405f8fd9058209ec3e387a703f92a267808a8896d32e3c3938b8a96830c245a04b65825e19bc5a24b55825e2d125a7c1c918f202ac0a34b458d6a0704175941125c92d065a082d913112d0608682d9167e3c0487581c903820c3c80882eb13612cfe16c89a2967b01140dc931d0d492cee25292152a2620ba59cc4a508712cde59b8eed1fe6090c7ea4b37966e3bcc11a8fe0966f093c11b8eea96630ee4263877a965f36cc0e484c52a31209e33d91d10539037606e81348bff15cc2ff8826965b2cb459f82e916792cb617582ed170d2c8e2cf80b88ffb004406e87fc962f4bfc82847b397761ecc7734b11803e004405a4a5b801e296a499c69b12652bf6284855495f701140b64aed88f6464a499c9330941159e28d939d0acd2b9e17b8c7c95cb19dca504ae3824a042c69e4567822248c488c8566959f1db46434aa58d06045c14e94af2506053254fc05f019a032c099923301152a0e3978a828e431c8452c4a9785d649023acc4cf0eb11bee3588ca30df52a5682c8f5f152a0934125909904ca3c3254ad0591ebe08cc81a4a8d825e4aca53fc113022e05342ee86850b5929f633b80270e2929c63978b3a94b3450c449c2d11125294e0868b452465294608682f9029a239c24f873f26621c5c2e680c915fe2c623fdc0e908591f2e3e587fa949f469c15f4627844e1894313945c949b2ed48fb43f98c660fe22fac4030be929268b188da9207240c0904a4780f248ca522ce651e9e07547f14a17846608dc7c2491d81fe3434138490d921a247479781dd1c4d24760f181d71ca124367438f6f03aa4032485c14f03ba078c79548db88ee19dc39d922491b3115488e918091a7124435248cb89de00e419048c3814e032a460c71b0c121c52459c505191a0ebc45948b9845e040a459c63b0f1606dc1bb48af83aa076466948ad89864f0a455c1a303da157a3aac4ad09561762387c6410c55174e25383c68abf00b49e640d981b2046a1acc4a323790cc62398464828b14542b985d50e221c3c2e984fd066205140328d79014a12841d38f2924d90cc627e835908ca157c2398337066235e40a183a680cb01943aa4831836e0822383c4a70785197e88391190abd151e32f917487a711a453e42898e5e1c1a083cde31b820ae46ea40278512009c08382f72929041e2a38027115a151c01384711062041c523812f0d5e122c1e988b5115622bc459872f05ce214c9d594b311710f4e31c80e9090a1eb439787f3147a26f43e083d2909f0ae45e3454fa8b63dc41199048804f009c2a747058d1e17845de4285850e1dec0e6423b850e24ea07dc1cd1275009e2a38289020e291c16886bd0d7e1adc24f82f9109e1c14381873d061e05240898d07029611843bb8819004e4adc14280ff01f624ec11d81b7035a149a07dd4ef01f6230481a903d1f3640947eb8ef703e209f41278b8d14b22de2460c8c305723c3482c88c11f51230e7778f8b1fca2306121827b148903ee81f8fb521322d34801402785120be4427830f0d7a044c35f849f029620640a484510e7a151c35b848b1182009c5d9828522f603ec81085010092094a460c49f0512213c17c8a47020e0c3c35e81130eee1afc0a588190e7a20c42a386b70cca03fc4a5893b0476510c282858d0565213e14482f9109e0c42386d09b0e1a4102427c6b705c120c614486b70e7e153c17c82e106210f4e173919c862f4aa40069344804f009c00a831707a51c3615c90048a9f24d42a3c70d0a9e151c24f828911ce041c52386bd044e213c42989690e7e127c47386bd093619dc650847b25362b5c41888c129ea230a427c49f11ce2562386c2890a8e1cfc526470b861247d22a3c54f093e0a244738a47020e1af435f854711b2236c4278b010e7a328423d870d09221c2c4de8a9529ea2a9a427c49f11ce1abc429846f0e5a26f48a5884f08ea2bea2a3c107148e0a242a7849f11ce1af435b86af0e5e12142a388cb0d060bdc088884f29fa0a6423c84750ef619945768afd024229fc58848cb92b2214c4b44547820e1cbc52382890a9e127c47386af192e328423d862d109e086c428885b0f82203c8cc8547233a0b9c4aa45479192232c2a38ac08f673d7411a8f4e8e0f100c653932c8a9f0a2424f88e712ad0a260838a470d7a1adc16e8941134a0a242a78277044e1c1c1688213206a0b9c24f9233153d153e2a782890e0e2504538849f24662afa144c9a50a9e2504083828912161c3455f890b0e1a243423d86770d7a1afc35b86af092e122c256810d11a62f3c2428bcd0f66478c27048d38cee242c386890d0d7a2472144c9a50a9e250423d86770d6e0b740838a4705a21af435f8497095a09dc109822711a615940868289151a1c3c81e8aa51f36285c5b388ef28ed234e0838a4705a209dc35b82dd134a084c4a0854f0d7a089c820867711a2234c3978ae5123b20c4222470d895a235c38648f191e236e2386c70b123a1c3c89a454f8a9e2924527854f0d7a127c11382770e19293e2a786b705ba041c52382d1093e1c341099025054229ca386ca211a0e294a2a7c54f0d6e11d44d282dd020e)) (q (ReplayFast.packedGroup 6 0x4a1c8d09214a1c739fc0f190bca1c306ac83350d99cfe420485e49f78c2e0db420c4907920e27da846c5e12705422ea3693350a7141ee2828c8c9e9741ec2018f4aa107067c833508183c63db283dc9f7080a279283cc27d246d41b60da81b720d941de0fc90c0a0db2ee485b506592be25a42978966a0af075473f4be98fa6401226ac4c709aa1692471c66f0d62238a3d2d14305d21e925f2cbe517d218cc5f55025a17a1bac0f19024a0a3399c7a881d51fc9413e73390499ea2078c830503f83fa0b8257dcafb02da013c0904765951e1d9281ec475242a544ca6846398c724bec54343a187421e0281ccf67046640ea819c0d726d540c605989d6a04f3da473e81d52001409667c8f6ca0434e2434281909fe70c348334d05822e0bd433d91590226341414c477593824ccc4e845c7881a171c3ba4fe1a66626d23fac66f25ca1fd48e94fdd8d66452a3f4c2f5292a12bc3f44c9d88ea327458c4fbf85da1bea2ddc5bb01cd3ef61508f3e9f7318b431991c101cd087e7fe909303d23eba06fc0ed043e037a0c0c181280e16fa474c02111d13e8605c84a32699230634188c0959f128c8e04547959e1e3a2a1c6bf0916150c23a80f70a8d0e2600783889f331ac44b24f6b94aa0c7c52b4f5b888e1e6a1c4c389252d165e2cb83c09e7f03a4a4343a18fce0e8278dd2f712a52ace559931699ef2db467b465b8e86196a552c2fb15492cc61308b30897708d425d4ee58bd23b92465c1a328d11c3e1ce88ca8c0319d438745b58a0216d220fc601083d3c5e13192cc983b00cc60e49cb8e7a272a68dc4751a353c46026921e8b8b17242e285cd019213826afd2910b8a1724a3080c9226d34d669a822693b714244ed43f3871e0fca6aecd5f1ab93c363a092da9df3068ca6a4ef58cf25442773c4ab25e9297627c8a5c8977067c25d475b8eb61baa772c1f322093b1e3a092e095671a245594ebf9f363afc0fc903c9d773c4409b8e788c6b18b431a91c112ad19fe86f826b22e5171e22f867f0b8d17061e881f90b813ace08691ae9ccb4ccc50943d5a95e0f540a64dd7a5763e622a3c54709c131762cf840f29160cfe1c490df064e103c077833e9163317430988b09ae71cdc8c54bb386320c6c5d94d71a0c63f940f98ec29a3f193c88b87412555194e39d86770ca6195c321916111f134764de89ab141e4ccc4e64d0fa5620afa46dc6770e7623e446d865329d110de23d865701ee45dc21b81211a8e343a329c4730ca615343514d138cae344a68dc0f51255344e8e88d129a2f1f048f64bb5976a440a68acec303f2418a689c65701ee10dc8bb8da7066a1a92685c4730cae03dc68584369a1f0cd43544d0ba2ee409a684c67b08e64f22683c3e90191341689693569a0311cc32791e099fb19ec8974cfba2e6158a672c3490b49338e228814698df31bc1384c95821a12bc95e8a7f192a00a2663c8fd10ee00a265bd0a91ec606747d643a5874a02e2656c0e122bd328e00b8194993331b414d447f894e11fa2b3c1e31ee106ce14d86a90366159a64acc0f10d531f6878802898df477c1374c6d88ca422ca3c4c45a60a10b2460c2fb118130b6a798fb69187017c4614c2b8d060bec6374ad786362b5a60dd17b251d305e2e780cc850740947cf828320b1303e24c814698173ebc2f68fb094ff4af4062802887ef0fdc33185b923122142527c2f527ca080c53f47e991ae294a3d2ca4f10c51e868a287ee873f02cc166858f0382079c3d087a50f821fa41cf8bcc95ef11bc14449f582221a0c17b94fd226a4b444fa8af70621168e33b90fd0b4530267ef841497eb122424d86ec97db009c91c4be380f2294a5f0d2a9252d174e1bd85d297a74f5473f42cf825e0b3a5e8c581251d28be7df87ee85971acc1658a2e979f044423d92310cf6455c3a19456905b1d1c4164bc585f61a0c5e24bbd8ce62d1257bc25d15ed237623d8cad11ba2ef25d1c7c11745210e8fe914e905b47bc2ac847b0a8220b2167d3f525620b3a32dc4a70d6e0b648ec442fa802192432d86b7095a22fc2cf84a71086338c8b08455234a35c41c3944b085e12825e6c2e71b312f2e175924e91f3009c47c4bc7821a43aca5a4bc5a466127c4604bbd85ee11ec39e92cb14f916763948d1e8b2f165c2ce4bbb89fe14243544bb387de03225d6c11705ea19ec14e899722b604c40a687432a0644b4a584ba383820aea5d0cba117463d940f28e2a974707840f18e7897433a747bc81df21610f86034845309420f849814b918026006c23d847701192e3e5c882d117452e3673f90bd03ba4012593cfe503d63b0a485c723164d053e4858fef029e07547ab4a1797da1c9c5f44241848240cc7a7824d20ad090650b8f5d048242325c5d30d263a1baa5c3c05b0a224ce25bcc03329c52db618c831b07ce03225b4c0a10f5e449c3774b498fa616043774b4189ee104a323c4a50d72191c3764b3f8936172c8fe462b883a5292111c4dd0cfe00a4111862a9677004c0128102964311ec2a09137286a51720fec1fd05b2255a08ec11f16860472519cb2114652a2600c800d02051f1e23d91930222455c13289968f0b03a43c291d28f4f11d459d4367a7120a7406b8d4684ab296c5d641fd85b207f449d422b8082533412a41fd85b207f4184914909be010c3a1810d02260534081805f222e) (q (ReplayFast.packedGroup 6 0x4c0437592a9040a47dc7168e5f0c1628e493ccc8312a9397e015892100964aa498086eb040a47dc7168c8312a623c625888439f5a41740d090a8805700ac956432381720e3ca6692a911e24b740268322805700ac30593088b2f210c8a784a7098e397c24d859680574ab405c93090c2e102c01583171471158625891d8805702e42ef861b081e0ec490c9279008200aa035c06b0ac14e0e1b6825094e31ca453853758d7e1af4454534591ee4d129aec5231947328c0e45355951e4d36355847701214d2e9c3941927354d1663c92269c97392c6054c378e6230da99fc57d267d33569ed8cd4a67f42c42f190b28c9b19345c18a3911e645d2926cb83147223cc2484e4ba91e17b47ff81eb1da115f62f385ed217115ee2be852125064ecc0c882f70d0601b438a849b0af6392a817c041205d3bbe0cc90609413282482e457d8a2a17642ea8e170afa493431e4edf9dde3b7c0eb8f12a6773f9483081d71ea14c169828de6a6731cc4a1d4b818e621cbc5c053378e62266a8eccfad1ff607b4856483ba3b220ea937c44524de06f2996cf87044d2e4e5c994f71f3d2e4e996819b17263d42996cdb10332376298ed31d215617b4854531d8be217cc8585317a62e42b42f190aaa62f17ac2f890b8a0530e148145313993e080c30d83b124320d44986d2d112f14c2625892d4a4db4994a4e5135993e486497083511e121f744118539096a143c89a52679b8249b46f64a9d82b22a72191cc9f25564864970851106a20c8a92bd25724ce417c0cc8f64a60b3d8c0cd8faca6073da40eb9000a5ff428c7d581f91d954bee2618190a5eb1a44a4652f180ce4d1293ccc9f25564bc493c83511bd54bc699e92dba5b636c290cd21921413b269ee8b269bcb42c47fe81dd1cf130863c583731842308e9758de49843056460f8c210d4a1c8c2848b1b184619142e24de5a13e0d4c6f24eb79d6e3b22975c34b069a37a2593cb271f3d0676712819d1cf14b8627284eb1ecd327e94e90b0964b001464f81eb19d9242e4858b249d6f4b8475881e91d6d4b860fa81ef1f154b766d88deb25b7075c6e04fa9846a3b7a77bc23304963bda764cec91f5207ac7fb4f279e5a3c9c0f58eaca4cf499c92b52d5a42642aa968d2d11eca36c40d58f50a5a34b440d281a71bd14b4682f81a91bb13b3e8598ffd03e63b3a966cff71ebe075c84a5267834206747a8521fa43e38e291dc5ad1af2130c0b8418f831e0634261800d02e1481e781894c962b497458a92071f6130be61790ab247639ea8c4d0a11cea07747fc4b15a4ba46240d190b1073a39e2589cb130e5a2c5254ec677251e1a949328527153923c693388f0a59742cc0fc8ece9c1f3b4470781e31d594aee7af909503c639ca913d21f244e078c85c81f91da14ae62c087128e2f160438b52b7a44a3ec2955d20f1f614a767b281d71ff9499e933819d034636c293cd0b921623d9c7ff8deb1f6213ac77c52779da249d675681d71d6d49c66e08ded03e6368a936c1ed1b71499e7b28de903363eba198c41d0661497684f8de503463eaa92ad25d24aa3ecc0f49000a4bb3fdc84b81ed1f511c668bd84ad25a21c64227936ea4af3ebc79381a71f3d49560fb81f11f1548ee1cc90a0a44f3da40fc8eaca44b38e40f18f26a43f39f40fc8e0ea43742ac769cf6303c639da617cc2f07360e5c73a4a3994723ecc7c581f31d6128e690d8a3903da3b4a90dd00103f23ada90ccf6103ae3fe2909cffb03ae3d8a907cf2703ae3e2a905c5110a6d307e60f872d1841481e1ce8e388c87190c88f51f7a7a605b40b886550d4947ce1748ad891b3056435288d90d55187e27f861ea3c7267c391899ca3c325448efc723129d236628488d8a3b312bca564c5ba906278236dcc5b0db506062898180a38f129c9a751bb941e1c8c506517b88aa125c38942fd8d7e45ec9a5818905f946a64cd872d133945163938b0a96fb4e945be4b33a28a2cca8d0c44d089e467e29392c6a31f029c032518b93061c9c4c351899b2637ac1ce8de49c5b38b4a428a10a2eb44dc8c086ab089a149a5bdcb7b0e5a2df28b3c08f012211ec43551638ada17028b0ca0b0e4e283a61ad3b50e5a1c9c61a514b941a1cb45054cbb9a9e34fc2138cba99b3278439689de96d733645b551458e462cd289ac69120c5443628785131f5d41b683d8df1071e0ef44908dfd214e42dc0d6906d00663c247db87df00b6531a87dc6d7230517960f18e7e80af015c8708df1270e179202bd10d1eda15fc80284e500ae37c49c381b51f6e1e2c85382090bbe182c857834b257e43ea02bd10d1eda012c1c780571f6e44d4857912f20cd44d62bf9005071e0ec485380af03d64aa476a512f80b6144446583531036207441184bd0fae1db49c28f0929ae09ec8538f192082098490a405780e214840d681910f16015c8538bb9222b3c2401994c8a21b15fc88651098a1e37c41c783b7077a42bc8538bb90bd213a4191c3231e1144160b8800f03a118c627b803f0336016c1a6946526e917968818fb689e30174278856d071e4dd43ca8631214e44141d885e5215d18c63eb851302a20c4c01f8b4b1002104c21286310c3a08bc8b390c2a20b0ec488290af0b823b52882c04d25512f4e85e8f6d03ae40140f18bd2a207068483350fd98f23b5287dd4cd1da943c602f808ea1cb) (ReplayFast.packedGroup 6 0x182c04a40c1a16214442ef861b217253642b885bf21421bd427480c0888f00ac1018035088e182c28c85830bb7027c4c7895d291e2c9c0a3869108a2118c08686ab14e5165e6f48dc11b4626146ec45198962484a223c02b040628e44c74181a0be4cf482d40c1a9861a246c14035805600d40db92b727aa4aaa01ac02b036e00d412981811cf635246a58c790181085e394899e818306dc129815d0182080c056934510ee2664059933713261cbc2a48553133a0a3c8d140c1841606dc3039227131d00d601581bb030237ac0db8f67006241840cb8035255202e40268049071e428478984f704963c2c3c3878f097a1f74190834d215631e45b48fff1b4a42e204ac4b1215500d60c08ed1005606ec6f5805b036e3d9c0189061032e02e4588838f0a32177c2cb8fff03d600d428a84b121563c4490c84f7012a030201acfff03d602647b38153262e42e478893810ae248643ca879b062613dc01a8757088e104c0aa8217045e32ac896903a8b2f15fc05083652172497c02693811e2642843ca824b09ee1e2478545898bbe082a28cc1811da200ac28c820327aa3ffc2a2c1eb1331146601589dd0c2e181c2a243a59d9a07ac7fd4181805606dc1d282530302178c47b8d68830306dc1298a3b11ee06021e6cf5103c6399a0c0c1b70376165c02d8253032e35a40c092bb079a206426284cd231e197c4a543cd836e489c4cc43a5805606dc53185f10bc60e9463c92d516d24c0a1d2c02b036e06ec53185e3162a16242c78a3b032e0f340ae857f01424c5c5d98f6920c63c441d280310172497c85183b51e2a092ca05878f0fba0c843a78347217e105c27d83ef0a3244048ed912718361bbc54143cd805606dc0dd8a630bc62c542c4858f0be228ec0cb933b25aa3c4490c93030a2a025475b80c1a59a1cc472f409580662c444748cd524ee016c0cb80730ece1da43b887d706420d1c20b83cd012a003c00a80491dbe240c3f88f271271025605c83b5016a025404f80c1164a176c92c4b15a5ba15fc6f64a63805628ec4748b1114c64aa404e804916292da61ef8316962b0054481894a94c7298c05c83b5005628ec0dd81b7162a15fc28a8cd50416252c090899924be2c9404f896711ce449408692bc94c700ac0dd81b7032e298c02d8b69255201340248c7916f74b5490c8edf069a30747aa94d696d300ac0db8b150afe4c2258ac02b14764f5451c899894c7379c96e857f1bda15b42e08c791b4528ee0db82030c2e181c2a284b11da5165e6d881e31b2515165b685590a8a23a405c859719b1282605790a6930b139497a455b99ce1cb49c941818ada1bdc0fb8180833b2da405c402b8ab628ec015819d1309156e5048a3b033a00ac73f90bd03c63db4421855a941328ec0ce802b141226165318e7f217a1e2c059898112f6163451091c513092c4e02d946a94c7067401590d89413067485e802b1cfe28ec0f18f6d1306156c0dc90671e064df4504455b8bbe39fc7db90bd1be200b42ad90b709ca1e2c5dc8b868ab739fc30b8a63215e014c85383c50ab5298e27f8170947706747db90831be228ec0ce91f4947706e488190b6941304dc78c493797022dea478ca831295210e64681b923ed17161f78416833b0674104426991ee489a0cec19d062208120cec5c50c2e182c10282690f160674015884305f22b5c6458a9d231237944a98955147203346bc840d21e22c5493383510816307a421c2050b8a185c134819d1c5a1a9458d89db23c11716102831100560814134878b185e0f142e282f912f6210c30388f09087322c30d84ff02e235e451c89548b8b067401582690f1630bc1e2897b1c5a171430386a510863084461c5091919171630d84ff037205c4027858582424782134c2050056094c95b82690c16185c6b488c325761c5c2c286f7133d16160fb81f51ad24d947074269840a0674134833512a64594415426980564adc129819d04d238b438b93450c0e495c5894269840a067471682f9066a254a0cec02b033a453c51085810f16094a0cec6eb040a00ac134865129d6094c95b815d1abe161430586171ad2230c0ce92ba8b0b00ac37582690ca253ac12988f70dd6193c30d8557256a30bc4bd833589622822134c2691916081413485851476185c3758509191a53ac3c5802b0dd6276c19a8b15126d1616375850902e20054a75864902b24d3c35b85c5191612242c29250866b1bac4ed8334947700ac10282690f1630bc3758509191a53ac4ed8c8b066b462c61b8a3b0382298a134c2050056094c95b83350c16185c6b488c325761c5c0cec6f7292609a40ce48c3a56e495c63c8953244e01e219ac2050056094c95b83351e024d144aa43358056094c46188f700560cd48c548c38056094c47b802b0c36094c05692b71ab653b48c58b931326230c9134d5b9ab636ca712c47308ee18ea510c48b24e50e6e0a38a20866b186c6178335260a472c980819b1ece0e6c71253019bd60e6c6c951f78a121a9261bcf8b1fca067c6e04b85a3922a725bec9df0e4e278a5b4c4a716d12cce5be872f0e522e1247ec72911f929c65388b32805700ac1044c35986e30d272fc05b04fa05f43cb82518f760aba015d3d50056012c9548e5f1f6e401476a81eb0f16429c49090b7217a02e42c1838f00ae02bc30d8df1081e094272fc02b0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac05c838f018253648508f0904a21f6a060d0b1263a42ac1a980c1258627aa04ac0b9071e06747ff8023217202540cb81b1035a06bc858933f267637ac28792e10d2244d429b94d9009a206c85592a910263b9476840958412015e015802300ae14840c881ad0406025202bc19d00ae02e40118369040615141dd4519835a08121ddc2030c36103c81793131bd502560ce8057004602542ef80b9071e186ca6c8205032e06bc89a8dea833b008c2bf8023033a4e1c2d780570776146405c8209162a4a741c781970bda4cec34882692432536494e85ed24260d4c060926d13d50676011819d0aff06b42a2419d8046015c1dd8519033a4b742bdc1af0411067605c838f267e08240cb913529b20134954819c8a33080c05c85450a32148401581908a8b160c9df801725f51466101861b081e40bc98992da8777082c1dd860b004608140d68518891f47bc54781948777015c1b4933f13b90da602b933f0046186c1028197035a06bc05c94d925ba0e3c89a4119924206c441f851b02b6181c3aa93b31afa0464006801d00da15ec22583bb0d064b0417b871513d213ec24b802706d24c6c1ad827519fa1d9468643bb9c2e1764888863c843f26644ff85bd141d015e02b8022833b4c0c93a921328524eea02bc1b11afa00ae006848e8047087c0118fb7217a00ac0ce90b700ae40142a285e1077515161018c791daa26640fc83bb91ee430202bcfb707761784860805709e3077473f43bb89ca065c0eb81dd1eda39fc0da804b07764aa495f8ed4833b00ac0118fb7217a065c0db8f6d03ae40142f290bd0afe02e40ce90c118f23b540fc84f0843f008c85e802b0a8a39fc10f81b52101087e01185451cfe3edc10f90b7217a00ac2cb85db217a419c2c681371e3233e481286a51e0630622edd0671be2065c0ee9005016644bc85789dd21fa182c83b898e8b2f008c86c85458046087c85e802b0a8a06d4020836522a5151685b84e51f6e065c0de804b25523b541dd85450bc2430402bc0570171151628892bf0a72401440d857f097a4e0486043bb9be22ee41a994d9215d087e01190bd005606dc7b685e50b12008c7db802b037637c402d821f1daa277404e81bb1be206dc85e81970c2e4aa492f8c79009a2dea10fc02300563edc0cb90bd13ba185c30390af22c643020c0c07912a903964cd8727133d03068a591c722c100d60508582804700ac01a80c11f62302c7d780e50406008c91281b51f3e1a4450586a519f2252c6d384630889008e01580e5040600d40608faf18163ec40cb81810172483c0da804b0b0636e47cf92a90046027c348821e84d30d44a5c8f08843f3ac47d78cef1332282c5bc8a391f5638941dd88d881cb03047d880351f5e1394605802b032e03949128e39036a07746dc8f9f1f161a4410f8eb126ca3ecc8868537103a20843eb87bb28b215147d5421f96f23eac90a822f190e34e43b540e5a7aa00d40608fb1241e012c2c192a90bb5030601a80e5018223dc99f40c181ca31e406080e5043e3b443778998843f00ac01a80c101ca06040cb8269036a087c47b84e50a221d3c4cc8d15243e1a4429b881d10421f5c3dd945925fe151690a8323845e0ac210fc99911ee4b2a0c0c0a106ca160c02081bc81cb030401a80e50a8a060498e933f23560f7c20b85d915ca082c78082f91702087c73185ed03d23ffa0c0c02b01ca094c0da80c1006a379419190610d220602191c3231bc9151601a865f0a8a392c93c82168a8b03042a280e5006a00ac6f28253036a0304191c5bf0303252c5058153a50a1112072c03501ca02742c1831706464c741ef933e81cb030401a802b032e06048588fff1da214440f580cf0f2a1f5c05c838f01ca06d46f58f092142536498e899881cb02e41c78b111ffe42c42888ed1019e1e543eb878903d6017404c81531ece151498e94d921420c4c057803f169637ac7be8757084a010411780e502063b7a2a2cfff0a8a3b420c0c0c1006a00ac0cb80b916220e3c3b881b50b2e016c3c385ed0a2213940c08691298614dc40e88210fae1eec78484b112960e949428121056253641da844519f208bc81e9311177e42920c0c4e51d862c9c7f2818129a653641a9905c8f0f00d4060865f0172523c4cc931d0b1a0ed410b934f13391dc60cb8c9f24ea17b4272933b00ba144434894c30a6e5234793881b104212f43dd923704ee09ec7eb82b1045e093477d90028b2f37a42f685968cbf082c060c02b0cbe030463c82031da2263c377c1f911ee42e2060c65f18f2197c47b802b006a030432f86ef036a080c2ef81970e9e263c965851109ca34543488537103612f49c2827704f63afc10c86eb253233623a7cde91b4637646f684e500ba1a440fc94c28ddf177c134c19717420f34707805d25c21a4413494c28cbf030401582030bbe00d40cb82531bca06d432f8fff1bd639ec830805b0d221bbc85c860b21560d4ca70946a8ddf07b44c7465f818200ac01a8de504a606d40cb85bf0be2111c32f860b09623fec0ee8e768cbf177c28884e50a6e20843dd881d0fae094c158822f242a4624a2c83511cfa3be47274447888e399a2f8cd9303ba37022dfc69117b6111e0ee8fe481834f542ef803501820c8c02592a8818300ac1018035032e111c8588fff1da2144402e81eb019e1e6c3e880c1012b) (ReplayFast.packedGroup 6 0x1586306802287f7027493543dd8ab2155c047438d80ca015c01183bb07190f368f5934887771414256917b25224a3c245849f19ca18343098b6d15390e36011838d182a184c2b08b6a871b019402b838d036e1a94011850502b219445c5801522ea1654105438d80ae008c83d806502c2083c9de878b26da184c1b98ec7180a242c92e92eb00120d44854406580ae0e341dd81b70416008c1e6828d22f612b4282815906220be4066823d1bc246841fd83850afe0f741d9806524120d222bfc3e71b5a0d0496343fba0f614142d485a70d6e47542bb90e508be36b41ba8418879b0e3451c8216877708241c6c0230c260e3401180570c262db4282815902e2003400783bb040a031c1e682f926c50f3601183bb040a184c02b80230a0a05c4006800f018e518c188856112fd0eee011805702b228e48d488b101c90e36101856107190db60128134842f4cdc4cc4065a34a467a02bc02306da019402b821701334ce48a540578776026402b83cd204e0194a0c836d00463c0494891d51bc2513c11e84630cfa1a0411690ff1c420fec2bf85eb18761064a3f85978e6225322bfc9bd02a61064a3f8a1f03823e2c13d8fe487f712c461d841928fe25343988a3c8777015c04c806522f612b41b68023176628e41fd8937251e0eec245849f10d10fee5d980232522475433e8681096230ec05e90ff11ea1cc447943cd86da082a04cc06506da008c04c9291042f4a3c10385750b4902661b680230416019404c809d01720eac1db945f05f23c0492a89368133008c10b83b7077a015c0cb8098842f0db4011806500ae065c2d480bd016e0266258809880cb0db402b802300ca409c1468217079a0fec2db88a30afe160e3978a148aff081c28c859906d2134445443fb86da46ec011805706da0a3410b82070a32166444c889706d10f361038877166614642cc836911fa23ca1b4c8d3092245d210bc05706da0194813828d042e054c20c855d187e1a9487c894a842f179c2f58c3b083215740e3406580ae0db4011821706d202e41e683b70046082c1b4854901720efc1d5809d0afe081c2d285750aba06ec18880651cb2441c066807907f647622bfcb6d0a8b14642234369841a0da210bc36d004628e447d8207042e0edc278421780ae0db451c8197004602e41de8099166628e447d80230a32166410b85350c9a1a9210bca3911f6085c9264099a2523eb47b18ffb215a3b3484e905d0a2615c49c0805d01320c4c01f84f70f2a104c4008757045e08cc30e80d10eee40da29ac5f30bd642ca28dc005115e31da05ecc0909e2122424d80bc8a3319043ad44f18b4e15dc604444791d243fc05c40b786720ef40268d67016d0db6011836d0c26054a1c6cd830ffe23bc458436d871a0db4011860d00ae02e41e6c1bd24ca508c6ba438d80ae008c1018b2319b10db6011861316da183402b820314720db41c683bb8cee06f410386ab172246821c6ca3900462c8c5b5436d9b061ffc2cf8bb711610cd690e91d4840f14047a6405780ae08220e3cf651cf207547fe40919ebe3fdc0ea8e7280af015c01186130ac225ba02bd25717260e3410381c700460c4419a805706da4e0c02f80911a7601948af438da4ae081c0118dff099a45c41038a0717264dec1b4c56111f50aae54087310e4e2a12146d1610e521cc4509420d876e02e2103c0230c1a495a0e3c20d0046184c30684b123b232dc5864153896230ea02bc4f9292227dc1b683a30b89008e011815309da015c5e941538046071c0118057040e054a035c06b2795081e85e90050a8a13c20e3c1ad02a74ab402bc02300ae071c0a985210db641d20a9c023040e06c499f81af032e015c27682ab27aa35a45d092e10a1e054c7b390611bd600c43488537103a1e247be823320760a3418841538046015c2768207055606c40e393d517424cfc1e6869102a62f4438b82f91601054e01182070362071c0d7894b02a64582155c023040e06c499f89dd038f015c47b82070bbe008c0d781b1032e015c27681c71ece42c48308deb217200c4970850f0d2214dc40e87891efa08bc6558233049640ec41e8f12838f008c02b8207038e06c410184ed05562e841e6869113be47bc4a042aba7aa015a128d35d2571071e02b8023038e328a035c51b1afa01b403542078046015c10381c78046071c02b4207840e06420e3c4cd038d081e00b81c8823307ec4ca405780ae008c12981ad04120464011805704a6356485881ad0f16081c9c3860b1bd642ac1a98250840f008c02b8253035a063c08c8fff1ab2186c85c878b231242c473d8205033a50646f58351040e3b4403385ad2476130c17a81711cc6003c0f886f7019610345b8420783e602cc4c8840f13250466011805704a606b408c8521032200349d993870f1635640b88de50be246241a88251040e0e3470b42518c16094208cc02300ae094c0d68119041109461b98c2f078a279208cc0570046094c08c819d0be2379499f81ad04a2063ca0c82ab032200340b8816d0a12166c35284470356156a155c27704a61e2c8c4835109ca130c286816f045e111c2df82ab137614d2128c05700461464129419d835a3234261939c8233015c1298d59004503060d39060812b1a0ca794057833a008c04a8057041604648588209035a00ac290819526761a440cb8277270e)) (q (ReplayFast.packedGroup 6 0x16b429284cd0a0a05c4007928300ce06742d285ab0c2619ac065419d835a063c1048a4f247502de2688194811b308c2c2406d8ae6371a030c05700da06bc102806d00ae06bc701802320f602dc9a580d923ca156c6d98061035e35f49c3808c81b34e7429180611afa123c9a640b780ae01b40308023035e4e1c7018d7d1766025405b859f0bca02e413f918b033a039205bc0570af601b2046c51d1d9e069c6b8406d80ae008c0ff80b700da0364046820500461c64306941905f2063c9688952811b20ac8f1860d011a49c4767819d035237f428e408d811a4b420ffc20901b301b406c81ff040633620ffc0d900da026206cc0b71766015c0d8815b0046081c06c820303fe4a3c949849f19c60bf20ffc0d900da080c62d40d980ae008c10380b7176601b40ad80d917e20f3206cc06d0ac102de03680230c0a026401185730c0a0da4036c02300da167c05c802300da015c0ad88b101b2181430680b72316039496884ed0339036603680b700ae056c01188b104062df2036c209016e015c0ad8023032e01b40d8820b01b22ecc2ed81ff23664754291867d032a43fc22541ff8f5e23ec9388ecf1ae21a4426484890171036610585730a42175c2ea91b3041a02e4814880280db02dc06c8057035a06c403680b700ae085c14691b323aa09446b88ecf250a4f72036c0b700ae05dc01185af0ae614843aa85d52366196435b82911b66200c172871120a2146c0e383e500da1a442328217129a273c2338475223204840e080e713da03840ff83510f5210aa05bc339004602dc02b815b086216542cf860d0c0a184c27080e717664b4493285f112f625e41f683f312f90ce601180b70b3e02e40118057016e080c2ac815b086216542cf8605035a324c3098bb30be24ad43e98c3b1846275205bc20b04120e9434480570046065c10385d10d4a4994320864f067202dc891838d07764a441f685bd071e14d484e8de70a8a42a229ac535184627aa1ddc15b0ae6148406985cf0ba90e961048057004606c40d680b724da09fc0e38c3b07ca17cc5d840b7816e2b949348b83075e0e9405e40b7a4ca056c20c84170b320e8c1f785210baa02dc8e682f7077517c6103918122a917960ad8207016e46049aa433599b20cd45be45db876e02f22e8c1b100ad160e9688a708a8b1324134451d8a3a3da20cececf1ae206ac0d39271033a409c28ecead03e63cb2270cd5923d653aa04ac09523a912261c783bd04d21222264c5350bce42b2244d0a31d9607cc7fc43e58b06364a1e6c20718350eee00e8802874b056c2b985211c2e1d64270436b8a32124405bd1370d49015e02b80b70c0a008a1aec1eb015d0ab6a6e8505037902de05b820a828b122437083e9089a477206cc9dd0e62277a05bc209016e008c02b85730b4a537c26a84c90996234c04c40b78412008c1dd87d31e021adc25683cd01b202dc0a281bd271a02e42538217164a1fb487a85be828b02dc06c80230776015c780851522d6034c9eb911126ee4c2c2cb894a816f008c1dd80d9016e0f340cb86590fa6015c38891b30d861bd43448c3f0a32081c88b927f0cb60edc1138145037a328428e92af1e1e0ab45938f27291e3bdc7be878d102a0e9439942ad89623b84519414587763c0401180d900ae081c93f83b7055a151206cc3cd00460eec3e98f0100ae03648d5815281b3008c1e687d302a60eec32c83cd0046015c3e9851b07ca05140de90510e2246cc78086b7095a174425383a30942176c1b5808901020d7406c84648bb7146c0a2821720ca523a2e8c02329ba10642808089240d051628a916b01a64f5c1c2840922220cec0a2870687cb0f341dd865900461f4c82880570e2246cc78086b7187e1464103927f094e196c37682270c9e38841f281bb19424abc49d8ef71f510f96253851b20a21adc25681bd0a2a1a7c06991bd0ba235e41f28de1289e029441d45d18a2a034c1138e210ba23c9c11988c514ba26aa2e8c87710ea32921e6c02307761f4c78086b700ae0564282907b036e49fc25386ed19f204842e89349076e0f3432482ad0b9e033410b8b2727ba523a2e8c3bb0d6e015c011850524fe129c3768cf9036e41ec0ac87d31e0215cc29f85db0bca35e406685d102e9179609082171d923aea2edc0570046141493f84a70776196429f907b0d6e1bb467c8121036e05643e987111e0230fc28c8ca5082e03344a58939291e0e962f983a51f5916fe588813481b7036c11245618ac246ea2a2c5150a8a301a28ec3cd037a010493743bb8b7e0eec01180570ae6175428e85ff088a252c2e2c72912a116fe1dd828c8b0b42a46f383512139160e6e081d51b6115fe71c8e791b2602bc73a43bb8046181402b438d86320c6c6834369840e169202bc0230fa6015a046c505220901962228c3f0119015e02b802320f6019401180570776015c1c6836900ca1a9467c8584871b0da41c6802300ae14140db8171009e048447845618e52160a1b4c38d00ca008c02b850502b215842bf91eb0d4a49940ba8641002a014c1b492690b3215dc20c83e70b7b100485490ad0bce087a2bfc561036e015a2b0c209071b0e34032805702b2158476d82f915ae2e122b0c5610046015c1c68065040614140ac861302e24db45b6800d001e3b1c35292650afe032c77a838b0a4e45a22bfca3923c5) (ReplayFast.packedGroup 6 0x79c16286b30e5a11bc0e181c501ce106c31987f727720384428885b10ae04843e082a9101e1fe440b837b096610a41c882f3179a48140c0887512aa21dc4b7811300fa2f1a179c9591372239c086822b091a2dd20e2c2c508de1cb48d7810d12ce5134144885b12c2203c33f919912bd070e237872d0d6604bc37a82c504ee3194088821104ba46bc09280e708f2106c31993b92566214442d87c10552203c3fc82c3096610a40e281c303820e4417987cd07060ff483789ea859f0b9c1674339861e17da19ac73f13e90bf61878e0483cf25340f3838f01720cd44a7873f016611bc3968c91127e04bc359922322fa3bfc428894305fa251a19ac94f03ce0b144a58af7127d079e0f3873f129e253449f872d126a0be4702886d12724ca449e42fd85520dec40841e7929625141628099129e253449f858d289a1acc42d8859101e1e8c8cc89430cfe039c49c87f7038204dc0f342c18ce23ef2156c9af13a209644e042a98d6604bc24142978f863662148c6330d2e0a5c9a3427f8e3e1bea134c58d0b222bc2128c6b50581067633d819c847b02244f8419da27604440f740cd819a06720f9c1f315d1087e8a693b8842f29bc33f8a6c83ff1ad451741f3a71e2afa0f7c25d053107ae23588e2819b03340eb81d51d41067680f8e5b03c63ce2066cf7f03ba38ba030c20b0047015c6f8802300c2033430286130406183486090af216e0d4c0f581ef1b5206748028f6d03aa07fc73f41efa1823b541e8814483d7015c01180cd0c1a42dc8708df0828b25e48e1897c819b082402b8023019a36a48028061035a3db40d890b7032e0514860821720ad0516066805700c2419c0d890b71be2008c2b98603252a01b485791b306a6537c2d286a51e06140c1b989ec819b015c76a8061035a3db40d890b70046051486080cd04fe40120a9c5e9043d033602b81f3019a08f44cc414580ae3b5403081b1216e06b47b68df1004615cc290806d0bae1b6c80280cd215e05141a98153205207bc0ca82f72135033602b8023041a415a030c0571be2008c7db80610c0a184c101860d218242bc85b81a304a23b546d49005291207ac0668e7e84a307e44b7406180c208220f5c05703aa3db4059878b1411033602b80231bfa4aa405c8f6d009a0e3c31890a6817b1304153406180ae3edc6f88023032e01846d480bd216e03348609489042e39fc4cc81eb047b17a4857421780ae008c0ffd109017107ae02b8df10046157c0598bb9075e264a066c0571be2018405e90b70046065c06690af028a0e3c83381bd20da00045cc8e7f0ed6429c09b87bb242a3c641178cf91e060ac2066d49b23560f7c7808dfb01a502f602b80231b5240140cb8fb700b6354c0db8f6d017a4304a44938b03aa1e6473f876d013a02e492f83bd076e3c6485390af069a535a05ec4f929ba301c28a85ff094e3c0435b80d3237a08f4904406180ae3edc6f880231daa018405e90af019a025485b8353028a054c0f58be882a726644c883fd222226520a2c057215e37c401194dd0172140c73f90a706e62812066c057215e3b5486081f907a226644ca8405221e264205ec06100ae3b547db8df10046033485b8145218207e40a980bd0b51051602b8df11f6e018406690b71daa008c156838f075e1f4c853835d2009033602b8ed5032e016c01181b71eda00c404a90c103f24e2c9e28798812b13e4a6e85152842034a030c0571f6e37c403090af012a42dc936926506a627ac6e683fd22fe279a04ac0571daa354c01185870a52157404a8549071a081c2b994dd0bfe301c06986b71e0205141b591bd00420db2030c023040e015c76a81971f6e37c403090b7019a430427881f902a70e3c1d78a08819b015c85b8df1004653741c783af1732429a030c05720ce016c01185870a5206dc2ae8f6d08320ecc1d790a709ee1fc478c8061012b43040fc89990bfa2642030c5490ae617fc603853f06d6196c88b8b3a80af015c04a81af040a015c04a81af00c24e74292939b00464e1c0a98613019a0bd454f85cb093a456a066c0cd27d202a41f3415380ae15ec04ac023042e18143098b6d012a015c0ad8335042e015c011861304a207fc0308da9107e081c93281530c2618149789423071616aa128c2170046184c0ff80611b522c8c0a9421784160256030802300ae019c04a82170c0a184c10185ad2752130c26685250b5619ac06680cb022e0bd48754217812a07fc02b8061107e085c94193a92832160a10bc09503fe015c03080670046065c10b8c351bf60654a0c82f70d0615cc30194df0bae0f8c38a848b1462027492f8275004d085e26a85a91b5220fc03386890d4a081c932924929be13340ca82770cf61aac2398669045e09441c783e5038e409c82885e70a1e0aa413487bf100a12d429b835309d630ec1d78f60812b07fc03080231b52015c41f815b012a184c10188b10b3e4ea405c83e5038e30ec1a9821725a2462a10bc85f2619025602b8061042e4a0c04a81ff107e4b44a4c421783fe01840118057052246cc14691b300da36a441f92c30cf6081c9328217083202e42d38c3b0aee0f9c200429180ae01840118067252a06542928523115a475410b828c84a3508c9784217894e20fc03386ab0d4a112436b8dc527d2032c3358ee7062107fe02b8061004606b4102819d835a))) (q (q (ReplayFast.packedGroup 6 0x1c8c16291ff01ce11a44e783350c66238c090913b1a8e26a4366853108f20b949b88b1e847b079c358809b058a087411e91ff01ce09444b483350c6644ec4d486cd08f20bac5504251a3fe039c23481110d621c8c17a915b22b2053424e8251066a18cc9dc81212276216ca668479101e2dd47a584b284a31c8c0ff899a847b08740f3809b13be47fc39180e7235a18cc92080e113520bac89d847916c508760f38723042f07fc49c41e78132283c04c89d3013602640f38217043a1fa44b6421d8132278a10bc1e70136026410b8a2d058a513442887c10cf61acc08b82f5053208448ad812d058607045214217813229da0f3c6b30e5e026c04c82c512a20b7c0f38b09066a513442d880f233244ec23c8aee83cf1acc39782f5292a513442d880f2332079c19a913b08f227c20f3c93127f2309a082d47f13a9026e04c81e70136041410b872f0e462fea10bc21715be2b6450f843701ce11a455e86b10ce63e64428885b22a2203c21d86f923324d8456a85af15a2506c569421793a627344d986b10ce6085c08684df229210dc07080e708d23e64428885b22a2203c3fc859d0df21b249b0842b00f2291c2d783f1063a0534246849d16da533452983c31225085e7cc885122a2167451b4105938a026e0f3809b020a1c8c10e8217137a47cc8a18863234e1acc6cc8aa6842f08743918217289a21448a887ef1535087639182c5043a26f48a182e910c61dfc8d3914d287e08f48a480e1025e09440ee813e847b0b14391914310c6469c174812f04a2070451e421d858a087421b80e708d20a2410b80e708d2452407084df021a1c8c7cc81ff10b601e4523880f0ff20534246849d096610aca6683f1063a0f0c4dc421d842e1c8c0ff8a34842f1c8c28b4105820a02643978a0e820b02644b68099141e02644e18099020a0c2445188a514a50416359809912ca21443e08bcd1485026e4ae8099182a1d340f389dd13c626d409786b3058a19cc8a182e914b2218c82591a704a2026c23480e71a26085a04dd14d287e15bc29e877f209604141fe89411a260434073915f06ba038404d8315027e10ac3ec870e83cf079c4ad81e7013230d4162821d047a0a444de914310c645344a59133287e0bcc134429188de1acc16282890a2e0d34a26885110b645444078f0523322b0c56285af28362b0211ecac92286218c8a6944d160108765848b05159a1acc2c68a2d05fa11bca26885b10ae203c40b919923ce048411e895283cf026461a82c503ce08745fd8bf7137a299408691af01ce18cc13f82ed16b9087616289d30d620874337846f0b1a50fc428885b22a2203c37c84b30bd2238c0738eb30b6e28da10ecbc91f3221448a8859d16bd079e04c8c3503ce0b144e189bf0cde2d544c541e78d66026461a82c503ce0dac10e8a85166a30cc0868bdd054646bc14880e686d7145c509846f289a215c5d4898683cf1acc16281e7141e08768a18863229a282c9dc894b1d66039a0f3c51703ce46644a8910b13e1079e359880710121f048a8914d228651345e68b7e8133087404c81e7192e09ac1b583bb0cee4b4c475847b17810dae0f3821d0132328464b826b28ea082210ec36b03ce087423d94550cee1ceca2e915504d62f041ddc013002a21321d2c46918050dae4ae81e7043a159408686771a16039c23d947d22be04a4079826b28ba1aa438e8529131e27744438c9505ee276210ec36b13bd079e4a081e7043a0e940f3830915ae229c91543a58e7a0be446a85cd019248ac57f8c82843b0874104438d8e5e0d321c5c41d08e631b21c1c17903823e5a17bc3fd0b7217ea10ec38305be079c10e873d05ee1a0c35286ab04be4c6a10ec3830d060b7c17b81e70e7a1c5435f86bd292a33f42a485530ab2124410e9375071508762a980e725860e34316821d11790e360d8882687070e0c16f8203071a28ac397894a871b079c33b871d29f6079c17c86770e3a4cbc35f86bd0a92154c1c5872f117622a21c5c8b7116a4b221c1c2df070628ac50f820307190e0e16f81e707061954316873d2262039c33b8c3f265e0be410e8a6914be16049948a40843b126c357848b08d20b14367885b101e1fe4259842907e20c74101821d07823d2a1c1c2df03ce4b141c1838b143e28ac1c6ca19144e0b3c50e438b8e7a4cc21c1c73b2531061e34182fb01be061c5e3436d825e1acc1fb436b8d120dac04c89e086d70dac344809912b90dae1b58689013227121b5c689013225041b5810d136a221c44582fb1856037c0a68aa500ce2f1a1b5c2c51d660a2e33886b30e5a11bc07386330fee0a449dc843301c20a8c42d812112ee203c3fc80890d924da43cf417b8ce20a8c0bd828a86d32dcc8be8b6e86bb106c3f1434da89a0ff465342f38c5a18cc179433981c203dc8d680e68387044417b90eb12062a9204cc1e7013225ac450889f0671026604c81c303ce29444b440998386273c0e181e70132282c44d889d12d2513417c88e7021a053442d8b19101e11e48cc89ec866b038407b87f701cd0bf607080f70902039a0e1c1e703860bf4528895a85fb1acc09781c303ce0b1419a8a510e5a25644aa8bcd05ce48f43e0896110a2086c9dc862d05e72b3c07341c383ce070c4ad82f911ce04340a6848d1f720bf444188811366273458c867108f2071634989c68387) (ReplayFast.packedGroup 6 0x8064ce8a1117962742045c09902ee080416784c909c21d147808a6b0116290a270ca6914822a2c39f808a899319bc393893f096b0a5c49c408b859a070402b8023200a022c0e44459859a015a1ebc4b508b226741eb89d0896b273c1eb899a859f05dc100894f25c62532128c4b5142508060bb809904020be48da420184021b0c4a891e1127e24e40ce893c840305dc8ad825d025a1c743a3894d12a224fc128893883670b5c02b4177929605dc0d9872f0e620be432c84c9150d05de0d9893f02ee0be432c894f12720b3c49e4177985605dc08b82f90cb20534a5780bf0b5e24fc4a789390382513410087ab10b9132604c9164896b273c8a189be8937027c2df433f884a18e218dc31b067d0eee45f83ba892302647c3448f813234f2244c0990eb90f5e35a94a882f71ca41eb4109821205ea235c099207d1196272908c88b30264763444b835e40ba21dd19b0f4d10ce33a864288630264491442f8132166a139c09904e509d604c827484e30264138426f813209ba170c09905c10b6e04c82da85bb026416e44298d721802208c0991c31100604c891887ef02647c643f38132170a182c09906090fb60898bc687cb007c3fe43e3a2762b8a1f0c099125d0f3604c8b76867f346c19f43bb9a3631721b5c09918dd068e0d18b86823b010c08e43698e822c8212fc25f1265007600e92d686bb026466f435b85a22a321a6c4a51a3d088e26d8222866711641f043158346157a185c8b3250d0bf639785f485bf0b4454942d997f61c9c5fb41b38366252a14bc12f059a2d12148c2cd13a506ce2e281b284d721b47fb425d8132518a10bc405138d06ce49f821712a1067609782cd1779015e38e80568137129c05687d31b6607249ea80ab07921314007862b066d026600e82d912ba007416c89c5036602648cd809b058a067439b898f038204345a786c3110e50ac21780b9206239742588e5504ba51fc102425d93ae2754208831f175e394c2278333249506ce00e82d9041506764f1898f032327145be8b6513bd026e00e8099021a0b6423d915f18724a04079809b05fe053402f820b0e820f748f5409b821a457c12e847b25020074328867b033a06ca04cc01d05b2250200ec09b003a026450a409b813600744b5409b8322026c00e89d1003a02644ce8e2d003a0b140f7c12f16aa2ef43378bde8137064400e89e104d6043400e809b01320b1417a915b23fe07bc5a7829122b243ac0a6812d093a08ac1348297133a38b44e881c105d62d14728866f13f10b0e17f825a832309ac04d819105bd09ae00e894e84cf0434a3e8c7c84b70434425419da2ae48c4135825d0339007612d801d12b5096e12d8099003a274a12dc2671d66096a133c267003a271407382c5003a0b0c179c7231366273c4c686331f7d0b0e162801d127e043423486b10e460bd48ad89cf029a43ac24e93b9066a214442d812522a2203c226826918024c3c25942678136096c0c8801d1389096e00e893e833b11ec086867b1be648b414d85592871064608687470322542200ec01d05bd032e8388d5d03323dc200ec01d013225b404d819d061e0434184814d032248cc09682031d66039c20d801d0d6602641628a130e5a4ee431980cb10a2216c241880f0ff21b243cf839113f9064626f91490322017c07983dc83231114352826b1a8d007604d820306120074391819d03221f941878955038240443e993d51916434c2b38e8c83230444148819103de380c9ce8db309864f04187821f20223dc40ea8e8c843f0bac4aa41ef82224a140f7812083230444148802b0322148c0f7913b024211e48174157821a08ac92f8120803b1c8c0ce809b058a087c00e830f0442096c316815710a245448a1924f137d096e1108723003a080c1848eb301ce032c05c90d71d1a18cc4fc422185d20bac4c540cba4661274246810d029a3acc065840b04424aa4a1392970c0a506a110c49d091a04340798121045648ba065d233093a1264246810d21d605345a78eb3095e1acc162831701962a7c006930b250a048494b833504ba099c1ad8613130629144868a7b057208f200ec10d22be1d1c26f80f304d65174352866d07ba006c00e805f17c6051c0968220843f06740868b4f1d66039c23487230d66026c16282f522b645643f480df292a0534875812d093a09a40628291052e02e41618b1927f22f1c98d85ad04b6130c26685cb0b560fc448684b305d6202410f8368858721dc1758221247a19bc49242978816172c2d693ed25ee2f82148c295053a09746a342698192032c03381e6833b067404c8950833b067416f423d9cba078c79e419d833a0b14391812f127a2ef449c419d847a067439182c514322d9451442518cde088211ec2f50e4621b4187893905d61ec20cec19d1269087617486730d6a16dc14b41e7a92a2d1c14e409b813602644e8821d03ce285210ec09b1419079e39481ff013626720cec67b022e094204dc269047a08740f3809b033a304c8ff8b6717ce0bac9208c0c84d308f410e81e701360b140ce896705ea525408890eb01be47fc07384690e46273450588990672238c9fc890313d614cc4c0423d9296087604d823d033a24fc04d823d043a067623d809922ae06741358aed06161d32128c2f5029a265c14e825f061e52c211ec09b03ce08f449f81110d62)) (q (ReplayFast.packedGroup 6 0x4ea4607936e825b0054045810d02524464090846708ea03840738af90cca382c21687f30a7a4544404825109660ab49838b6106a604b44d3414382a6022c0318099021a46bc1158b4f041206d40a180ed06ba094a0a1c08b002a018c3a4809906220b94086947f02864fb40a981af00fa46bc0f58079186a00a409982f5028d099e6cf8e7103563a7a0a9c0630e920264011808b002a0c4408691af024204ec07980ed05ca44640a18129089a11240f58b4f02a6099c134c1471a864482133c08b021a0054031874901320c448d781eb2232048401182e5028603b407980e7017e29fc166822282a708243a48c35095e06b40d88153028e123424f8e011cba074c719415394fe0c5c94a84171d3e3a9c0a98e9a83d7057c265815909ba198413841cf838621e203fc4210cea07ac8b340638116452426f8043002a018c1178b43039e1494164805700fe228c394889680ff137c23d810d095e082403e9353061201fa0e7c1cf002a022c8a48063045e024c26f804308f602a40e1825b06121d0c1178b8b05a651ca0e7c561039d08061848056839f022c8a484df0086018c00a810d0152032409680e701de070c0e78147026600a403e8208839f022c00a8063015211ec0e1825b17c64524064812d01ce03bc26f8043045e2d0c086805f095e4d4c17081ce8387228c440933310f904b6234820081931dd450a40a9914a21fc999888280ff044c0e1406381160054031851d09be11ec03f856080c7022c00a8063134226c443d89a310f219cc14b8be280c7022c26f847b002a018c03fcf451992194433a907b0921018e0458015021a46bc07384692292137c02180e108f612bc13480a9170605340a3826705ca12340968499093a04cc03f806310d619b433c80c907d20fbc1f884190b5e175470b84b30dfe15cc19b8809142a274c1e4877f05a24ffa064c08b002a4524070810d235e039c234826917c6137c02184170192055c94b40c988d23d2c25988071012454429e842b13f648fc5008a0f13a60db44fe40a9811600548a480e1021a46bc073846904d251f404c84df008611ec257805f0192545c18c82e500f202a424393530286073e18682f48287229444c887f110617e4480888c8153050c02f8469095e2d4c0148a7f0152027420b81cf07123d2c25988090a7a06d41b54319a8fa137c0d781c284d3056426e88a31102227c24882d10c5a3112064c08b09be017c00a810d235e452469d947d0132010c257818d038601e40a1826905ea13445a980c909510bd60148a7f014e02742ec948902763a9c72e81ed1c9109a6045801528fa137c02f818d061a070a064c4d701921754a0d422393a627340bd89c883d711ec3228675292d073e2579069084252020e1ca5309a2136c26b8877114a226443f822d030f17540e7401581160054632915b093e0bd40868aa524721cfca4a91590fd205347808c9d01ce1c7497b8ae700ce1a0c24e90eb0226061c3bb912d15f2079c26d822301d2070c3d6936b00a214f430788091e961b220f3cb971345061e045801505ea2a945738f01292a1fa40c381af11422274441812105a21acc19a40158116456c08682f5029a4564a4a87e903ce00545278c9d01ce03a4234822f1c5a2be43d687f322a207ac100cfdd25ce274a0f5c20114290056045810d0fd20bd408981e7045e43ac0a69159292a456c18c80151b02096c073844d08ce4c6c0748777051a1274134875907ce0fc42598d2b100e284c505899b1bee273a0f3c08b021a0bd40a681130fd2079c38e825d0d0a17745e182030b59079e045810d05ea43ac0a69159022652543f4915b0a62293c64e80e703ce26c443d89a3135a26bc9fc91ad05a207ac4d380e10a66240c4b841e7a2b6127408682f521d6053412e86090c32080c5b6826903ce172c2d6453185ea52543f48319002a4fe429889b11356268c4d689a7080a1a1c4c44531821a0bd407985308633456c24e810d05ea43ac0a68113292a1fa41348a7f09a20c6426b8877114a22742ea83e707e21a1c44145319a8e04842bd829c8117022c4a042d985b21ca43988bfe8a4b274c39489cc8a4711ac22c452193621c9c4d6451d93561ca44d8451b88ee465a28bc62d223d12d64d189b113561fbc4c44359883a0d6219fcbb51a05022e04584b505f23c0428a833f0a2e29a43968a668a2f12d40458027067e1c7417c92390a2d0cfe49f833f011612d417c85178a2a3c0428b894f129a214c49e433f927e022c25a802724721cfc34181170a2e3c0417c8515067e10744a5894f129a1cac237885b101e12cc8cc83fd12863f6c4a3433f81ce0cfc8a38857127e4b3c4a744b5896a146c38e808b23c2539c29044b5927e14744a689510cde12d228ec51b08e6145c04589512666341449e451b927e146c28e852192a21c9c4a6451d8a36145c07391e1175a0b24097871d01d211a44a8893d0e5247b44a587c50f92451c3c187ad085604fc316831d016252f48e7859f1441146e073893f08d2145c7ee8951129e4ccc49e8bad129a19bc8e987f322a24b9449c4517811624ea28ac73d14f90f4e1698056867f039c1e9833f0ff5121624280e6839f16dc17681cf208d022e045894089e3263c34389e289c30b3450b44c9891a4612167c6b70e6a4a44376916d0d4905de16b82cd17d5022e0bb82030115) (q (ReplayFast.packedGroup 6 0x3c040318051172e0b2403cc2e100ad018e045810d003a0be40a68063172e239c2468b951e0201fc03c82c110a6039c44f8c9c80f3022c086801d05f205340318b9711ce12345ca8f011422226c03c407f8116043400e82f9029a018c5cb88e7091a2e54780801510fa01fc4e08c9d08de3f74073407f8116043400e82f9029a239c2468b951e0200545ef890f00f31acc64e848480c7022c00e82f9013204348d780e7172a3c04188873f002a239c098813300c611a4045809904124fb400e82f9059a01e417381c104d501e6045810d003a0be40a688e702623c044cc8269071a2672031c10d235e07ac031887f0242123c4818045025901461178522803b007403c8051139e1c9c4e94051803a01e4028808b01ca005403f8521021a2d3c0e0820323162bec0b18f2b053e0a944df407f8132015c14882cd0e4e273a03cc01d0e3a014400a808b08f6137c2a086f300fe189c0548b3d040602dc03c80bf1366268c4e9823912e902fe1668200816f137c8a48043021a48cc089814d093e040c54f834d081a498478640a98e3a189c26f847b0a821bcc8f180a9016e080c41587eb13a61c8c4e840b793821c8c4e140a993621c8c4d7407f81324b8c02b81b3059a274200ec01d00fe014400a80b70e8a02a44d989a3139e274c4c682a105da0b4ca2d90668153014405b874501160054101801d017e02a403f810d169e03649cd891901924c1c0a1846b01960a9423a8f3f01cd036602880b70e8a022c00a8203003a02fc03f810d0252048423a94050126039c5448125031a050c184854f08d5032606c899a816f022c00a80510406007405f80a9039e01fc08680c9023e0b8407384752502054c12d8919061a47d200ec07f011601440868b4f0406005404c801d0e8a0c4403c80b71366273c4ba817905463fd47d3906703a6063c7ae40b781160264028801d0e8a0c4403c842f021a01fc5a78203002a02dc9cd93c101b24c1c0a18297130d050e16691f481b3260c1c189be816f0b34011401d811604348d780e700fe01441018015003a038405b89b313a2273c4e989750ce618cc15191be803b46bc090808f0032123c9e084c7045a007205bc0b7133a0ce44cd407f811601440868b4f0406005423d84df0e8e03644218541045601fc0e780a9017e189c06591f5019210a48fc825280ff022c26f9149008601443a388430d12080c00a810d095e02648d7947d25c601fc18880e7045a1244172846906d618b43f991470f82454442b8143043626cc94689d282870f5c50a412d829a29fc54f411f8192047c4e882f313a5047e092811f02f626c44d69241135d049611082ad02f6270a08fc9c1137e49044e140b7859a018c09780b7067207bc50a40b7977a284a031c9bf06722702028c0150116043403180b7051a34740e7820928fe02a40288079023e050c03e808302ae04940708093025a039c077802902664af40a385d9043a0c240da8b58825b11a4096415788ce11d407380e90259050e00a808b021a04a4090846708ea0384073812d825a101410b817b136d04b62598d2b0286201a08fc9b1134626b44d384050d0d01460458015016e018c14680a90412073c086811321d6014412d811f120502a6054887a80a3022c104810d21d6005409680b700c60a340ab814d18f2044c1129233093a1234a3f8d1d02520484226846708ea03840738103149a0034028804f030e09440ce81bd0386073427d932083870ab41118988833b0a3494a819507ce130c26783f10cce12cc0e6880722a212d20c3c30f08d6090431686e30f5a50cc29e8f4b248905ee1608e64817f25c44ba89732666261a05bc063051a00540ce808b021a0824a3f8063051a02645a780b705ca01e4186822313a60a4493e40b7811604340a68209016e0264045810d169e06d400a8113091e08ac12881af27da46bc07380bf02f6070c134815f09a613640c3887c844707fc4e789c7042e2122047c12508f2023c0088045091d02de04c80b70046088c16689cc8447018c045810d22320824a078099016e008c148831100f2048407680f302521134224828d025a12bc2db81c31706051c111848d093e0a3c0368e0102763a9a10ec5b70b72228c53f8a00816f018c1468015016e06764e6819d141d02de04c812d01160c349198121016e09b48fd858702b204340a6911900c6070c4f88b5b1425070e05f808b021a46bc07380ed01e600540bd8269038621fc10e8882816f022c09080f3021a0c340a692a9169e018c1468099002a094405b89cd033b26f40ce899884a3270c4cf89d305220b9c04840b781160434104830d029a02fc8d780e7024203b4079817b04d209440de9113016d0946045810d061a0534090911900c614a49d093a304a109a6045810d10ea21dc53f8994816f005403380b703850946045810d01da03cc53f8063051a46bc07381c305ee2802111c10d04d1070e04580f301da018c146810d235e039c05f8a7f03fe088a0a1d15104a104b6096808b002a018c61a814301921d24086827f01260824a3f82e120ce41040dd81b5035e292c4d089ab135a269c2978fcc81970c24065825b03860ab213fc0c9024a11d40738af90cca3c8407489af134226c44d189ad05d209fa096c063186a050c3a4812c819303244d782d11345032616a80c8855b2cb44d84153895e) (ReplayFast.packedGroup 6 0x2c4b5411f88d2002c084cfdd12ad03ce07780c50212039c005894d01e603d48d98a1b05822872084c73d01ce002c07980f52a0204241648a1a8213002c2dd8a1a81eb002c51540f388d2002c7ee8a1a81df038c04580ef0132031400580f3059a46cc4ac89690e721adc01190670546254c0449065216e4bb49f140f3811603bc04c80e708d2106c005896912d60ce431982d10512086c4b0885110b60aa440787f906f612cc8cc879f07e20ff44af831d12c611e4950833b07ce0f8c30f8dde81df0314072c08b192e18b446e8ca1139630e439e8099025e002c439886f12d6256496482d105ca008c83392b31b0e2b8206fc0990ca20b3a062c0c501be038e005896681bf1ca406cc00b12d9031606280a88197002c4b440c5801625b40058967001607fc4aa40bf8f760a9a054c00b12b5023e0058a268117002c49a406386b20d0c8f4401d87fe4132005c015138a005400582db08b1002e00a888701b2018c005808f002a222c4d2801d01e626d200ec015095e022c06c801d00c61a24005808f0152275c445841d08f2043491480bf13c20caca3785c713b20fd427840bf802a023c4d2800b083a018c237801d011646e442d880f25ee4a9c4bb89d924060cec42289e2815311e41dd840f09460c9c8b9831b07860cb47d0408f8016007404580f708f2037a005c015110e018c00a800b023e002c03180d9002a023c054946f025e039c4d289e313ae106c16480e923a61e1435a8d2b0fe60e4c24140a9824a02fa047c063003a036400a840f01ce023ca37859f083604bc4d289e30592474c3c286b50fe602c42e98482811f039c23789e11fba2692005c0c5011e018c00e80d9025e005404580e70196275c0318015136a026400e80d901160434a3f897700161cdc4c78179059a30b2005c9b5054619c420d8885111211bc09789e301521ad4174886310ca1f8c9a186990a7a205c3da837f07020e44296852b240a0424215862f01c6002a065c41b136a222c04c846f08f2043420784a70b3e504c4f180a90d6a218c43287e30a7a205c1bd947f078e2d444bb831d06524814215862d01c247ec3788123028e2cfc6ba40c5811e018c045801d01b204bc00a946f013211bc23c80e713c6106c35a866f131e13c497288630a7a1f8c89d80e10f5a10ac316831d072234c44eb408f80c6022c00e8479002a039c4f091ad01c244ec062408581ee0fda031c0d9002a022c08684af110e277c03180e7010a26d4077808f2856195c07b89e304e6032610887a4810b022c00e902b0109018e00a89df00c611a4443888b003a036404580cb134a03247ee8a4913c1032e443888b08f2023c161406388d2036400e8557011611e400a810d0cf64a4c354945113c618b44f082d1195a311200ec015110e039400e806301b2005444589a5136a032c079d33310a6278c4f082db1ae5039604580e508ea107408680f305f60f5446340f3802a263c03189a505920074344819113c5039600e806301b20054065c46f025e26944ea80e705921e149458fdd01d202c44eb89e11a56129c2cf94270195007603180d9002a022c08684af01ca0074077c9a513be26d4164933313c6515439d8d010cee263c1c5897705ba483200ec4af0116005409680e501b2277c8c8867b08ea107408684af22ae48c412d80ef01ea007417d8c951bae3422072c06301b2005407280c9074a26944ef89d501ce3f7407489e1248e30a44eb40e5802a0e9403180d9011604344d289df01ce3f7433d89e10e82455c918929b0039018e00a888701163acc03140dfa282022a031c0d9002a018c06f80e50132275407389d701e60c7c39b937f059a429a079c9d501ce275c1fc89e081cb005406f806313aa275c1ff84f081bf018c00a808b021a277c4ea80e713ae326c8af408f911621344ef40638132036403180df011e504c062c01501ca022a047c0df002a022c086888b02620bfc0a68113018a29fc1f680f3011e0482098c01501be0e9406584b3100e454405440df81b2022c5e2808b01be018c00a80d9021a222c0a980f302860e1495e840b0261054e00a80d900c6222c04580df0d12043489d8121089a050c1c2840b07d229fc022804724c64bcc1ae4143802a032c00a84f0819750bc4ea406381b2022c0868063019633744264063802a018c4ef888b011611ec00a82c280c70054031808a826300a453f9350825b235c48f4063821a277c8af92310cf6018c00e8265035e0a6a092c027118102fe16e80bf0d122e7c332874b2185047e07389a5058226d208ec2dd0ea20182072c9e1136a0b4414540d9802a082a065c01513bd021633d84af08f60434094915725ee021408e8b4306be47c464c40c9934a3f844f140bf85922e3a05bc15f02b209c2054c9e3228626d2031c47b021a04a48af867b1be606ec00ec043095e34ec8b3805f181d005600e801514a2022a00ac063011600745ca8f01002a01fe03f872d0e622fe203fcba717f90056031801d002a022c03f80a9016e039c440810d11ce12345ca8f0105f232740a640b7858226ca054c063011600745ca8f01021a02a448291af03d502a6045810d003a0be40a681e700fe018c045801d05f2239c2468f010152220c12d847913a219c47dc81c5139902a60318015136501fe031808b003a2e544e740638116043400e82f9029a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6062800b23fe24d2047c051018a002c03c94a7004e1cf491c808f15e6237c4708acb15ba2aac07a81731606100c1cf408f818a01e439e94a714fa02c4168805104020314a5380270e7a4a3c2d78a7d2472023c64b8ca10c5a14a4303821b10b220dc172835b00162b1c17e8960811f1acc06294a7004e1cf453e82e52472002c1e7808f143a229c50d919d11b61f24407811a81e7002c512408f8d66002c0478a1b143a28948ce92b10cc502c6062807908e6002c05888cd119e03cc32992c4816301e439e80c5294e009c91c867714fa11cc028841d00162b4c46688cf157a055c650862702e644fc2d18ad90c7e162c844905504f63f4203cc0a900f202c438e80c501ea344c084412588820aa203cc0b105a201e2058c0b1024503be50d8a1d266628b2058c00b12da002c02880b101de04944ab829312b104963a380c508e6002c42f91930c5a086c42d880f105a046e512801d144503be3a380c51a26022a058c11b0162002c0a180ef137a4ccc58240ef801603bc57a8acd155a198c10993151a1d03be005829301de224c56140b18cf60314239800b0162259c168800b024a11b48cc8289100e2bd46fb8aa2824b002c4b68111018a10740058125242e25841be8962824b2bac55087a10cc5046e062811b001610dc5168a1d144a1c84513411b818a40ac058c00b144e2894331885122a204b2028c00b12d604c4028811b01620314251800b0e5a0494256802725b2054c4b481738ca6325a0a9c00b10dd049609280b0826302c4005896b00161cbc4b34051818a046c058809922ee015c098805113a104c639682d1139d042617083d30211046e07a80b1018a128c00587230e5a1cbc4b4896710de21cc4b68861294e05ca058c0a9001625ac062808b08ea046c251800b026202c44ac885312ae02648e080f713b60f8a058c131018a022c08d846f0946002c8ff91b101c221bc31a821b05be216c42b80b1101e205c25983f102a6257c18d93f282a7255c21f820312a504c6045811b018a128c005813112ce18d44ac88530ce2255c34980f721be257a098c0c5011611d408d84a3001647fc95189670c6a255c395885b10ae203c40b91991f46257c0448952823f1cfc5f6411b818a054c098800b12d21cfc33b94a715ae009c47c927b2472047c47c85c90cee218425684a302e6006c01284710236437c1a2833082e723e4239865326ae45e20a9c1310196002c4ad80c5083a529c28a873d004e48e433b847302a6328489f863f192e18b40628d1b10c2002c4b5812f05ca002c16892b304362b1c42d880f233205e4140895302e61c2a0bccab127562b020a9c00b02a6287a0abc00b143d054e07a812f018a529c28a82e50e7a009c91c86770016286c50e8517275504c609880cb001625b4005808b12b6031425194a30016255c999882d12b104c6065800b12da002c4ad800b011625ac062800b026245cc316821b10a245444b387ef12a904c6005896705a2031425194a3025e11cc00581312666257c4ac846d233210148d8880910160b2c070877f229a1f842c3813f236e02c43169433063a19ec1ab92a282632ac48cc880722a204c455740df81be4bf4584414780322c3a098ca990fde2aea096ca1f143228b43f78a2681df1ac43f280ee82130b840d98523173903be37e928d0b6e2a6a06fc7270e522c02022c045008609d2062c0a901de037c073800b018a255c4b4825912b246cc096896c818b03bc06f80c501ce002c55981470e7e009c91c810902621cb455c8259159504c60058ab715922c1c554891101d20b9c15f87cb0f590426234800b0262042455c82c11595051e005814717561cb48a2414788d2002c098800b08d2051c55c8b0b0fea2aaa0a3cfdd15762a5c54c4131956e3f7458340ef8132037c062800b01de25a4098896d282601443a2809910722582098c00b025b25543378727052d03be04c80df018a039c00580ef0e7e022c4b4896b0c661cb416890c3067246b44ed89f5026e123c5888e7e81df037c073800b12da25a44b5821f2481037e06280e701be022c077811f11f103be005808b105a1d1c09780ef028625b4439886f12b203a4164836923da1aec3e287c9228e1e0c3d693670c5a473c4b040ef81de002c4b5812580161c8c4b640ef81de23e4045811f8c0e3282077c00b011620b44ab896d01cb4ccc4ac40df845e148c06280e501321d1c0059399105a022a062c0a901de1c7406280df004e48e4073800b023e26f40968ab504b22c0208fc0ef018a037c09687310e5e002c55b8125023d04b609680c5192e18b406f851505ca039c234800b0262050c07482c9042610b44aa8ba30fe5050e00589568263031406f802701de1c7491c800b12b104b606f80ef018a002c513872f129e002c50d81258592540402b40df81de031400580df024a2b64096800b0e622b6a096c00b187203ca092c0df127d03ce56c872f15b9037e077809900ae031400582d101be03cc4b4873112cd03ce0058c3912d5037e077800b01be03ca08fcba5160d03ce2cb8a2681bf03bc04c805705a2031400580df145503be054800b12ce03bc06280e7001603cc08f91b312d2255c1608958823f039c005811f12d503ce07980c501de009c073800b0e7a325c4e58ca10a2a4a3c294811f02461904439886f0302173c17b89628247) (ReplayFast.packedGroup 6 0x93c11a905283ab11ac0a98021061e42240ea90ed19f215a478f823520a9075612782371e3e2cc482a418b9e3a3bf411b8f0682a7009423540df937a163c2c68bd8804b02e40128099246a0094010818b02a60084187943106120264058822526b2044c06f4153829e0c241878099049a092c0ea81b300260994049877b02a6131c2678629258230d406f91590dd1062e010814f06120c3c01280990316093412581ef04ca07aa0f7c09903ab0754058862483ab3bcc0ea8e1c83170c3c184809903de062c17080e1230e03a407341ef829e18b412781eb039f073c76c41eb8d4a024c3bd88272326131c28d418b8316073c13281ea839f3b8c0ee8e1483173b641328f3a804b008401280b9122e053c1198235046e062c1708021029e0c2448682790132073c062864f03d73e040ee8e30839f06cc0098f371c3e3b6479d86ad0c9e3cc407f839d179e294c561418b8042009405c8917029e08cc1708021061e50c40afc3090cb20a32097c12f047e092c7a481d71fa904be58b81d71dda08cc7754025804a04bc36c82e0825f02b4184812f27aa057c0128099039221b405582e10dca18ac2508a5b1a9a24d20afc45d08b60a640108d5118f504be0568021061e31e447b93d5025d056e5a18ccf196208d4665412f9fbe302400d8f771c523dcc7ba85e3298103be6688ccd046a32ca012c02105c20c3c01284a50b021ba2012c2f10132296c0e44021816200942d481fd0dc61b9c2c380b3018a002c01089bd08062af40978a1d086a5344070831d07425052010c5a90dc602c406283090cb207f401080e1086a461c15580ee804316a4371802501324cac05882270dce03140af815b06121964201800b016607f42c3818b025e0084a0a8a2d0f0253443f393e0831716a4371802501324cac05882270dce03140af815b0612196400581fd061e2b7c394824082b7002c0fe82c502b60b9417880e115b2002c0978213282a1df43e082bb03822a9a0adc00b018a19644e6815b01c210d4513415b801604bca0a877d1a2e2c12012c5a9265602640ad8277044e0094a8081fd0dc61b9c18780c502be090439489fc82bf2e6c1a7415b8162002c561402580162bc2010c7292665006e48383fd080627ca009c00b11a2062c187818b039e07f40ae815902be02c400982410dc60c242a7801b1e9e3f8c0eb9054803705740ac815b109e3d1c48440138162004c00588c88027062c0e781fd2a020c240f5801311ca246c10187291229004e0fe83092a02057401280130042057c00d8213264607bc1748cc683df0c240ae815902be3d0c7ec84b103ae0754821950f041a39820f5c15902b6057c0b1829f1ea624a479241cf85c2062e43c81ff02ba057c0e782d309b205642658057031607ac0f7870d1e82075c1bc82b2831706cc0af84dd09b2056401280130042056c2658201152a062c4848279050507fe0ff81cf90f205740ac815f061a08441e981cf048a08c47a7421182b2057c02b8f6d208208cc7f941ff90f207fc3a2815d02be220416380570e1907fe43c81ff05a6057448a86591236136426985d511da08442db90008423245448d84d902b6134c2ea88ed0b6e425c0f48fb2840305740af815b206a3f5c7cd81e911d907fe43c815d02b2057c16381eb03de3d040eb82b300ae1c3436e81cc83df07ac43c82c702b20ae454a41eb90f20b1c0ae815902be3f5c79682331fc9079e0d9815d25dd078e0ef8f34839f3d747f981d31fe9071604c80b10ca21d0c4a48cc90a3213e424881b70387124424490ef02e106ce0058872833b0444573888f053906463a0859f195d031e0d0920a814b4ab40528f8303b63cf2052c1d303c2408a034c333014a01a4063418d856e2fba0c0d3d1279d02c6058801d236606040c68bcf0519063e0c78e0d03ca3aba0c7c1e103be384a0c6c01d0302293c8d980b1179e061e4b4872712d9060600a89348163005449a801d002a03140c0944701620b144aa896916ca256a058c0c508ea007400a9447236602c489d4131835e04c2058c0b1018a10ec8cd86470ef6255c1699470830300748d9801512d902c63a280b112d905ee4a98ebd12d105e67a58c3a82e7128c9fe41578d1e27e20a9cf8521da078c754413f90c233ea098c11106ce0a52077c00b045e03bc0ab412d89465342092c6bd0c95047e3129195044d046e3f2896c821f465424840b192d2259c4aa895b0cde031417586b50d0e412c49a83f107fa100c4af896312c202c49104109a89e378460b40f5839a024c14340f39b0a358c2138cc480fb01f408740cb84ea035c13840c98cf211dca2040b1a6164ddc888408f889a4faa038cf011269014611481cc803b048c028800b015202c404780c901e6032c00e895710a6256200ec72d08de002c08f801d12ae25b44af92031e35007635982d1003a201c404880b0efe45343f080710da103ce23782d1001603d2065c00b12c10326396846f05a2002c0798a1b051246e44298a2710a228748a8811f145a19bc9728a18811f023c065407187fe11b4062847505a204bc95191b100e2038409f839d072a04941aa40b181520b440478051018a002c04c8057019602c404580f7021225844ac80c90546254c950917d12bd032633882d10132015c359800b2402419c316873f04e603244b6410988de03d64b0828912cd)) (q (ReplayFast.packedGroup 6 0x3dca155c2d712d50aa66d781db1b690a9605c80b5077e027c87a86d519c90a5e2828724843b087472b81e5203108760ed81d91d39078e10e904e838f071c0f181d9052d0a8e7958e4d03be3f92150d01f2172074c7bf429f9d4242e40ef8f7e8533352464481df19b50a5e0e98e2a852730440ed81e11e7508861108c9e85230a4c1484295817252f463b429382be2e84348821d843a39b40ef8f568523057c5d08bdb0d224122147ce4d03a6388a145c0ad0b0236ec0e442899bf64f5a0f1c1e31cad0a1614281db03a63dba142cf2f03c24032134c0410092048212fd2151232280c0d6857e848b1a3c84941859eb6061209ac4c502690906117828481d300cc0744233834241e2113c00b12a9089602583fa810b021400940b7816e004a10fc3f7002502563028094824b04942a1421188460f920fec09907c507ae05b83e0809b0f0402680b483af1844129419f9b46076c6d0406f80de00a20c9cddd03b636fa0c5cec1000a35240eb8cd282f7125c24a817b09ea35120a3d10f028e33da085c033021506066938235198105ee6b78d6d094104c69d8895c825f19ec10b412b8c521b0201cc34b007213a41cc8406822f0d441a58dda81df019c9a940db876644e2032c0db00ca06d40ad406581de080c010817b01b60c2418784310132004c1709501162200ac49a8269276e04846a68d47001e43d409880650db2089409540ef92ba036e06d820305b5036e588817b0132004c0b782db05c20c24187950101c6036c21e814d022a0894228846300961ecc355828c81b74f5416d830f061202e421882e1095e05bc2c392a9062e0134025838507820f7c06d8149093e1ba412f812f0f6617b42f18f7a81b705bc04c8457022e036c0a0812f01dd05ee0bd892116220b840dd81211282080c1878309036202640b795010bba08943d9828d29ce03120bdc1bb02b505be005809912ad05b628285a482c73234030414f8a0a1d7a09ac4cd070e0912088c0571aa5042e274834b0a1e507a074c4e906a2068a066c4990926127c04f8e0123ae0482064cdf11ba207646cf40a3844e008a049d0610d1e42c203dc00b0126006405193c10a1201ea051c0930032056c67c807b80f61baa049c50502e24f040278121011501ee3a28208804b0a541e582612275007e867900b03b6424a00cc00b061e07f418480e90126006414a931b12a624d40b181110f8e4a8c14c896902f64e1c1528f5900f63d4a00cc00b126a03a4a80800b061e07f400c818702f5006600c86e50dc6002c07480a32a020c2404c8013061e11ec012801f0846042c8af812901aa051c0648233039207ac4868181223a25b437b80cc804b11ec00c86e50db21b8c0fe800b12a6058c04980e901460c241878025001a003c09a816d00864a1410a8129088a11740c984a1015a24340a78917033e0a7c15c8abc82db07f40c58d4d015a03ba012c47b0c9e1b94371809301d2028c18781fd0132040c0c58d4702422f04056844522ba4b4c1e480208033024c074950100160264009830f03fa0bc409584290d4a084433c92850032010c081825b0049006604c8013061e00640088d3b07ba1544132802082570c3c0fe81870481024e00580990162036c112809300320044095893481d3028c04c816f02da503407440a38016028c0e7c0490082056e0908934814708240158b1101320c2400580a3126a044481040a38132004c588802b0052028c005849b017210c42e19501061e07f41128953126a058c0ad80ef26d611d412d926102f6087c69d812881df0bc407786d90941062e17886e3122e053c0978235039d03a60fe80990f165414597936d280a2ce459b818b01ce077407488fe850707f437541b380ae42f2031c1b300c509fe0d9935e84d706cc22342698366240a132c1b308fd096e0d9919084b306cc921425183664722126c1b3079909160d991a2822b06cc08a423f8366152a11ec1b323f908e60d98846846706cc89b40f1836603c2014c1b3005107ae18787012862075c11e413f83d6401472e81df1e7903d6022907b123a0d72012d19b08761d0c327911f01ea1a940128679027d08c626593f6833f36bc791819f1e5508a65dd872480ff1c7403f8060844f0b3416c42238a460b62110c2211ef2074c80c422183c2076c79a415382a6486a03fc2cd00fd054e0a981e103ca38a210fc10d030d08760f081e51c45086e11780f4842f11ec354421388aa116c3f64211a23e517407f4201835a4efa0ffc30d0612015c0af81eb0fa6527a0eac30d061207520f7cf3903be396a0eac1d503d707ac0e9905683d73db40ec8e3282bf057c7b68e3303ca3e0a0afd0e303c2057a0eac30d0612397479e81df293d057e0ef8ea482a73dcc0ef8e98804306cc0ea830f0132054c50186a508020c24235921500260b84a8080210876048463a8a5b1512039c027841900523d2c08989690c6e374a010c02108d60aac058815e83ab06cc0a980990026541467c94b7001e0044481808a82bf22442c78015144d00860d98153004233e4a5b800f2a0a02640098011120611ac2b48309035a0a545978939127a4c9c49f402183aa11ac0a9802102be1c7404c818b0802280c25f81210d4a2fb4155415f8366054c0ea82e110ce0ee4263871d0132004c87988d302bd062e0c581eb205a090c84341eb8316) (ReplayFast.packedGroup 6 0x6dc0cb830d061e02f49bc93491c3639ac73c8e85048e045e0f48068817b001c2828209036e0c341828167017a3a146ab82a4817b08240b38305045e00240038505036e065c0f480691cd634cc152406980b609f415384c102f900260038505041206b40db80bb061e3ebc7c98cf119e607640aa8e40800f141410481ad036a02ec1878007001231046dc8db7188607640aa8d8c8013001c2828209036a02ec1878009000a311c03481551b1d01a609d8dc0801314440348007041206d40cb830d061e00240ec8de304fa07a40bf87970f760a9c1179379026e36aa004c069000e14140128209036a065c186830f017a00246278c5102aa364a05ec511242a0ef41178d9504fa07a401ec0bd02fd002603480070a0a009410481b5032e0584186803d022e00241a58c591b2e315c0aa41178a220edc6ca80bf84fa0ad40f4817f0f2e1f3c177403d8a2201a40038025071e08240da8197061a02fc1db8d9504fa07a40bf87950f361f5c4028d9709d20c8429d803d0d1e362467c8d9c817f001c2828209036a06dc1868373017e36546298c5502a902fe15a81e916ad01a60038505041206d405d830f189a37646df8c4b03b205546c84007804a02ec186830f000e01a405f811702763f9208bc38f03b241640f480af062a416c1a983af20b902fe0348007004a08240da81b7061a0c3c0b680bf022e399a0b6c0070a0a02ec0028cff1c9a055602582a4822f02fc734810b856a07a44c640bf876e0ef49a48373060a02fc1a9811720e502fe0258505132207a469682a480d3001c2828209035a02ec18788411f3e3e246758ce902ce07641528e36800f00941c78209035a065c1878069000e2e6405f813b1f560ebc90a8fad045e00043b587bb056204dc3478ee919f23ed205fc025071e08240cb8069000e2e6401681b701760c34187851100b601cc3b3876b097a1eec1198183039609ec05f921506461a24347810b03b207b4113841f212d042e8078fd90dba3c5a05fd08f03b2401a034c025071e08240cb830d076e0ef49a4822f017e016c067810b05621a24347806882171ee43de87d70eda3c2400090c4819f09f405e823280d300941de838f0412065c1868069083e2e648644069804a0ef41db838f0412065c18680cf2192433403490d4819f4d24182804b0a0a055205fd349060a08bc01283bd00960edc282838f041206b40cb80bf02160ac4344868f019e05562da82a482171ee43de87d70eda3c240008fc0819f3f4c7e280691f9102fe01283b70756012c2b9814f0e7217642ea834125520fa2003c025071e08240d6819701760c3418780070ae6053c20f87390baa143405f8e391c8e092434782b10f721ef43eb876d1e12000471e83af1c7d02fe05f8e731d163944124868f05621edc3de84bd0eda033c0008e1129363a0a05fc05b04fa08cc3ca87970fae1eec78482a7055e08bc34792151d29001e012838f041206b40cb80bb061a001c7288e5b1c6a07dc0e580af0f2e1e6472987bb0eda0ebc000810a800f00941c78209035a065c186830f02aa001c71c8e7300b607b4119827d04be1e5c11780be800f009410481ad032e0c3400387430dba05b471d8e47056a07c43478b5e82db0e3c0f681cb015e1e5c3cc87bb0eda000408583af1d023a5413e8249054d05567228e8900b608cc13e81e90f2e02bc3dd8e93054e08bc90a400782da15ac26a838f048a38ec15a81f1000e38f41d78e3f0bd22662003c3511e1200cc3ea87df0f3a1dbc0aa800700ed09161c781ed039602bc3cb87990f761db4000810b075e3a0413e82a7055e08bc12382490d124de49ad8e1c82173a3c741921504fa08bc15340698bd2042a031c06300d1055e19b880d01f9009616185a9265608240d681b5036e02ec186830f02ae022c090843b009e4de41638709004a31d47558f4b1f5a40dc8488b4d1ff5089e84c824520b1055e16185050b521d0c93f86dd041206b40db80bb061a0b2c05c815703b23a2471d81ed044d055e05c8e51201e402c0ab8fe685970b0c2d487390593002c162c0b102350b0e05d830d061e0b0c39c82c4858f09843bd42c5817202c4731800b02350b0e10481ad061a0c3c05c80b101c6002c4b5858d05ae0b1a09ac07b003902ee18680bb10da13b41e58209036a4a8c49a40bb826a02ec68c84ed061a0c3c43682c5058e0b247338e391ce6038c13e858f0586295a164c2c929810b1e73d8fb1212a418413e8a3e858b0b149b2830d10da04d405d8d1909da0b1c07182c98b1e2582163c2c7059204ec73642c982763a1c709827d03ea262a163c13b1c850b16186820910da06d40db81350176346427680e3058a24d4090928519f2085c4b482c702763a743478ea2858f41f46ee8e6d1f4a41ac842852f03ee0c52162c30d09da04d405d8209036e038c43681b503ca0b14163893503ca04849428cf9042e0b0c13d827d1cc23a2c7428e8904c2092438242c79cd6178473742c59c82178472242c381be10ec062413591ee0c3410481b5036e05646d9858103922cbc43680ab060a24d40908215250a33e409a871b042e1d22160c3f10036443c7a541fd87fa258a07bc0f703f90afe6948edd1a9d0aee16b89ee852f41ec14b8120856734dc0d08cf480df115c229842300dd0a1614292cc855b4b5415681db03c23cca156d01703a6))) (q (q (ReplayFast.packedGroup 6 0x1cf449a806d249230c498c847501ed01b6a6880c4808b0024003803d1bf61354118830f000200940168c3b082e082418681130186018c00680450e7a0a2402a824100da12440ca893b010606f2036c43d25d252ba02ac231083e49246189319295e03c42474045800e00f403c8748807b001c1878001004a00b461d84170012006c1d783b3061a1b7405b8045007a04b421c806301f224ec058821a808b0c3c1868001000e006c012802d001230ec1d183b3075e1d0c39c86d50dba168402280b7082e0154031803c80ab1ce4003830f000200940168c3b082e006c00482090106023c0058d79251217fc03681bc808b02dc61d84170956082423e8935124e018c022805501fe026c0a6843d08c212443ac92888137126405b8141273e06f4077818904990116006804524a608ea031c11304fe0452016c025005a002c01ec73900020c3c18682c501220b34054402d8012001c11883f100020c3c012801b01c600b406284a3007a409c2f481c705121a848b8869d22de15d41fe832f00c610144f34063894650a4031866a807b37ec2b980d3070a28c2016c405057500963e98008803700240038001061e006c3e9802c8037001c00485a90e7201cc36e86d50dbe4cac1048001061a0c3c012801b082a00f4120809b1fbe249c0a0947f127602c4248409b893a0f6c0a54069851e399a01ec30f061a000400380090b521b7c39c8073004a006c1f886dd00d1006e01e801b187500964368024807b22b410484ab06764a9424e85770b4e4f7c97c803c80e7385c93f40698fa64cac45685a9041230ec20a84ab007a24d4985808908f24bdc0908195092206f412a8361105d00f649a930b01124bdc10a8195069237e40de402d9d5605e2012c8ad041202b42bc8da920fe41d46fc850318120dcc044893480130c3c0008253061a21b4004401f83ee01a2004c01f00120c3c0008253015a31a40038209126a009401684a7007a105c0448215051500f62c08409013500b6003830f0002094c0568009003e24d401280e304120c344b5858d053200b420b803d00e60b142c0871a80e7113c22f807d104a0fba01ecf6f1d0e077c84a402d861e00041298c69061a0224942828b09160eb438d8c750aba1d22012c41918124c2c412401f80020c3c47b825280130c3c000825311ee0c3c0008253015a31e4003815305820f1c25180c4800f0004186830f0406184430486150c32075c003886d12a5001e5d081e302a6069c00383eb153e00240c7801f1ede0a7c0fd886d12a900267b48ead00123d7a00fc18f03ca38bc713800987a20462003c1e31742069c0d58d8b25a207946da40018002080c09a4001861e02ec10481b5000e000400481931bb10026187830d01760824012838f000e00240da81ad0002007c2888197005a37046e58dc303ca09f46c78073007a0c3c05d8209036a0c340128007000206b400f802d1b96370c6e081e51b1e012c0fa92a9033d01ce117824915fa373a016c38f001206d40d6801f0a22065c0168deb1bc6077413e81e91b2605fc3cb87bb054e08bc2aa8afd098e37bc12782371b561dec6ea402d803e14440ed80bf1be9007e6de8db903b636da000c30f061a02ec1048025071e001c00481ad032e007c01681db03b201cc0578fbb1c8600045cc8fc2800348541d8822f1f8e00043b587bb05620a9c34782791f9e098c7ce40af83b2076c1c7805b019e042c0f48117015e08bc1248e9115fa436a085c155218d033e02d9215045e045c06780011cc60ec486540cf8a221d9c3b584bd0f76060c158827704f61a3c822821921a101ce0ed8fa5021641aa016c01f061e0c3405d8209004a0e3c0038009035a00b483090591f3e07740f48e67267a072c82d879b07622014465905c805b001c18780bb003e0c341048025071e00240d681b5036e065c0398fb103ba38e40168b991f5500b61878209035a001c7d880bb061a00941c78009076200b47d64073871e016c0aa8073242a08bc0678e63212a0ec409d909080e7428484781dd04fa07a406782330afe08bc3cb8afd0f76429434782ae803f0c3c18680bb041200941c78007001206b40cb801f1fca3e2c7fb805b019e08cc1178795242a1f5c7848ff8803f001c05d830f061a0824012838f001206b400f8fef1f1207947268073005a3faa039cfe707623fa499e892d03ea3fc45b48eb4803f001c05d830f061a0824012838f0012065c039805b003e398c806813b20120ec4803815586a2445209dc8cb017b4cd40004073800e02ec187830d041200941c78009035a065c7ca81e51c6a2e647c783b11f2200b62f780e2803f144402d827d270a033c3ca822f048e09243eb92151e123bc467c9012801306b40da81b7032e007c004802d1ffa3e4c7f6821d009601cc03481f525523ae2039c22f04922bf480d402d805a42c482f8faf03ba09f402d81e91cf205f4034804b0f2a1e5c11787d70f7648540ba8afd055e427c27190b5006618dc192402d83b6087483e8fcb03d201a4117824915fa439a004ce071bd2076c6e44007841206d40db80bb061e141400380091bd237246308c5f03b205546cd40098012001c10481b7032e02ec186830f00b602f4016813b03b2417c849827d03d24d04039413b82763ff205ec0070a0a08240db80bb017a001472b8d1102a902f600480070412) (ReplayFast.packedGroup 6 0x103c1054061812235240ee8c76802b018c90a8099002a1b0c20e850b0842114c22a8449061632340db80010406049c61f806100fe198401a86cb1afd00d664781e51af5005600a8099006900560458453089200541bb80630a16323200ac015083a018c285842108aa115c2248363012a19a4330826d0d56369c0434095883a018c9438363075e125c22b91c5006a09b488d80878002250201ad21500c50056043808b08aa11243548095092e121c3788063083a4a1c285845308aa115c224878b006a001464681ad024e0ddc14e8091081e005408e403580c610749438495090e00d41e3840f0162082a045c41d00c6114c224830b01150256229841d08920c2c031408b80c624842734087810e50f4130806308ae1e2c9f3808b00c6107424b8453090e112418586f0811710740628a74810f018c24b841d08a6115422b84870892022c90a878b103e0c2c04d81ad0de234dc69385b10536021c67a408b811634a4031850b242a079404d8c8d024e31ca045c497090e161c37880630a16114c22a8457089248543c5881f013632340d6812706ee0a6c03981e502220004a674073991e31c4642807318d5021e13d8bde80e709ec3478bde80cf115422486a91a7e353c6948d4518ee33b41ce868f03422caa031c06700e6098413684530892026c1ba907b0892114c033807304da098404d8375036a1154354809900c6022c04381e503ba34fc6a78d291a8a00141ce868f09da2cac0d08cec810f019c039826d04c2026c04380991a92025404884ed0009026e27f81ea812b019c0398d3704c2349c67a827b08aa115c14d826d08a611241ba86a90b6235b40da82b31639022e033807304da125c24380990de2021c130806308aa115c6478c7718e231cc63f8c8901221b2c00284ed053631ac13d80df17b248b41cb8bdf19021a3c30b8c8480e701cc04584572236005a048c1db03b23222045c06708ae01cc88d809900c60a52039c8c300e6021e03180b880e701cc041c41d01cd01ce224845301060dd427f837100ce018c30b808b00e6018c033844908a6020c1ba84ff06e2185c04c80871975022e04c8cbb191e021e036907f03b20012041d07b00ce026403640819912352409e8cc080f331dc3658c8e80db107403680e7197616cc0f2807398ce109c63f406d9986323c09e8d4e80d3319c647824318e1019e22984491232280c1ba406380c6103c24a8453090e112403383c9106241ec1ba40679242018c207845308920dd40da820880c7114c224837103720dba02ac21502d6012c029804f02ce01540318067198604dc6474067883a039c0338427026e31fa033c455089232e400381b7198a1a8c25c894c80c7107421084550892110c3338743036e1aaa02ac44912ba4a044a040458212025201ec06903b20a8a016c00700ae008c83d813e8043002406580d7003f07340a1401b8fa6008400f801b000e080c83d8297004b005c0114021803e006c05c81d70c2630ec18884b103a9007e00d820300320b8200dc01b001622b49b980210b5202e4003813f0a0a01ec83d823d036e439449a9285024231d42228cf91e96106441989688037002c2d4871d0036141493f801f23aa113c231907b025224d200fc01b0b5201ec38e800b20f606dc49a9285088a0a3200dc02100ae002c2d480b9004a49fc00d802d01c6007c2f581c7187627dc38e8935250a10641048281051900b638e91d5126a118c010820928fe10640bc40258172008438e932b0b5213e428081c7003e46cc1038491048226ac39889ac803f02e4010805701c6179c039801b83de07640e98e2e802f0b3449f4015800e058c0ff401180162572004c275050e050a003c00727aa001c004802b002a4dda004c30f061a000400380090172004400b82c90509005e1c28611041a0fa4a14851f05c500461868659003900260038001061a0c3c004873f0cb21cf410488e901722c4418b93d50022038c00b814d022a10f4228810d009224ac247833f0cca03ea00bc18b017223a4256893503fa09a415680b5076a105ca6c90f501121af435f823f18e900461868001000e002439f86590e7a0c5c474871d0b0e13546fd80d300221c6c357849f0aea009c0a5924904ea12440708935024a039c4b5848112d1004605c84630e06084c0a6849a80130c34003800906ca21b40e7400981160c3c1868007003a23a41348317022a02e42538001058a0a141de86dd00d9001e004800704120004186830f00360094058804509aa37ec01e801f126a005c0068011010e06540de855d0e920154016403d9bf61354118930b011200f2022c0250036002436e9173018900f69428195037a301c2ae823f263e1d2200fc009061e0c3400080070036009400b81d1126a044c6fd84d5046208240cb80630052045412c80d30102019c0a481bd127e127c2ae823f0e920f641168e21005a4c6411782cd0122409c08382b90546007c7c5402d8436124449d4017926a12bc6fd82310412005c007813321d608e4228845708c20654016857501b60e9c1b881bb06dd00b6231845122e2169492481bd02e6086c35480f51275009601e802d0012161c00382090e3a038c022896b126a00943a4807912aa25b408d86b10b6e20d437e4079861a06740d79230804b01140038001061e009401e8009003600b461d83af0766)) (q (ReplayFast.packedGroup 6 0x7e00380190365003600c8ce103a6354a004c0190012003400f895d040a008430a861904420ab44a0810d045601fc1a9810480430064004801f0dd602940bb8056803f0064036800d8032094c0e480190012094c05580a702622502004c0190012001c3758019000e057c02b8253039202ac63c800d2762005a006c019000e057c155805680134f5400c8007014a002430b84b10559002600c800927aa088400386eb014a015c006868b0d8e2842006c0190525002602887471282006400f8009001a01443a382050092008405b847b042e01f49428029005e01a200fc019003e003402882710e8e250410b812f0129007e00c801f00de00240068217025e2252037c0190286250400383d302bd007e00c801e80a31a94006c615003200342ac93d300de447c219867b09220142037c0190ab200349e98009009201bc040801900420024028950b0201020600c82710102517404ac6752659020600c802127f60022037c0190012013e0108aed27f5003600c854d0ab2185c00681530c2a12c40af400d82e2013c00640258142003e81181e51cb9003627f81b902b206dc0b8918d001a003c04a861504a247440e48d7d01020094037800b060501be00c8827001601ba012c0190049025600c81b7231a09cc27f809d012a34d40588098814307640ed8ea4813b06dc8c684ff08ee083c00391930d4e19d40e1406780162a42031ce0921ba43a47528fd100c6019a00cc01905b6540417040198032036204dc1ab21d100be020809d005d02660db820e812b131c267856281230ebc0ab408b84d2033495493b0810f0984a04406789d2019a042c03306a2016c3c994ca8107167c00d406786a21444033853a8103369c0dc827480e30a8403881db03c23ce203fd2dd055207840e98dca80a30084028814280df0c04037407989c2015a039d08903ca39c2038d303054101be0f98e6280db028492f800880d3027c098403d807a4142033c35110461db4589406589361fb2031c06321da1a3c87440638d221a348734061800e0c42017c05f00510066054802f02de002c00c80e4805f002c058895c8033004400c802f23bd006600c801b0b3e1ca407140198e3a0064117828300ab19740624019803200d61e9814280330064394820301c500be062802f010a1c8c39480e304b6048a017c6f50016061a00ac00b10e10006041802f0a0a41ec000809926da01540ba4001805e41ec01a850500c2012c6fe892104020194031800104064aa422484550d563594282841d002a18ec24a845307d2019c0a780710bb1019e24b8421083a114c22a85270e2609ac051866101e501962828015092a114c1db82250c26537412b4063805e0184025907b006a359424c845725520e6a030c035005e018400081110fa600140ec813918cd018601a802f20f635944a04035805e013c83d841d0846085407e402f883a108c0178035005e107400a863b00c60194131806d00c6107400a863b005e01941318cbb00c2056402581db00de0012032c69b005d018e01780990d350186017841d002a18ec21180610b66098c8964061883a108c01ac04f04c2040a017c02f1a6e349c01a816f030208dc67c8d7a806b00bc69380651a920184002808109da33d469b841d002a18ec6b0831319f200d4279862104f623dc63c8d771952144c0fc805d030a15ac6d9402f80ca00bc0d684ed000a01840b788672a0a0774034402f883a108c22b844900c6013c0338073013200ba039c06700c6115422b829b092a121c20e80150c7601941e48499092e01fc043808b19f209ec378807303ca34fc6a78c4f073a08dc5ea8bd917120d4404d817a80e7107400a863b18fe01e45ec831f17ad019e031845508ae0a6c24a8487083a005431d80650792125c2248401036a4df437881b9011608a4033803503ca1b2c039406380ca024420081b500c614249e04091892a121c20e80150c7601941e48d6508aa115c14d841d002a18ec048809902de280c04a8d2f18e6312c0568d32812b025405980af18e102ce11a827b196902be20e80150c76348c6248d25015b0e741a88a78812b107400a863b012a02b411a8f6b1a4502b620e80150c7632f465f8c3d073a0d445ea4095883a005431d8f6b18fd02466b2845508ae0a6c03f8087011609ec20e80150c76295c7b580b318fd022e63981e51a51021e69081e518e101fe67681e518d50196490841d002a18ec24b8455090e1124043800500ca104467c86f10d5201fc0ed8d291a7e35146a7868f011607040488095189e0d4499e8b29035a33b204ac015082234a44908d45012211542248cf90d5206d415f409183560684627844b19d9022e043800503b634a44908d450d1e107400a863b1a7e2fcc5fe835106961b146278d411aa606d4003912a80ff115422489210d52125c24386f1010e001420e8d270b6235246bd82b717fa1b1c5f280011afd019604380051242012c20e80150c76022c6b280651ac2349c2d98d6d18c652dc1a8807f056e2982032c06503b601fa045d39104e62462043c04b02b201be27680a125be31e42628c8d00dd019603283f280ff248420e80150c76115422b8d29197634fc6908d450a124e441008d65189e0a6c676835104f62952031c41d002a18ec0364015802a1e2c031401580c610749438453089200540db81b506ee) (q (ReplayFast.packedGroup 6 0x4005804b017200740028b8a801700640128b8c8003006400493d5165e0c140df800100060034645828b02ce05a410181b5036e058c0078f290039002600c8003001a004a001c0070fa60064006800305a6354c6aa8023045e006c01691d720f60efc005809f21ea0d2401386230256460a001c01d000e000c00c801b0b42020c0b180090041003600c8057003a003400d859905a6050c6d98004801b006402b801d0e3a1bac16980550285000e00d85991b66000a004c019094e2d24002c0190006018403d81b5000e129c00286b705f21bb4136815a800b0064001806100f606dc1018169000e058c0d681b502ce0564253801708760484942808f010e09b407686950dd613245fa875b04ca02441838599003e149c04593b125d24a5a001c019094e002c0018009000a504c61280b100322c44030848f060e022c9fd40058032002c1178003000e002401480050446029400680152336031200ac01900c20c14253802b0c921b5c3f690f5002a09bc108906901b9005602480148057006400384a7021e097449a40298032129c6648651077a043c13a9117009d001600c800b094e000c00386b70dda1924004929f076e196417c91b3060a00ac588893500ca09ac9bb822d08ae0014088802f041251fc0e98cd7031a332a004c0190006001c00584a704a604fc2cf85a100121adc32c82f90cb61bb4324803d126a25a41048691038e01140dd928523a9002600c82530b3e000c003813f001608bc0e282228007082c00c859f0316094c2ef800b060a129c1c786c30062029430c86090c2a01c41108033000613942b6859310521d84004895d040a1b4c014819721ea0ea423291d7011900ce16689c4806300640c8941300f100be1c28d6a801b0034002400b80160042014c4af21ea0132010c2cd1345002e0a18007003200a409f8021094e0b4c00580b11aaa354c08f90fb00c900a600c83d28043006400380350149007e23c8089067a08fc1ba401581aa03f432e925a801f005400f84ed001d007e039801f04ce079404d8e08803f007c0f28e0921ba43a47e8806300660d4402d8b1b26fa01dc1318f1f0ece12ec82a4015832e06dc0d6801500e6007c0f28e0921ba43a47e8806300660d4402d8cf900ee3c7c3b384bb010a415413b8218803f3a5c7528e9f1b3e392427783510066016c28894c4802b006c1c787d30032032480a8f97002a016c0aa4015a03a076474f401382be4f5405240038032000c85c86090365000e0018013035a011a001c0191f62011c00c801f1bd600548558021002606dc85890f706a600bc76885c1005212dc00181a2805f006400a90ab003e37ac00981b721620d4c0178e7b115631e47ff402f8032004c00f8deb002a42ac0db90f7216203a485080532551007e0108013036a007c0334021832e011a009c013002b007c00c93250365004e00c80151ece418400981a7033242c441f8fb08027004c63c8014802700647b380311e2600ec10f8015004237ac8308013215616bc1298041005e034401b90b1242213ac2878f7d02861e343c882750ef2201429c8347069642842838337084a03aa018c019006242c40108deb006f007c76b4031803200540108deb20c2004c8558f670a5213ac28785e9006e1e4440285370a72024c01890ba806f00647b38165006e533473d40138032017c7b3822f2072092c0098f130086035c0f3802f04a500c600c834706960af48504021802a008463c80191ece005441f8fb1033600c47ff81ed27161e643b68ec4804300647b390ab0b5e42c490884eb0a1e06a41a980bd0a71005600c85af004237ac00f801500823b441028039032e06bc0dd90ab24223ec42e0857106ca3ffa01cc019004237ac00a8ed11ece007c05c94d9040a0e3c8508197035e418401f84f71f624e042098795045e092c81c87d71e2640cc2128b4a8043006400a8ed11ece0164018801f040a2c4405c8197071e00e401094d92162055485040218032065c0d88fb127021e543c487d71e2200848508f1309ee2d2c0248165084a22e201cc0191da216bc855942907a22762010c019032e06c478890611f6242841258b40802b00647688f6704a6008400a801f0032185ca228fb103f2263a00ac0191ece42c40608019002a4284858850f1ece13ac73d80391bd60d44a36876f100a007c2c48538807300e40d78047803e081201cc0190b5e3ec49c0879b100a007c992801920c23d9c85884eb217a0a442be80c6802b00647b390b109d639ec01b809720c2069c01c8deb00b200540288f1300ba01d41a38047057a42ea02ec0191ece41840d38e7b006e05443b387690ea61e240688f7d045e1d8c6554051834e00dc12585471ef9011e00c90b120c2069c2a38854807300648308f67008e0d8c89e8fb10826092c65582bd1e25008600c815d1da239ec04b85af21560f440108deb00a242c490880392142011c83081a700523ec40d7814712f9014600c80211bd63b4473d90ab012e361c0288fb08043006476890ab07a239ec04b85af00d242c403584fd00ba0d1c01091971f62066c014406b803239ec85590a1078a28141cc910f13e5017600c90ab09fa017400c8ed107a216bc6a48d4b00523ec40d8814500d501a6275850f0bd206a41a9908a80bb069483040519dde00a602e81f90ee5008600c86150365) (ReplayFast.packedGroup 0 0x11000e00640048003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32975 : (runProg 6 (evenMask 217) (s32975,get4 s32975 0) p32975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h72 h78 h87 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z792 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7602,(R u1 Z3 1)⟩,⟨(R Z1171 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2061,(R Z5752 u93 93),Z2061,Z2061⟩,⟨Z2868,Z6871,Z2868,Z2868⟩⟩,⟨⟨Z177,(R (R (R Z4006 u8 8) u72 72) u93 93),(R Z7761 u92 92),Z177⟩,⟨Z1369,(R Z5051 u12 12),Z1369,Z1369⟩,⟨(R u45 Z2311 45),Z6078,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),Z7009,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z509,Z4422,Z509,Z509⟩,⟨(R Z1621 u93 93),(R Z5307 u15 15),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3237 u47 47),Z7247,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z959,(R (R Z4795 u8 8) u72 72),Z959,Z959⟩,⟨(R u45 Z1899 45),(R Z5584 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),Z6700,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3455,Z7484,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,Z7628,(R u65 Z29 65)⟩,⟨Z1284,(R (R (R Z4927 u12 12) u15 15) u32 32),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5794,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),Z6935,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4044 u8 8) u72 72),Z7778,(R u65 Z226 65)⟩,⟨Z1417,(R (R Z5226 u15 15) u87 87),Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z6136,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3095,Z7031,Z3095,Z3095⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4584 u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1754,(R Z5369 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z6498,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3266,Z7292,Z3266,Z3266⟩⟩,⟨⟨Z998,(R (R Z4826 u8 8) u72 72),Z998,Z998⟩,⟨(R Z1969 u46 46),(R Z5614 u32 32),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2777,Z6735,Z2777,Z2777⟩,⟨Z3527,(R Z7523 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7704,(R u65 Z62 65)⟩,⟨Z1316,(R (R Z4977 u12 12) u87 87),Z1316,Z1316⟩,⟨(R u43 Z2216 43),Z5974,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2973,Z6954,Z2973,Z2973⟩⟩,⟨⟨(R Z323 u8 8),(R Z4190 u15 15),Z7795,(R Z323 u8 8)⟩,⟨Z1490,(R Z5249 u15 15),Z1490,Z1490⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3153 u93 93),Z7125,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z761,(R (R (R (R Z4741 u8 8) u12 12) u32 32) u72 72),Z761,Z761⟩,⟨(R u107 Z1827 107),(R Z5512 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,Z6578,Z2659,Z2659⟩,⟨Z3301,Z7435,Z3301,Z3301⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1990,Z5649,Z1990,Z1990⟩,⟨Z2810,Z6809,Z2810,Z2810⟩,⟨Z3589,Z7546,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z7737 u92 92),(R u65 Z117 65)⟩,⟨Z1341,(R (R Z5003 u12 12) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6012,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2993,Z6984,Z2993,Z2993⟩⟩,⟨⟨Z459,(R Z4248 u15 15),Z7835,Z459⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5270 u15 15) u32 32),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2521 113),Z6346,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3201,Z7196,Z3201,Z3201⟩⟩,⟨⟨Z883,(R (R (R Z4776 u8 8) u15 15) u72 72),Z883,Z883⟩,⟨Z1875,(R (R Z5541 u87 87) u93 93),Z1875,Z1875⟩,⟨Z2676,Z6638,Z2676,Z2676⟩,⟨Z3328,Z7454,Z3328,Z3328⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (R Z4866 u8 8) u32 32) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2035,Z5706,Z2035,Z2035⟩,⟨Z2841,(R Z6847 u92 92),Z2841,Z2841⟩,⟨Z3654,Z7586,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7606,(R u1 Z9 1)⟩,⟨(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88),(R (R Z4893 u8 8) u72 72),(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1250 u72 72) u86 86) u87 87) 88)⟩,⟨Z2076,(R Z5771 u32 32),Z2076,Z2076⟩,⟨(R u88 Z2875 88),Z6880,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z187,(R (R (R Z4011 u8 8) u32 32) u72 72),(R Z7765 u92 92),Z187⟩,⟨Z1383,(R Z5055 u12 12),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,Z7013,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z532 43),(R Z4470 u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u88 Z1653 88),(R Z5311 u15 15),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2557 113),Z6422,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3246,(R Z7255 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z971,(R (R (R Z4813 u8 8) u72 72) u87 87),Z971,Z971⟩,⟨(R u109 Z1925 109),Z5590,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u22 Z2747 22),Z6714,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3489,(R Z7491 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7691 u92 92),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z4934 u12 12) u15 15),Z1304,Z1304⟩,⟨(R Z2176 u46 46),Z5836,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u113 Z2937 113),Z6940,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4056 u12 12) u15 15),Z7782,(R u65 Z233 65)⟩,⟨(R Z1435 u32 32),(R (R Z5232 u15 15) u87 87),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6154,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3102 u92 92),Z7036,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4692,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1769,Z5387,Z1769,Z1769⟩,⟨Z2628,(R Z6534 u92 92),Z2628,Z2628⟩,⟨(R u48 Z3272 48),Z7412,(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩,⟨⟨Z1005,(R (R Z4832 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨(R Z2784 u86 86),Z6745,(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3542,Z7531,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7711,(R u65 Z66 65)⟩,⟨Z1320,(R (R Z4981 u12 12) u32 32),Z1320,Z1320⟩,⟨(R u107 Z2226 107),Z5986,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2979,Z6958,Z2979,Z2979⟩⟩,⟨⟨(R Z348 u72 72),(R Z4206 u15 15),Z7801,(R Z348 u72 72)⟩,⟨(R u14 Z1525 14),(R Z5255 u15 15),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2509 113),Z6300,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3173,Z7137,Z3173,Z3173⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4745 u8 8) u12 12) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1840,(R Z5518 u87 87),Z1840,Z1840⟩,⟨Z2663,Z6586,Z2663,Z2663⟩,⟨(R Z3311 u112 112),Z7440,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z4852 u8 8) u72 72) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1994,(R Z5660 u93 93),Z1994,Z1994⟩,⟨Z2818,Z6813,Z2818,Z2818⟩,⟨Z3595,Z7555,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z7742 u92 92),(R u65 Z127 65)⟩,⟨Z1351,(R (R Z5010 u12 12) u93 93),Z1351,Z1351⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6044,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2997,(R Z6993 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z478 14),(R Z4372 u87 87),Z7845,(R u14 Z478 14)⟩,⟨Z1585,(R (R Z5276 u15 15) u32 32),Z1585,Z1585⟩,⟨(R u49 Z2525 49),(R Z6362 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,Z7206,Z3205,Z3205⟩⟩,⟨⟨Z924,(R (R (R Z4781 u8 8) u15 15) u72 72),Z924,Z924⟩,⟨Z1880,(R (R Z5548 u32 32) u87 87),Z1880,Z1880⟩,⟨Z2680,Z6664,Z2680,Z2680⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩,⟨⟨Z1159,(R (R Z4870 u8 8) u72 72),Z1159,Z1159⟩,⟨Z2044,(R (R Z5714 u32 32) u93 93),Z2044,Z2044⟩,⟨Z2846,Z6851,Z2846,Z2846⟩,⟨Z3677,(R Z7590 u92 92),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7611,(R u65 Z21 65)⟩,⟨Z1254,(R (R Z4901 u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z5777 u32 32),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u88 Z2881 88),Z6893,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4024 u8 8) u72 72),Z7770,(R Z192 u72 72)⟩,⟨Z1403,(R (R Z5198 u15 15) u32 32),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6097,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3070,Z7018,Z3070,Z3070⟩⟩,⟨⟨(R u107 Z548 107),Z4504,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5336 u87 87),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,Z7260,Z3255,Z3255⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4817 u8 8) u72 72) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1944,(R (R Z5598 u32 32) u93 93),Z1944,Z1944⟩,⟨(R u22 Z2754 22),(R Z6721 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7695 u92 92),(R u1 Z38 1)⟩,⟨Z1308,(R Z4946 u12 12),Z1308,Z1308⟩,⟨Z2202,Z5869,Z2202,Z2202⟩,⟨Z2956,Z6944,Z2956,Z2956⟩⟩,⟨⟨Z247,(R (R Z4084 u12 12) u32 32),Z7787,Z247⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5238 u15 15),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u48 (R u16 Z2455 16) 48),Z6174,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨(R u45 Z3108 45),Z7086,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4728,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5405,Z1778,Z1778⟩,⟨Z2646,(R Z6548 u92 92),Z2646,Z2646⟩,⟨(R u48 Z3281 48),Z7416,(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩,⟨⟨(R u88 Z1022 88),(R (R Z4837 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1982,Z5628,Z1982,Z1982⟩,⟨Z2790,Z6784,Z2790,Z2790⟩,⟨Z3569,Z7535,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7726,(R u65 Z70 65)⟩,⟨Z1324,(R (R Z4991 u12 12) u93 93),Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z5996,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2985,Z6963,Z2985,Z2985⟩⟩,⟨⟨Z406,(R (R Z4214 u15 15) u32 32),Z7813,Z406⟩,⟨(R u14 Z1529 14),(R (R Z5259 u15 15) u93 93),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2513 113),(R Z6312 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u46 46),Z7141,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4750 u8 8) u12 12) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R Z5526 u87 87),Z1853,Z1853⟩,⟨Z2668,Z6596,Z2668,Z2668⟩,⟨(R Z3316 u112 112),(R Z7444 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z4857 u8 8) u72 72) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2006,(R Z5669 u32 32),Z2006,Z2006⟩,⟨Z2830,Z6817,Z2830,Z2830⟩,⟨Z3613,Z7563,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3983 u8 8) u15 15) u72 72),(R Z7747 u92 92),Z141⟩,⟨(R Z1355 u92 92),(R (R Z5017 u12 12) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2270 107),Z6058,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),(R Z7000 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z495,(R (R Z4383 u32 32) u87 87),Z495,Z495⟩,⟨(R Z1594 u32 32),(R Z5288 u15 15),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3209,Z7220,Z3209,Z3209⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4786 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1885,(R Z5558 u87 87),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z6680,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3382,Z7467,Z3382,Z3382⟩⟩,⟨⟨Z1163,(R (R Z4875 u8 8) u72 72),Z1163,Z1163⟩,⟨Z2049,(R Z5721 u93 93),Z2049,Z2049⟩,⟨Z2854,Z6855,Z2854,Z2854⟩,⟨Z3690,(R Z7594 u92 92),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7623,(R u65 Z25 65)⟩,⟨Z1275,(R (R (R Z4923 u12 12) u15 15) u87 87),Z1275,Z1275⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5786 u32 32),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u88 Z2886 88),(R Z6907 u92 92),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4036 u8 8) u72 72),Z7774,(R u1 Z206 1)⟩,⟨(R Z1409 u92 92),(R (R Z5222 u15 15) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3077,Z7023,Z3077,Z3077⟩⟩,⟨⟨(R u107 Z558 107),(R Z4544 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5351,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3262,Z7264,Z3262,Z3262⟩⟩,⟨⟨Z991,(R (R (R Z4822 u8 8) u72 72) u87 87),Z991,Z991⟩,⟨Z1956,(R Z5604 u93 93),Z1956,Z1956⟩,⟨Z2768,Z6725,Z2768,Z2768⟩,⟨Z3505,(R Z7512 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7700,(R u1 Z42 1)⟩,⟨Z1312,(R (R (R Z4969 u12 12) u32 32) u87 87),Z1312,Z1312⟩,⟨Z2206,Z5956,Z2206,Z2206⟩,⟨Z2965,Z6950,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4110 u12 12),Z7791,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1477,(R Z5245 u15 15),Z1477,Z1477⟩,⟨(R u49 Z2493 49),(R Z6194 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 Z3137 109),Z7102,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (R (R Z4737 u8 8) u12 12) u72 72) u87 87),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1782,Z5416,Z1782,Z1782⟩,⟨Z2651,(R Z6556 u92 92),Z2651,Z2651⟩,⟨Z3294,Z7420,Z3294,Z3294⟩⟩,⟨⟨Z1031,(R (R Z4841 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1986,Z5639,Z1986,Z1986⟩,⟨Z2797,Z6797,Z2797,Z2797⟩,⟨Z3582,Z7540,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R Z7733 u92 92),(R u1 Z89 1)⟩,⟨Z1330,(R Z4996 u12 12),Z1330,Z1330⟩,⟨(R u107 Z2235 107),Z6004,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,Z6967,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z443 65),(R Z4238 u15 15),Z7822,(R u65 Z443 65)⟩,⟨Z1558,(R (R Z5264 u15 15) u93 93),Z1558,Z1558⟩,⟨(R u113 Z2517 113),Z6332,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3191,Z7189,Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4772 u8 8) u15 15) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R Z5535 u87 87) u93 93),Z1866,Z1866⟩,⟨Z2672,Z6616,Z2672,Z2672⟩,⟨Z3320,(R Z7450 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1103 22),(R (R (R Z4861 u8 8) u32 32) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2021 u47 47),Z5685,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2837 u87 87),(R Z6839 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3635,Z7580,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z3998 u8 8) u72 72),(R Z7757 u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨Z1361,(R Z5021 u12 12),Z1361,Z1361⟩,⟨(R u107 Z2277 107),Z6068,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3033 107),Z7004,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z505,(R Z4414 u87 87),Z505,Z505⟩,⟨Z1608,(R Z5297 u15 15),Z1608,Z1608⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3232 u47 47),Z7240,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z941,(R (R Z4790 u8 8) u72 72),Z941,Z941⟩,⟨Z1889,(R Z5574 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3417,Z7479,Z3417,Z3417⟩⟩,⟨⟨Z1167,(R (R Z4880 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u48 Z2054 48),(R Z5748 u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2864 u24 24),Z6863,(R Z2864 u24 24),(R Z2864 u24 24)⟩,⟨Z3713,Z7598,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7603,(R u1 Z4 1)⟩,⟨(R u88 Z1245 88),(R (R Z4890 u8 8) u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u48 Z2063 48),(R Z5755 u32 32),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2869,Z6872,Z2869,Z2869⟩⟩,⟨⟨Z181,(R (R (R Z4008 u8 8) u72 72) u93 93),(R Z7762 u92 92),Z181⟩,⟨Z1371,(R Z5052 u12 12),Z1371,Z1371⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6080,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u107 Z3044 107),Z7010,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4424,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5308 u15 15),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3238,(R Z7248 u92 92),Z3238,Z3238⟩⟩,⟨⟨Z960,(R (R Z4796 u8 8) u72 72),Z960,Z960⟩,⟨Z1913,(R Z5585 u87 87),Z1913,Z1913⟩,⟨(R u113 Z2726 113),Z6708,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3456,Z7485,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7629,(R u65 Z30 65)⟩,⟨Z1296,(R (R Z4928 u12 12) u15 15),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5795,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z6936 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4046 u8 8) u72 72),Z7779,(R u65 Z227 65)⟩,⟨Z1422,(R (R Z5227 u15 15) u87 87),Z1422,Z1422⟩,⟨(R u109 Z2360 109),Z6140,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3099,Z7032,Z3099,Z3099⟩⟩,⟨⟨(R Z613 u80 80),(R Z4588 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1755,(R Z5375 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z6506,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u48 Z3267 48),Z7398,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z999,(R (R (R Z4827 u8 8) u72 72) u93 93),Z999,Z999⟩,⟨Z1972,(R Z5615 u32 32),Z1972,Z1972⟩,⟨Z2781,Z6739,Z2781,Z2781⟩,⟨Z3531,(R Z7525 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7706,(R u65 Z63 65)⟩,⟨Z1317,(R (R Z4978 u12 12) u87 87),Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z5976,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2975,Z6955,Z2975,Z2975⟩⟩,⟨⟨Z341,(R (R Z4198 u15 15) u87 87),Z7796,Z341⟩,⟨Z1491,(R Z5250 u15 15),Z1491,Z1491⟩,⟨(R u113 Z2506 113),Z6226,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,(R Z7128 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z764,(R (R (R Z4742 u8 8) u12 12) u72 72),Z764,Z764⟩,⟨(R u107 Z1828 107),(R Z5513 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,⟨Z3303,Z7436,Z3303,Z3303⟩⟩,⟨⟨(R u22 Z1050 22),(R (R Z4848 u8 8) u72 72),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1991,Z5651,Z1991,Z1991⟩,⟨Z2813,Z6810,Z2813,Z2813⟩,⟨Z3591,Z7548,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R Z7738 u92 92),(R u65 Z118 65)⟩,⟨Z1342,(R (R Z5004 u12 12) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2240 107),Z6014,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2994,Z6988,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z466 14),(R Z4252 u15 15),Z7836,(R u14 Z466 14)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5271 u15 15) u32 32),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2522,Z6348,Z2522,Z2522⟩,⟨Z3202,Z7198,Z3202,Z3202⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R Z4777 u8 8) u15 15) u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1876,(R (R Z5542 u32 32) u87 87),Z1876,Z1876⟩,⟨Z2677,Z6650,Z2677,Z2677⟩,⟨Z3333,Z7455,Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1114 22),(R (R (R Z4867 u8 8) u32 32) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R (R Z5710 u32 32) u93 93),Z2038,Z2038⟩,⟨Z2842,Z6848,Z2842,Z2842⟩,⟨Z3663,Z7587,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7607,(R u1 Z18 1)⟩,⟨(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R (R Z4898 u8 8) u72 72),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88)⟩,⟨Z2078,(R Z5773 u32 32),Z2078,Z2078⟩,⟨(R u88 Z2876 88),Z6883,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4012 u8 8) u32 32) u72 72),(R Z7767 u92 92),(R Z188 u72 72)⟩,⟨Z1385,(R Z5056 u12 12),Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3063,Z7014,Z3063,Z3063⟩⟩,⟨⟨(R u107 Z542 107),(R Z4474 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1655,(R Z5312 u15 15),Z1655,Z1655⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3248,(R Z7256 u92 92),Z3248,Z3248⟩⟩,⟨⟨Z982,(R (R (R Z4814 u8 8) u72 72) u87 87),Z982,Z982⟩,⟨(R u109 Z1930 109),Z5595,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z6716,Z2748,Z2748⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3818,(R Z7692 u92 92),Z35⟩,⟨(R Z1305 u93 93),(R (R Z4935 u12 12) u15 15),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2177 u46 46),Z5847,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2942,Z6941,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4066 u12 12) u87 87),Z7783,(R u65 Z237 65)⟩,⟨(R (R Z1436 u12 12) u32 32),(R (R Z5233 u15 15) u87 87),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6156,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3103 u92 92),Z7069,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4716,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1771,Z5394,Z1771,Z1771⟩,⟨Z2637,(R Z6536 u92 92),Z2637,Z2637⟩,⟨Z3275,(R Z7413 u92 92),Z3275,Z3275⟩⟩,⟨⟨Z1009,(R (R Z4834 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1979,Z5623,Z1979,Z1979⟩,⟨(R Z2785 u86 86),Z6755,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3543,Z7532,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z7719,(R u65 Z67 65)⟩,⟨Z1321,(R Z4982 u12 12),Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R Z5990 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2982,Z6960,Z2982,Z2982⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4208 u15 15),Z7804,(R (R Z349 u72 72) u87 87)⟩,⟨Z1526,(R Z5256 u15 15),Z1526,Z1526⟩,⟨(R u113 Z2510 113),Z6306,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3176,Z7138,Z3176,Z3176⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4747 u8 8) u12 12) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,(R Z5520 u87 87),Z1849,Z1849⟩,⟨Z2664,Z6588,Z2664,Z2664⟩,⟨(R Z3313 u112 112),Z7441,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z4853 u8 8) u72 72) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1995,(R Z5665 u32 32),Z1995,Z1995⟩,⟨Z2819,Z6814,Z2819,Z2819⟩,⟨Z3596,Z7557,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3890,(R Z7744 u92 92),(R u65 Z128 65)⟩,⟨Z1352,(R (R Z5011 u12 12) u93 93),Z1352,Z1352⟩,⟨(R u43 Z2245 43),Z6046,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2998,(R Z6996 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R Z4374 u87 87),Z7847,(R Z483 u12 12)⟩,⟨Z1587,(R Z5277 u15 15),Z1587,Z1587⟩,⟨(R u49 Z2526 49),(R Z6364 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3206,Z7216,Z3206,Z3206⟩⟩,⟨⟨Z925,(R (R (R Z4782 u8 8) u15 15) u72 72),Z925,Z925⟩,⟨Z1881,(R (R Z5549 u32 32) u87 87),Z1881,Z1881⟩,⟨Z2681,Z6672,Z2681,Z2681⟩,⟨Z3355,Z7459,Z3355,Z3355⟩⟩,⟨⟨Z1160,(R (R Z4872 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2046,(R (R Z5715 u32 32) u93 93),Z2046,Z2046⟩,⟨Z2848,Z6852,Z2848,Z2848⟩,⟨Z3680,(R Z7591 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7616,(R u65 Z22 65)⟩,⟨Z1255,(R (R Z4902 u8 8) u72 72),Z1255,Z1255⟩,⟨(R Z2098 u72 72),(R Z5783 u32 32),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u88 Z2882 88),Z6897,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4026 u8 8) u72 72),Z7771,(R Z193 u72 72)⟩,⟨Z1404,(R Z5201 u15 15),Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z6100,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3073,Z7019,Z3073,Z3073⟩⟩,⟨⟨(R u107 Z551 107),(R Z4522 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5337 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3258,Z7261,Z3258,Z3258⟩⟩,⟨⟨Z986,(R (R (R Z4818 u8 8) u72 72) u87 87),Z986,Z986⟩,⟨Z1947,(R Z5599 u93 93),Z1947,Z1947⟩,⟨Z2755,Z6722,Z2755,Z2755⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R Z7696 u92 92),(R u1 Z39 1)⟩,⟨Z1309,(R (R Z4966 u12 12) u87 87),Z1309,Z1309⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨Z2958,Z6945,Z2958,Z2958⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4098 u12 12),Z7788,(R u22 (R u14 Z267 14) 22)⟩,⟨Z1467,(R Z5241 u15 15),Z1467,Z1467⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),Z6176,(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,⟨(R u45 Z3115 45),Z7092,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4732,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z5413,Z1779,Z1779⟩,⟨Z2648,(R Z6550 u92 92),Z2648,Z2648⟩,⟨(R Z3286 u32 32),Z7417,(R Z3286 u32 32),(R Z3286 u32 32)⟩⟩,⟨⟨Z1025,(R (R (R Z4838 u8 8) u72 72) u93 93),Z1025,Z1025⟩,⟨Z1983,Z5629,Z1983,Z1983⟩,⟨Z2791,Z6787,Z2791,Z2791⟩,⟨Z3574,Z7536,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7728,(R u65 Z71 65)⟩,⟨Z1325,(R (R Z4992 u12 12) u32 32),Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z5998,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2986,Z6964,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4216 u15 15) u32 32),Z7814,(R u1 Z414 1)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (R Z5260 u15 15) u93 93),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u113 Z2514 113),Z6314,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3185,Z7142,Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4768 u8 8) u15 15) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z5529 u87 87),Z1856,Z1856⟩,⟨Z2669,Z6598,Z2669,Z2669⟩,⟨Z3317,(R Z7445 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u22 Z1100 22),(R (R (R Z4858 u8 8) u72 72) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2017 u47 47),(R Z5670 u32 32),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2834,(R Z6829 u92 92),Z2834,Z2834⟩,⟨Z3620,Z7564,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z3984 u8 8) u15 15) u72 72),(R Z7748 u92 92),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1356 u92 92),(R (R Z5018 u12 12) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6062 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3018 43),Z7001,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z499,(R Z4406 u87 87),Z499,Z499⟩,⟨(R (R Z1597 u15 15) u32 32),(R Z5290 u15 15),(R (R Z1597 u15 15) u32 32),(R (R Z1597 u15 15) u32 32)⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3210,Z7225,Z3210,Z3210⟩⟩,⟨⟨Z933,(R (R Z4787 u8 8) u72 72),Z933,Z933⟩,⟨Z1886,(R Z5563 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3388,Z7475,Z3388,Z3388⟩⟩,⟨⟨Z1164,(R (R Z4876 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2050,(R Z5722 u93 93),Z2050,Z2050⟩,⟨Z2857,Z6857,Z2857,Z2857⟩,⟨Z3707,(R Z7595 u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,Z7625,(R u65 Z26 65)⟩,⟨Z1276,(R (R Z4924 u12 12) u15 15),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5787 u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,Z6912,Z2887,Z2887⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4038 u8 8) u72 72),Z7775,(R u1 Z213 1)⟩,⟨(R Z1410 u92 92),(R (R Z5223 u15 15) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3078,Z7026,Z3078,Z3078⟩⟩,⟨⟨Z559,(R Z4550 u93 93),Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5352 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3263,Z7285,Z3263,Z3263⟩⟩,⟨⟨Z992,(R (R (R Z4823 u8 8) u72 72) u87 87),Z992,Z992⟩,⟨Z1959,(R Z5605 u93 93),Z1959,Z1959⟩,⟨Z2771,Z6726,Z2771,Z2771⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,Z7701,(R u1 Z43 1)⟩,⟨Z1313,(R (R Z4971 u12 12) u87 87),Z1313,Z1313⟩,⟨(R u43 Z2210 43),Z5960,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2968,Z6951,Z2968,Z2968⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4114 u12 12),Z7792,(R (R Z298 u78 78) u86 86)⟩,⟨Z1487,(R Z5246 u15 15),Z1487,Z1487⟩,⟨(R u49 Z2496 49),Z6198,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),Z7105,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (R Z4738 u8 8) u12 12) u72 72),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u107 Z1815 107),Z5417,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z6564 u92 92),Z2652,Z2652⟩,⟨Z3295,Z7421,Z3295,Z3295⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1987,Z5642,Z1987,Z1987⟩,⟨Z2806,Z6800,Z2806,Z2806⟩,⟨Z3585,Z7542,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7734 u92 92),(R u1 Z91 1)⟩,⟨Z1338,(R Z4998 u12 12),Z1338,Z1338⟩,⟨(R u107 Z2236 107),Z6005,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2990,Z6968,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4240 u15 15),Z7828,(R u65 Z446 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5265 u15 15) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2518 113),Z6334,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3193,Z7191,Z3193,Z3193⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4773 u8 8) u15 15) u72 72) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R (R Z5536 u87 87) u93 93),Z1869,Z1869⟩,⟨Z2673,Z6620,Z2673,Z2673⟩,⟨Z3324,(R Z7451 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (R Z4862 u8 8) u32 32) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2026,Z5694,Z2026,Z2026⟩,⟨(R Z2838 u87 87),(R Z6842 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3637,Z7582,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4000 u8 8) u72 72),(R Z7758 u92 92),(R (R Z167 u8 8) u12 12)⟩,⟨Z1362,(R Z5035 u12 12),Z1362,Z1362⟩,⟨(R u107 Z2278 107),Z6070,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3035 107),Z7005,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4416 u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,(R Z5299 u15 15),Z1617,Z1617⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u47 47),Z7242,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z944,(R (R Z4791 u8 8) u72 72),Z944,Z944⟩,⟨Z1890,(R Z5581 u87 87),Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z6694,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3418,Z7480,Z3418,Z3418⟩⟩,⟨⟨Z1168,(R (R Z4881 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2055,(R Z5749 u93 93),Z2055,Z2055⟩,⟨(R Z2865 u24 24),Z6866,(R Z2865 u24 24),(R Z2865 u24 24)⟩,⟨Z3715,Z7599,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7604,(R u1 Z5 1)⟩,⟨(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88),(R (R Z4891 u8 8) u72 72),(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1248 u72 72) u86 86) u87 87) 88)⟩,⟨(R u48 Z2066 48),(R Z5759 u32 32),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u88 Z2870 88),Z6873,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z182,(R (R (R Z4009 u8 8) u32 32) u72 72),(R Z7763 u92 92),Z182⟩,⟨Z1381,(R Z5053 u12 12),Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),Z7011,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4426 u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1623 u87 87),(R Z5309 u15 15),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2555 113),Z6418,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3239,(R Z7251 u92 92),Z3239,Z3239⟩⟩,⟨⟨Z962,(R (R Z4797 u8 8) u72 72),Z962,Z962⟩,⟨(R u109 Z1918 109),(R Z5586 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z6710,Z2731,Z2731⟩,⟨Z3458,Z7488,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7688 u92 92),(R u65 Z31 65)⟩,⟨(R Z1301 u93 93),(R (R Z4929 u12 12) u15 15),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2155,Z5813,Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z6937,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4048 u8 8) u72 72),Z7780,(R u65 Z231 65)⟩,⟨Z1428,(R (R Z5228 u15 15) u87 87),Z1428,Z1428⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u92 92),Z7033,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4640,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1756,(R Z5380 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6514,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3269,(R Z7401 u92 92),Z3269,Z3269⟩⟩,⟨⟨Z1003,(R (R (R Z4828 u8 8) u32 32) u72 72),Z1003,Z1003⟩,⟨Z1973,Z5617,Z1973,Z1973⟩,⟨(R Z2782 u86 86),Z6740,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3533,(R Z7527 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,Z7708,(R u65 Z64 65)⟩,⟨Z1318,(R Z4979 u12 12),Z1318,Z1318⟩,⟨(R u43 Z2224 43),Z5978,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2976,Z6956,Z2976,Z2976⟩⟩,⟨⟨Z344,(R Z4202 u15 15),Z7797,Z344⟩,⟨Z1519,(R Z5251 u15 15),Z1519,Z1519⟩,⟨(R u113 Z2507 113),Z6230,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3169,(R Z7132 u92 92),Z3169,Z3169⟩⟩,⟨⟨Z767,(R (R (R Z4743 u8 8) u12 12) u72 72),Z767,Z767⟩,⟨Z1833,(R Z5515 u87 87),Z1833,Z1833⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,⟨Z3305,Z7438,Z3305,Z3305⟩⟩,⟨⟨(R u22 Z1051 22),(R (R (R (R Z4849 u8 8) u32 32) u72 72) u93 93),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1992,(R (R Z5653 u32 32) u93 93),Z1992,Z1992⟩,⟨Z2815,Z6811,Z2815,Z2815⟩,⟨Z3593,Z7550,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R Z7739 u92 92),(R u65 Z125 65)⟩,⟨Z1343,(R (R Z5008 u12 12) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2241 107),Z6032,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2995,Z6991,Z2995,Z2995⟩⟩,⟨⟨Z469,(R Z4270 u93 93),Z7842,Z469⟩,⟨Z1572,(R (R Z5273 u15 15) u32 32),Z1572,Z1572⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3203,Z7200,Z3203,Z3203⟩⟩,⟨⟨Z907,(R (R (R Z4778 u8 8) u15 15) u72 72),Z907,Z907⟩,⟨Z1877,(R (R Z5544 u32 32) u87 87),Z1877,Z1877⟩,⟨Z2678,Z6656,Z2678,Z2678⟩,⟨Z3341,Z7456,Z3341,Z3341⟩⟩,⟨⟨(R u22 Z1115 22),(R (R Z4868 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2041,(R (R Z5711 u32 32) u93 93),Z2041,Z2041⟩,⟨Z2843,Z6849,Z2843,Z2843⟩,⟨Z3665,(R Z7588 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7608,(R u65 Z19 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u87 87) 88),(R (R Z4899 u8 8) u72 72),(R u88 (R (R Z1252 u72 72) u87 87) 88),(R u88 (R (R Z1252 u72 72) u87 87) 88)⟩,⟨Z2081,(R Z5775 u32 32),Z2081,Z2081⟩,⟨(R u88 Z2879 88),Z6886,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4016 u8 8) u72 72),(R Z7768 u92 92),(R Z189 u72 72)⟩,⟨Z1397,(R (R Z5194 u15 15) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2317 109),Z6092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3065,Z7015,Z3065,Z3065⟩⟩,⟨⟨(R u107 Z545 107),(R Z4476 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u88 Z1660 88),(R (R Z5330 u32 32) u87 87),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2575,Z6428,Z2575,Z2575⟩,⟨Z3250,Z7257,Z3250,Z3250⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R (R Z4815 u8 8) u72 72) u87 87) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1931 109),Z5596,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2749 22),Z6717,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3493,Z7493,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R Z7693 u92 92),(R u1 Z36 1)⟩,⟨(R Z1306 u93 93),(R (R Z4936 u12 12) u15 15),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2178 u46 46),Z5857,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2946,Z6942,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u12 12),Z7784,(R u65 Z239 65)⟩,⟨(R Z1437 u12 12),(R (R Z5234 u15 15) u87 87),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6160,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3104 u92 92),Z7073,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1774,Z5399,Z1774,Z1774⟩,⟨Z2643,(R Z6538 u92 92),Z2643,Z2643⟩,⟨(R u48 Z3276 48),Z7414,(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z4835 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1980,Z5624,Z1980,Z1980⟩,⟨(R Z2786 u86 86),Z6758,(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3553,Z7533,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7723,(R u65 Z68 65)⟩,⟨Z1322,(R Z4988 u12 12),Z1322,Z1322⟩,⟨(R u107 Z2228 107),(R Z5992 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2983,(R Z6961 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4210 u15 15) u93 93),Z7806,(R (R Z350 u72 72) u87 87)⟩,⟨(R u22 (R u14 Z1527 14) 22),(R Z5257 u15 15),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨(R u113 Z2511 113),Z6308,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u46 46),Z7139,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4748 u8 8) u12 12) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1850,(R (R Z5521 u87 87) u93 93),Z1850,Z1850⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,⟨(R Z3314 u112 112),Z7442,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z4855 u8 8) u72 72) u93 93),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1996,(R Z5666 u32 32),Z1996,Z1996⟩,⟨Z2821,Z6815,Z2821,Z2821⟩,⟨Z3608,Z7560,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3976 u8 8) u12 12) u72 72),(R Z7745 u92 92),(R u65 Z130 65)⟩,⟨Z1353,(R (R Z5012 u12 12) u32 32),Z1353,Z1353⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6050,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z2999,(R Z6997 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z488,(R (R Z4378 u87 87) u93 93),Z7851,Z488⟩,⟨Z1590,(R Z5279 u15 15),Z1590,Z1590⟩,⟨(R u49 Z2527 49),Z6366,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3207,(R Z7217 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R Z930 u86 86),(R (R (R Z4783 u8 8) u15 15) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1882,(R (R Z5550 u32 32) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z6674,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3357,Z7460,Z3357,Z3357⟩⟩,⟨⟨Z1161,(R (R Z4873 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2047,(R (R Z5716 u32 32) u93 93),Z2047,Z2047⟩,⟨Z2851,Z6853,Z2851,Z2851⟩,⟨Z3683,(R Z7592 u92 92),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,Z7617,(R u65 Z23 65)⟩,⟨Z1267,(R (R Z4903 u8 8) u72 72),Z1267,Z1267⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5784 u32 32),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u88 Z2884 88),Z6902,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z194,(R (R Z4028 u8 8) u72 72),Z7772,Z194⟩,⟨(R Z1407 u92 92),(R Z5204 u15 15),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),Z6112,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3074,Z7020,Z3074,Z3074⟩⟩,⟨⟨(R u107 Z556 107),(R Z4538 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5338 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3260,Z7262,Z3260,Z3260⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4819 u8 8) u72 72) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1953,(R Z5600 u93 93),Z1953,Z1953⟩,⟨Z2762,Z6723,Z2762,Z2762⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7697,(R u1 Z40 1)⟩,⟨Z1310,(R (R Z4967 u12 12) u87 87),Z1310,Z1310⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨Z2959,Z6946,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4106 u12 12),Z7789,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1468,(R Z5243 u15 15),Z1468,Z1468⟩,⟨(R u49 Z2490 49),Z6178,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3121 45),(R Z7097 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R Z4734 u8 8) u12 12) u15 15) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1780,Z5414,Z1780,Z1780⟩,⟨Z2649,(R Z6552 u92 92),Z2649,Z2649⟩,⟨Z3291,Z7418,Z3291,Z3291⟩⟩,⟨⟨(R u88 Z1027 88),(R (R (R Z4839 u8 8) u32 32) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1984,Z5630,Z1984,Z1984⟩,⟨Z2795,Z6789,Z2795,Z2795⟩,⟨Z3575,Z7537,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3875,Z7729,Z87⟩,⟨Z1326,(R Z4993 u12 12),Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6000,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2987,Z6965,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R Z4224 u15 15),Z7815,(R u65 Z437 65)⟩,⟨(R u14 Z1538 14),(R (R Z5261 u15 15) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2515 113),Z6316,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3186,Z7144,Z3186,Z3186⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R (R Z5532 u32 32) u87 87) u93 93),Z1859,Z1859⟩,⟨Z2670,Z6600,Z2670,Z2670⟩,⟨Z3318,(R Z7447 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u22 Z1101 22),(R (R (R Z4859 u8 8) u32 32) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2018 u47 47),Z5672,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2835 u87 87),Z6830,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3632,(R Z7578 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z3994 u8 8) u72 72) u87 87),(R Z7752 u92 92),(R Z164 u8 8)⟩,⟨(R Z1359 u92 92),(R (R Z5019 u12 12) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6064 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3028 107),Z7002,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z500,(R Z4410 u87 87),Z500,Z500⟩,⟨Z1604,(R Z5291 u15 15),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,(R Z7238 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u86 86),(R (R (R Z4788 u8 8) u72 72) u93 93),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1887,(R Z5565 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z6686,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3412,Z7476,Z3412,Z3412⟩⟩,⟨⟨Z1165,(R (R Z4877 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u48 Z2051 48),(R Z5734 u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2861,Z6859,Z2861,Z2861⟩,⟨Z3708,(R Z7596 u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7626,(R u65 Z27 65)⟩,⟨Z1278,(R (R Z4925 u12 12) u15 15),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5788 u32 32),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,Z6915,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4040 u8 8) u72 72),Z7776,(R u65 Z221 65)⟩,⟨(R Z1411 u92 92),(R (R (R Z5224 u15 15) u87 87) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6132 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3089,Z7027,Z3089,Z3089⟩⟩,⟨⟨Z593,(R Z4563 u32 32),Z593,Z593⟩,⟨Z1731,Z5360,Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z6446,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3264,Z7288,Z3264,Z3264⟩⟩,⟨⟨Z993,(R (R (R Z4824 u8 8) u72 72) u87 87),Z993,Z993⟩,⟨Z1962,(R Z5606 u93 93),Z1962,Z1962⟩,⟨Z2772,Z6729,Z2772,Z2772⟩,⟨Z3517,Z7518,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,Z7702,(R u1 Z44 1)⟩,⟨Z1314,(R (R Z4975 u12 12) u87 87),Z1314,Z1314⟩,⟨(R u43 Z2212 43),Z5962,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2970,Z6952,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4116 u12 12),Z7793,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1488,(R (R Z5247 u15 15) u93 93),Z1488,Z1488⟩,⟨(R u49 Z2499 49),Z6206,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3143 109),(R Z7118 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u14 Z688 14),(R (R (R Z4739 u8 8) u12 12) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u107 Z1818 107),(R Z5509 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z6572,Z2653,Z2653⟩,⟨Z3297,Z7422,Z3297,Z3297⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4845 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,Z5647,Z1988,Z1988⟩,⟨Z2807,Z6802,Z2807,Z2807⟩,⟨Z3586,Z7543,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R Z7735 u92 92),(R u1 Z100 1)⟩,⟨Z1339,(R Z4999 u12 12),Z1339,Z1339⟩,⟨(R u107 Z2237 107),Z6006,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2991,Z6970,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R Z4244 u15 15),Z7829,(R u65 Z449 65)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5266 u15 15) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2519 113),Z6336,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3195,(R Z7192 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z4774 u8 8) u15 15) u32 32) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R (R Z5538 u87 87) u93 93),Z1870,Z1870⟩,⟨Z2674,Z6626,Z2674,Z2674⟩,⟨Z3325,(R Z7452 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u22 Z1105 22),(R (R (R Z4864 u8 8) u32 32) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨(R Z2839 u87 87),(R Z6844 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3639,Z7583,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4002 u8 8) u72 72),(R Z7759 u92 92),Z175⟩,⟨Z1365,(R Z5044 u12 12),Z1365,Z1365⟩,⟨(R Z2294 u112 112),Z6072,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u107 Z3037 107),Z7006,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4418 u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5300 u15 15),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z6410 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u47 47),Z7244,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z957,(R (R Z4792 u8 8) u72 72),Z957,Z957⟩,⟨(R u45 Z1892 45),(R Z5582 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3451,Z7482,Z3451,Z3451⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4882 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u48 Z2057 48),(R Z5750 u93 93),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R Z2866 u24 24),Z6869,(R Z2866 u24 24),(R Z2866 u24 24)⟩,⟨Z3716,Z7600,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z7605,(R u1 Z8 1)⟩,⟨(R u88 (R (R Z1249 u86 86) u87 87) 88),(R (R Z4892 u8 8) u72 72),(R u88 (R (R Z1249 u86 86) u87 87) 88),(R u88 (R (R Z1249 u86 86) u87 87) 88)⟩,⟨(R Z2072 u8 8),(R Z5760 u32 32),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u88 Z2873 88),Z6874,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z183,(R (R (R Z4010 u8 8) u32 32) u72 72),(R Z7764 u92 92),Z183⟩,⟨Z1382,(R Z5054 u12 12),Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,Z7012,Z3047,Z3047⟩⟩,⟨⟨Z512,(R Z4428 u93 93),Z512,Z512⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5310 u15 15),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),Z6420,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3241,(R Z7253 u92 92),Z3241,Z3241⟩⟩,⟨⟨Z970,(R (R Z4798 u8 8) u72 72),Z970,Z970⟩,⟨(R u109 Z1924 109),(R Z5587 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z6712,Z2734,Z2734⟩,⟨Z3488,Z7490,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R Z7689 u92 92),(R u65 Z32 65)⟩,⟨(R Z1302 u93 93),(R (R Z4933 u12 12) u15 15),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,Z5815,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z6938,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4054 u12 12) u15 15),Z7781,(R u65 Z232 65)⟩,⟨(R (R Z1434 u12 12) u32 32),(R (R Z5231 u15 15) u87 87),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3101 u92 92),Z7035,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z615 u92 92),Z4648,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1768,(R Z5381 u32 32),Z1768,Z1768⟩,⟨Z2626,Z6518,Z2626,Z2626⟩,⟨(R u48 Z3270 48),Z7402,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z1004,(R (R Z4829 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1975,Z5619,Z1975,Z1975⟩,⟨(R Z2783 u86 86),Z6742,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3540,(R Z7530 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7709,(R u65 Z65 65)⟩,⟨Z1319,(R (R Z4980 u12 12) u93 93),Z1319,Z1319⟩,⟨(R (R u43 Z2225 43) u47 47),Z5980,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2978,Z6957,Z2978,Z2978⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4204 u15 15),Z7799,(R (R Z347 u72 72) u87 87)⟩,⟨(R u22 Z1524 22),(R Z5254 u15 15),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u113 Z2508 113),Z6298,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3171,(R Z7134 u92 92),Z3171,Z3171⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4744 u8 8) u12 12) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1837,(R Z5517 u87 87),Z1837,Z1837⟩,⟨Z2662,Z6584,Z2662,Z2662⟩,⟨Z3308,Z7439,Z3308,Z3308⟩⟩,⟨⟨Z1068,(R (R (R Z4850 u8 8) u72 72) u93 93),Z1068,Z1068⟩,⟨Z1993,(R Z5659 u93 93),Z1993,Z1993⟩,⟨Z2816,Z6812,Z2816,Z2816⟩,⟨Z3594,Z7553,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R Z7740 u92 92),(R u65 Z126 65)⟩,⟨Z1350,(R (R Z5009 u12 12) u93 93),Z1350,Z1350⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨Z2996,(R Z6992 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z477 14),(R Z4370 u87 87),Z7844,(R u14 Z477 14)⟩,⟨Z1583,(R (R Z5274 u15 15) u32 32),Z1583,Z1583⟩,⟨(R u49 Z2524 49),Z6352,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3204,Z7201,Z3204,Z3204⟩⟩,⟨⟨Z923,(R (R (R Z4780 u8 8) u15 15) u72 72),Z923,Z923⟩,⟨Z1879,(R (R Z5547 u32 32) u87 87),Z1879,Z1879⟩,⟨Z2679,Z6660,Z2679,Z2679⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩,⟨⟨(R (R u22 Z1119 22) u24 24),(R (R Z4869 u8 8) u72 72),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2043,(R (R Z5713 u32 32) u93 93),Z2043,Z2043⟩,⟨Z2845,Z6850,Z2845,Z2845⟩,⟨Z3675,(R Z7589 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7610,(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),(R (R Z4900 u8 8) u72 72),(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z2087,(R Z5776 u32 32),Z2087,Z2087⟩,⟨Z2880,Z6892,Z2880,Z2880⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4020 u8 8) u72 72),Z7769,(R Z190 u72 72)⟩,⟨Z1401,(R (R Z5197 u15 15) u93 93),Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z6094,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z7016,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z547 107),Z4502,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u88 Z1666 88),(R Z5333 u87 87),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3252,Z7258,Z3252,Z3252⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R (R Z4816 u8 8) u32 32) u72 72) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,Z5597,Z1943,Z1943⟩,⟨(R u22 Z2750 22),Z6718,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3822,(R Z7694 u92 92),(R u1 Z37 1)⟩,⟨Z1307,(R Z4939 u12 12),Z1307,Z1307⟩,⟨Z2201,Z5858,Z2201,Z2201⟩,⟨Z2949,Z6943,Z2949,Z2949⟩⟩,⟨⟨Z244,(R Z4074 u12 12),Z7786,Z244⟩,⟨(R (R Z1438 u12 12) u32 32),(R (R Z5236 u15 15) u93 93),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6168,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4724,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1775,Z5402,Z1775,Z1775⟩,⟨Z2645,(R Z6542 u92 92),Z2645,Z2645⟩,⟨(R u48 Z3278 48),Z7415,(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩,⟨⟨(R u88 Z1021 88),(R (R Z4836 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1981,Z5626,Z1981,Z1981⟩,⟨Z2787,Z6780,Z2787,Z2787⟩,⟨Z3555,Z7534,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7725,(R u65 Z69 65)⟩,⟨Z1323,(R Z4989 u12 12),Z1323,Z1323⟩,⟨(R u107 Z2229 107),Z5994,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2984,Z6962,Z2984,Z2984⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4212 u15 15) u93 93),Z7808,(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1528 22),(R (R (R Z5258 u15 15) u32 32) u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2512 113),(R Z6310 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u46 46),Z7140,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z776,(R (R (R Z4749 u8 8) u12 12) u72 72),Z776,Z776⟩,⟨Z1851,(R (R Z5522 u32 32) u87 87),Z1851,Z1851⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,⟨(R Z3315 u112 112),Z7443,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z4856 u8 8) u72 72) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2000,(R Z5668 u32 32),Z2000,Z2000⟩,⟨Z2827,Z6816,Z2827,Z2827⟩,⟨Z3610,Z7562,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z3982 u8 8) u15 15) u72 72),(R Z7746 u92 92),Z139⟩,⟨(R Z1354 u92 92),(R (R Z5013 u12 12) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6052,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R u43 Z3005 43),(R Z6998 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z489,(R (R Z4382 u32 32) u87 87),Z7852,Z489⟩,⟨(R (R Z1593 u15 15) u32 32),(R Z5284 u15 15),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3208,Z7218,Z3208,Z3208⟩⟩,⟨⟨(R Z931 u86 86),(R (R (R Z4785 u8 8) u72 72) u87 87),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1884,(R Z5556 u87 87),Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z6676,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3359,Z7464,Z3359,Z3359⟩⟩,⟨⟨Z1162,(R (R Z4874 u8 8) u72 72),Z1162,Z1162⟩,⟨Z2048,(R Z5718 u93 93),Z2048,Z2048⟩,⟨Z2852,Z6854,Z2852,Z2852⟩,⟨Z3684,(R Z7593 u92 92),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7619,(R u65 Z24 65)⟩,⟨Z1273,(R (R Z4921 u12 12) u15 15),Z1273,Z1273⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5785 u32 32),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u88 Z2885 88),Z6906,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4034 u8 8) u72 72),Z7773,(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),(R Z5207 u15 15),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3075,Z7021,Z3075,Z3075⟩⟩,⟨⟨(R u107 Z557 107),(R Z4542 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5339 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3261,Z7263,Z3261,Z3261⟩⟩,⟨⟨Z989,(R (R (R Z4820 u8 8) u72 72) u87 87),Z989,Z989⟩,⟨Z1955,(R Z5602 u93 93),Z1955,Z1955⟩,⟨Z2763,Z6724,Z2763,Z2763⟩,⟨Z3503,Z7500,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7699,(R u1 Z41 1)⟩,⟨Z1311,(R (R (R Z4968 u12 12) u87 87) u93 93),Z1311,Z1311⟩,⟨Z2205,Z5872,Z2205,Z2205⟩,⟨Z2962,(R Z6949 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4108 u12 12),Z7790,(R (R Z296 u72 72) u86 86)⟩,⟨Z1471,(R Z5244 u15 15),Z1471,Z1471⟩,⟨(R u49 Z2491 49),Z6182,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3134 109),Z7098,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R Z4735 u8 8) u12 12) u72 72),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1781,Z5415,Z1781,Z1781⟩,⟨Z2650,(R Z6554 u92 92),Z2650,Z2650⟩,⟨Z3292,Z7419,Z3292,Z3292⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1985,Z5631,Z1985,Z1985⟩,⟨Z2796,Z6793,Z2796,Z2796⟩,⟨Z3581,Z7538,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7732,Z88⟩,⟨Z1327,(R Z4994 u12 12),Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6002,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2988,Z6966,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z440 65),(R Z4232 u15 15),Z7817,(R u65 Z440 65)⟩,⟨(R u22 (R u14 Z1539 14) 22),(R (R Z5262 u15 15) u93 93),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u113 Z2516 113),Z6326,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3189,Z7165,Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4771 u8 8) u15 15) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R (R Z5533 u87 87) u93 93),Z1863,Z1863⟩,⟨Z2671,Z6610,Z2671,Z2671⟩,⟨Z3319,(R Z7449 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (R Z4860 u8 8) u32 32) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2020 u47 47),Z5678,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2836 u87 87),Z6833,(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3633,Z7579,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z3996 u8 8) u72 72) u87 87),(R Z7754 u92 92),(R Z165 u12 12)⟩,⟨Z1360,(R (R Z5020 u12 12) u32 32),Z1360,Z1360⟩,⟨(R u107 Z2276 107),Z6066,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),Z7003,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z501,(R Z4412 u87 87),Z501,Z501⟩,⟨Z1605,(R Z5294 u15 15),Z1605,Z1605⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3220,Z7239,Z3220,Z3220⟩⟩,⟨⟨Z936,(R (R (R Z4789 u8 8) u32 32) u72 72),Z936,Z936⟩,⟨Z1888,(R Z5571 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z6690,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3413,Z7478,Z3413,Z3413⟩⟩,⟨⟨Z1166,(R (R Z4879 u8 8) u72 72),Z1166,Z1166⟩,⟨Z2052,(R Z5747 u93 93),Z2052,Z2052⟩,⟨(R Z2862 u24 24),Z6860,(R Z2862 u24 24),(R Z2862 u24 24)⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,Z7627,(R u65 Z28 65)⟩,⟨Z1283,(R (R (R Z4926 u12 12) u15 15) u93 93),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5793,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),Z6933,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4042 u8 8) u72 72),Z7777,(R u65 Z225 65)⟩,⟨Z1415,(R (R (R Z5225 u15 15) u32 32) u87 87),Z1415,Z1415⟩,⟨(R u109 Z2327 109),Z6134,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3092,Z7030,Z3092,Z3092⟩⟩,⟨⟨Z606,(R Z4580 u32 32),Z606,Z606⟩,⟨Z1742,(R Z5364 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2613 113),Z6448,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3265,Z7289,Z3265,Z3265⟩⟩,⟨⟨Z997,(R (R (R Z4825 u8 8) u72 72) u87 87),Z997,Z997⟩,⟨(R Z1967 u46 46),(R Z5611 u32 32),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2774,Z6730,Z2774,Z2774⟩,⟨Z3519,(R Z7522 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,Z7703,(R u1 Z45 1)⟩,⟨Z1315,(R (R Z4976 u12 12) u87 87),Z1315,Z1315⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2972,Z6953,Z2972,Z2972⟩⟩,⟨⟨Z300,(R Z4120 u12 12),Z7794,Z300⟩,⟨Z1489,(R (R Z5248 u15 15) u32 32),Z1489,Z1489⟩,⟨(R u49 Z2502 49),Z6214,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 Z3145 109),Z7119,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u93 93),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨(R u107 Z1819 107),(R (R Z5510 u87 87) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,Z6574,Z2654,Z2654⟩,⟨Z3299,(R Z7434 u92 92),Z3299,Z3299⟩⟩,⟨⟨Z1042,(R (R Z4846 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1989,Z5648,Z1989,Z1989⟩,⟨Z2809,(R Z6808 u92 92),Z2809,Z2809⟩,⟨Z3587,Z7545,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7736 u92 92),(R u65 Z115 65)⟩,⟨Z1340,(R Z5000 u12 12),Z1340,Z1340⟩,⟨(R u107 Z2238 107),Z6010,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2992,Z6983,Z2992,Z2992⟩⟩,⟨⟨Z455,(R Z4246 u15 15),Z7832,Z455⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5267 u15 15) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2520 113),Z6340,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3198,Z7193,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4775 u8 8) u15 15) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,(R (R Z5539 u87 87) u93 93),Z1873,Z1873⟩,⟨Z2675,Z6628,Z2675,Z2675⟩,⟨Z3326,Z7453,Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1112 22),(R (R (R Z4865 u8 8) u32 32) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨Z2840,(R Z6846 u92 92),Z2840,Z2840⟩,⟨Z3641,Z7584,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4004 u8 8) u72 72),(R Z7760 u92 92),Z176⟩,⟨Z1368,(R Z5045 u12 12),Z1368,Z1368⟩,⟨(R u45 Z2309 45),Z6074,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z7008,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4420 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5301 u15 15),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R Z6412 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3236 u47 47),Z7246,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z958,(R (R Z4793 u8 8) u72 72),Z958,Z958⟩,⟨(R u45 Z1898 45),(R Z5583 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),Z6698,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3452,Z7483,Z3452,Z3452⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4885 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u48 Z2060 48),(R Z5751 u93 93),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2867,Z6870,Z2867,Z2867⟩,⟨Z3719,Z7601,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32975 ok32975)
