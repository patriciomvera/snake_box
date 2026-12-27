import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s22546 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (node (lf 516135) (lf 131953878499386) (lf 516135) (lf 516135)) (lf 8855446076609906966728) (lf 17249001657)) (node (node (lf 1400971) (lf 8264825971336519286800) (lf 1400971) (lf 1400971)) (node (lf 12416639129) (lf 9371900858127027437632) (lf 12416639129) (lf 12416639129)) (lf 614427) (lf 3359007)) (node (node (lf 3691241495) (lf 7527046284777389129752) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 101164599672846) (lf 140200551833759) (lf 140200551833759)) (lf 7315693637) (lf 3375473)) (node (node (lf 125905692598437) (lf 918821193724297246) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 17181802604) (lf 5302231115) (lf 5302231115)) (lf 1080994218401956012) (lf 878304192522305566))) (node (node (node (lf 7158066364012550996100) (lf 107214598537270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 925713) (lf 13422788680) (lf 925713) (lf 925713)) (lf 8117540287063797563540) (lf 17114816747)) (node (node (lf 1171471) (lf 8855193839290336739344) (lf 1171471) (lf 1171471)) (node (lf 138001528610995) (lf 14966669354) (lf 138001528610995) (lf 138001528610995)) (lf 6241820749) (lf 3522875)) (node (node (lf 84122774184073) (lf 8855274908481676066840) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922748) (lf 8781587005880947834894) (lf 140750441922748) (lf 140750441922748)) (lf 15638257831) (lf 3539325)) (node (node (lf 2751782949) (lf 11275305000) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 8707709969688055742500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1080995317913796814) (lf 918841537642201128))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 837769598262853778) (lf 139652204838996) (lf 837769598262853778) (lf 837769598262853778)) (lf 1777863) (lf 140204310388927)) (node (node (lf 927828394321764486) (lf 9664692240) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953559213) (lf 140753326932051) (lf 12953559213) (lf 12953559213)) (lf 1826975) (lf 3490125)) (node (node (lf 1269907) (lf 6715371534432717832222) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 93469628776486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789388489) (lf 878301992559493136)) (node (node (lf 128105521160357) (lf 131952938975276) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523155985) (lf 1153024870108856362) (lf 44535523155985) (lf 44535523155985)) (lf 1153054011731837160) (lf 927848737165393964))) (node (node (node (lf 110511187370119) (lf 116561319788628) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669479) (lf 8855301948771138011194) (lf 135802102669479) (lf 135802102669479)) (lf 5973286937) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 918813497142902800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341791) (lf 6272640657369000624136) (lf 4228341791) (lf 4228341791)) (lf 1990885) (lf 3375457)) (node (node (lf 10551960982613777367054) (lf 116558836432926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 130854232637496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846250155) (lf 878307490654584856)) (node (node (lf 4094009387) (lf 9372026947921477763116) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595533) (lf 8781713136357328388164) (lf 132505178595533) (lf 132505178595533)) (lf 16443547861) (lf 12885450816)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 7449436199) (lf 112163071557696) (lf 7449436199) (lf 7449436199)) (lf 696403) (lf 17248886969)) (node (node (lf 13624500363) (lf 86871082516496) (lf 13624500363) (lf 13624500363)) (node (lf 12416524441) (lf 9372026965513663807564) (lf 12416524441) (lf 12416524441)) (lf 2056413) (lf 3490079)) (node (node (lf 12282175639) (lf 102264782405656) (lf 12282175639) (lf 12282175639)) (node (lf 1144019871287689374) (lf 129751902421006) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15638241477) (lf 3228021)) (node (node (lf 1026913085091496068) (lf 1008893186271871006) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634004080183119200394) (lf 8560036937906308562980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574799) (lf 918841536971112478))) (node (node (node (lf 1122437) (lf 918841538850160698) (lf 1122437) (lf 1122437)) (node (lf 4362444817) (lf 123158993305676) (lf 4362444817) (lf 4362444817)) (lf 729159) (lf 1144052310303654074)) (node (node (lf 5301854223) (lf 6862963493724590800912) (lf 5301854223) (lf 5301854223)) (node (lf 9224227824150620029082) (lf 15839518828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101305037) (lf 3506497)) (node (node (lf 828746454143238280) (lf 7600923333064909127704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 129752305074196) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3441023)) (node (node (lf 3825541157) (lf 9371765736944066543656) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 8560226089090658467876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1974385) (lf 11543085091))) (node (node (node (lf 11208351879) (lf 1080973874818842696) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 16107143280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2023635) (lf 9445881518900173848766)) (node (node (lf 5435957263) (lf 7527091316375616405520) (lf 5435957263) (lf 5435957263)) (node (lf 4362592315) (lf 6567680476157833232392) (lf 4362592315) (lf 4362592315)) (lf 1585320401457348696) (lf 3457359)) (node (node (lf 10671579275) (lf 94568603549726) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 97867943788586) (lf 5302198343) (lf 5302198343)) (lf 16175145161) (lf 1008913528579162128)) (node (node (lf 1044928033423917192) (lf 7379517379178834346028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 8707800044979138199594) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219) (lf 1080958476085649452))) (node (node (node (lf 92919001391241) (lf 1144037463741677664) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076626847213796245654) (lf 918836586887086138) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368537) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 1143993478646038544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341879) (lf 1153012773199069192) (lf 8523341879) (lf 8523341879)) (lf 1990887) (lf 3490145)) (node (node (lf 999903581552459926) (lf 139648580960286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614601) (lf 130854501072956) (lf 114912455614601) (lf 114912455614601)) (lf 68726792478797) (lf 1080971123154092056)) (node (node (lf 7315234853) (lf 112162400469046) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353743) (lf 1153052362329145452) (lf 132506252353743) (lf 132506252353743)) (lf 7986896951) (lf 13691543628)))) (node (node (node (node (lf 1204359) (lf 900827140072210486) (lf 1204359) (lf 1204359)) (node (lf 532525) (lf 131954281152576) (lf 532525) (lf 532525)) (lf 1728659) (lf 1108019664322756792)) (node (node (lf 13758734475) (lf 8855148803294062952464) (lf 13758734475) (lf 13758734475)) (node (lf 94902964506261946789871642) (lf 1144030862041382996) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 2056395) (lf 3277107)) (node (node (lf 12282224791) (lf 113259898847256) (lf 12282224791) (lf 12282224791)) (node (lf 4362575929) (lf 7674593210272011567118) (lf 4362575929) (lf 4362575929)) (lf 15906676901) (lf 3252619)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386436) (lf 6936741473815424745508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523735119) (lf 89620801880094))) (node (node (node (lf 1220741) (lf 1144021520219095098) (lf 1220741) (lf 1220741)) (node (lf 7583834153) (lf 116562057658446) (lf 7583834153) (lf 7583834153)) (lf 974931) (lf 114852565098911132447113276)) (node (node (lf 113809185431687) (lf 102264245534736) (lf 113809185431687) (lf 113809185431687)) (node (lf 1548349) (lf 950363987596787772) (lf 1548349) (lf 1548349)) (lf 1810637) (lf 3260741)) (node (node (lf 972878684850667656) (lf 9371810764144247308312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412161093) (lf 93469494558756) (lf 46734412161093) (lf 46734412161093)) (lf 108807456308923179341512744) (lf 878285499884830736)) (node (node (lf 7046897705) (lf 100067101294636) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 7231979452087373643814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584194641) (lf 819749701120606252))) (node (node (node (lf 1122313) (lf 1008918479804039244) (lf 1122313) (lf 1122313)) (node (lf 34638441930791) (lf 837769594571014198) (lf 34638441930791) (lf 34638441930791)) (lf 2023575) (lf 17249067201)) (node (node (lf 14026940559) (lf 8855274904083629555728) (lf 14026940559) (lf 14026940559)) (node (lf 35738356211743) (lf 9002650693891923230728) (lf 35738356211743) (lf 35738356211743)) (lf 1013431976714764496) (lf 3473749)) (node (node (lf 1548437) (lf 7600833264370896437278) (lf 1548437) (lf 1548437)) (node (lf 13490512007) (lf 127554758180906) (lf 13490512007) (lf 13490512007)) (lf 8855486620552901755048) (lf 878288798956634136)) (node (node (lf 102815948431499) (lf 7600896322462261133356) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843418185) (lf 8707718990081450033212) (lf 62127843418185) (lf 62127843418185)) (lf 16846315699) (lf 12214255651))) (node (node (node (lf 6198790635083801870468) (lf 5829855753602429288464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737953558569) (lf 8855355995265201438784) (lf 35737953558569) (lf 35737953558569)) (lf 1777865) (lf 3178773)) (node (node (lf 14295408787) (lf 8855148807692109463576) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405471) (lf 1153022668803866632) (lf 106115691405471) (lf 106115691405471)) (lf 1925315) (lf 3195235)) (node (node (lf 303139) (lf 8855274911780210950174) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 130854635290686) (lf 128107132035209) (lf 128107132035209)) (lf 68726792429645) (lf 774708756708950046)) (node (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (lf 132505178579145) (lf 2089207) (lf 13825065027)))) (node (node (node (node (lf 1335435) (lf 1008913531129298998) (lf 1335435) (lf 1335435)) (node (lf 335889) (lf 113263120072776) (lf 335889) (lf 335889)) (lf 102762089264516544363790356) (lf 8523849851)) (node (node (lf 1417349) (lf 6715371526736136437776) (lf 1417349) (lf 1417349)) (node (lf 105016045559987) (lf 14161313828) (lf 105016045559987) (lf 105016045559987)) (lf 1810525) (lf 3506487)) (node (node (lf 31337759285257) (lf 10201563160) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197728441) (lf 7010564466812788293646) (lf 141300197728441) (lf 141300197728441)) (lf 7047274535) (lf 3375485)) (node (node (lf 1035920284480454790) (lf 113260972589096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027432133) (lf 7674674287159932289060) (lf 14027432133) (lf 14027432133)) (lf 132507192058063) (lf 13087604776))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158002606098) (lf 139651802185806) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 581655) (lf 14093884496544365527102)) (node (node (lf 711647915559436422) (lf 113259361976336) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 68723839311917) (lf 1071979320820219984) (lf 68723839311917) (lf 68723839311917)) (lf 778271) (lf 3424585)) (node (node (lf 2080595979) (lf 8855446045267516456984) (lf 2080595979) (lf 2080595979)) (node (lf 125908377215173) (lf 129753378816036) (lf 125908377215173) (lf 125908377215173)) (lf 132506789404841) (lf 10939924496)) (node (node (lf 92919941079177) (lf 112161729380396) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8707664936990316838954) (lf 1712209) (lf 1712209)) (lf 141303419363537) (lf 900827139401121836))) (node (node (node (lf 40134926082057) (lf 1008919579315667022) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407855638) (lf 1008906380411404342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973385289) (lf 17248952545)) (node (node (lf 3422724115) (lf 8855301925681393827856) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 17180983304) (lf 69823350956063) (lf 69823350956063)) (lf 843877) (lf 3490135)) (node (node (lf 34636696870935) (lf 105563719991326) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 17181261866) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 10939990040)) (node (node (lf 1053936882281627786) (lf 9371846803936382615596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 7674728344649111994430) (lf 62128917192777) (lf 62128917192777)) (lf 68727329300565) (lf 12483584058))) (node (node (node (lf 7379454317793767399558) (lf 6862873421732043227152) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106115288719513) (lf 8855365002464456196160) (lf 106115288719513) (lf 106115288719513)) (lf 1007709) (lf 3375385)) (node (node (lf 954846693886673028) (lf 94568200896536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117023) (lf 1153035862943596552) (lf 140200686117023) (lf 140200686117023)) (lf 8929278100447367282850) (lf 3309929)) (node (node (lf 1368227) (lf 8855301933377975222302) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 130855843250256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057823917) (lf 10603749406)) (node (node (lf 352295) (lf 112162668904506) (lf 352295) (lf 352295)) (lf 132506252353737) (lf 16577880247) (lf 14227767363))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107724912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319503) (lf 12483264570) (lf 319503) (lf 319503)) (lf 8855378520966094717072) (lf 17248985273)) (node (node (lf 1663115) (lf 8855121781696298680336) (lf 1663115) (lf 1663115)) (node (lf 106115288604825) (lf 1080969472007602240) (lf 106115288604825) (lf 106115288604825)) (lf 1007643) (lf 3408159)) (node (node (lf 10268893331) (lf 7600833261072361553944) (lf 10268893331) (lf 10268893331)) (node (lf 864796144299327646) (lf 103363622961166) (lf 864796144299327646) (lf 864796144299327646)) (lf 7852564549) (lf 3482023)) (node (node (lf 774711505958748292) (lf 9371864810638310735902) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893214411) (lf 17181818990) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676) (lf 864780749256523806))) (node (node (node (lf 1409359877) (lf 1144021519950659638) (lf 1409359877) (lf 1409359877)) (node (lf 4362444841) (lf 139651399532616) (lf 4362444841) (lf 4362444841)) (lf 9003002018649834406036) (lf 17114816699)) (node (node (lf 2080514063) (lf 9371702673355143708688) (lf 2080514063) (lf 2080514063)) (node (lf 138001528610987) (lf 14161510460) (lf 138001528610987) (lf 138001528610987)) (lf 8389369941) (lf 3350935)) (node (node (lf 101715094462601) (lf 837753101896597528) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922744) (lf 1153035863346249742) (lf 140750441922744) (lf 140750441922744)) (lf 16040911015) (lf 3359103)) (node (node (lf 3825541159) (lf 139649252048936) (lf 3825541159) (lf 3825541159)) (node (lf 100948774286038799349235726) (lf 1153024869706203172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788374734) (lf 1008898686447255592))) (node (node (node (lf 11208302727) (lf 927851487487967304) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322978) (lf 131956428636256) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 2023641) (lf 9445881521099734106334)) (node (node (lf 927828394254614662) (lf 139647641436176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105565801365676) (lf 5460875831733246869512) (lf 105565801365676) (lf 105565801365676)) (lf 1843297) (lf 3359055)) (node (node (lf 1269899) (lf 6862945487022662680606) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 104464745218086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789388457) (lf 878304191582781456)) (node (node (lf 128104447385737) (lf 11543740460) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 8707718980185845383210) (lf 53331750412361) (lf 53331750412361)) (lf 1153054011731837136) (lf 1008900885470511148))) (node (node (node (lf 84122371432581) (lf 1144030866671910996) (lf 84122371432581) (lf 84122371432581)) (node (lf 7010591510958326464662) (lf 864793391358541882) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101272277) (lf 3285391)) (node (node (lf 1220629) (lf 8855446040869469945872) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 6789149491433807593480) (lf 8523341883) (lf 8523341883)) (lf 1876163) (lf 3408225)) (node (node (lf 86441664369572064459407374) (lf 123155906297886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 17181376568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772246187) (lf 900827138058944536)) (node (node (lf 7315234859) (lf 102266795671606) (lf 7315234859) (lf 7315234859)) (node (lf 123709085573321) (lf 1153051260133146692) (lf 123709085573321) (lf 123709085573321)) (lf 134706416615636) (lf 13087801408)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 7449436175) (lf 113262583201856) (lf 7449436175) (lf 7449436175)) (lf 1745107) (lf 1153056760913527000)) (node (node (lf 1187979) (lf 6715326490739862650896) (lf 1187979) (lf 1187979)) (node (lf 864792845495894168) (lf 1144026463994871884) (lf 864792845495894168) (lf 864792845495894168)) (lf 1810587) (lf 3522847)) (node (node (lf 10671546515) (lf 105563317338136) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 130851414065166) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15638241445) (lf 3277173)) (node (node (lf 1026915284114751620) (lf 1080950780309930014) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1153012775078117412) (lf 1679437) (lf 1679437)) (lf 8523751535) (lf 954870333990141982))) (node (node (node (lf 10000343173) (lf 1008913531397734458) (lf 10000343173) (lf 10000343173)) (node (lf 7583834157) (lf 131955086458956) (lf 7583834157) (lf 7583834157)) (lf 974937) (lf 14020088513050675347548)) (node (node (lf 87420906365067) (lf 7379472327789397770256) (lf 87420906365067) (lf 87420906365067)) (node (lf 9224227824150619963546) (lf 15973638254) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1843421) (lf 3522881)) (node (node (lf 972861642219094152) (lf 7822284261949826400280) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 6272631656766815633428) (lf 1630403) (lf 1630403)) (lf 62129453998121) (lf 3473791)) (node (node (lf 2751766537) (lf 7527109343968265453608) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967695) (lf 7674674288259443916838) (lf 131405666967695) (lf 131405666967695)) (lf 7584211053) (lf 11544059948))) (node (node (node (lf 13355835527) (lf 109964250021960) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 1728663) (lf 9408965512754617893054)) (node (node (lf 5435957257) (lf 7600878292670588829712) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244511) (lf 6789041405042750504968) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401457348688) (lf 3539279)) (node (node (lf 12550660251) (lf 6715389548831227346974) (lf 12550660251) (lf 12550660251)) (node (lf 6912811079) (lf 101166478721066) (lf 6912811079) (lf 6912811079)) (lf 16175145129) (lf 1080971122617221136)) (node (node (lf 1044936279962468488) (lf 7527091331768779194412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 1153051258388316202) (lf 53331750412305) (lf 53331750412305)) (lf 16846332147) (lf 1080971124496269356))) (node (node (node (lf 110511187435657) (lf 131954482577520) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651826838) (lf 1008908579434659898) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101272265) (lf 3547567)) (node (node (lf 1243039678253408260) (lf 6346391613663047041048) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 69823216672799) (lf 7010528434717234380808) (lf 69823216672799) (lf 69823216672799)) (lf 1892547) (lf 3514795)) (node (node (lf 999903581552459918) (lf 7084369466302363254814) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455598217) (lf 17181409340) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930637) (lf 107212585271320)) (node (node (lf 7315365933) (lf 113261912113206) (lf 7315365933) (lf 7315365933)) (node (lf 123709085573265) (lf 1153055660864077932) (lf 123709085573265) (lf 123709085573265)) (lf 8523800679) (lf 13691805772)))) (node (node (node (node (lf 1335431) (lf 918841538581725238) (lf 1335431) (lf 1335431)) (node (lf 368657) (lf 12885917760) (lf 368657) (lf 368657)) (lf 1744981) (lf 1153056760108089528)) (node (node (lf 1187973) (lf 711647914283483152) (lf 1187973) (lf 1187973)) (node (lf 94905178124558541550665770) (lf 1080987064193646688) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1663131) (lf 3309875)) (node (node (lf 12282159239) (lf 116558433779736) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1153012773601722382) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 3449251)) (node (node (lf 127005875298439) (lf 102265856147496) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285802504266) (lf 7010528450110397169700) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 140203907735787) (lf 107212987924510))) (node (node (node (lf 1351813) (lf 900827140743299136) (lf 1351813) (lf 1351813)) (node (lf 7583637521) (lf 123159127523406) (lf 7583637521) (lf 7583637521)) (lf 679959) (lf 2089087)) (node (node (lf 113810124972175) (lf 105562780467216) (lf 113810124972175) (lf 113810124972175)) (node (lf 35738222026797) (lf 140751649882174) (lf 35738222026797) (lf 35738222026797)) (lf 794719) (lf 3293509)) (node (node (lf 972878684850651272) (lf 8265060162915189489688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115941660810297348) (lf 103365099356196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960348811304) (lf 878288798419763216)) (node (node (lf 7046766601) (lf 102266124582956) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125297806) (lf 1153025969352065062) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312605488510992464) (lf 878301994438541356))) (node (node (node (lf 22541666230281) (lf 1080976073842098252) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638307680295) (lf 9371810780636921724982) (lf 34638307680295) (lf 34638307680295)) (lf 9076798002143725928598) (lf 141304358904033)) (node (node (lf 114908697059465) (lf 9371783738148436525072) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823350956087) (lf 90169080578056) (lf 69823350956087) (lf 69823350956087)) (lf 1153045214564942040) (lf 3490133)) (node (node (lf 1810621) (lf 8855211861385427648542) (lf 1810621) (lf 1810621)) (node (lf 15503843527) (lf 129753781469226) (lf 15503843527) (lf 15503843527)) (lf 7449976939) (lf 878294296514854936)) (node (node (lf 129205167038635) (lf 8855274919476792344620) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 1153025970828460092) (lf 62128917192781) (lf 62128917192781)) (lf 9224480056519836713138) (lf 12215148598))) (node (node (node (lf 7379382255801213173892) (lf 6346364587667236257808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558553) (lf 918839885421969472) (lf 35737953558553) (lf 35737953558553)) (lf 14564270233) (lf 3277077)) (node (node (lf 10268876933) (lf 711652312329994264) (lf 10268876933) (lf 10268876933)) (node (lf 140200686117051) (lf 7231979435594699227144) (lf 140200686117051) (lf 140200686117051)) (lf 1925283) (lf 3260771)) (node (node (lf 319523) (lf 837756400431480862) (lf 319523) (lf 319523)) (node (lf 8560262142083443769540) (lf 17181425726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792233005) (lf 878296495940796446)) (node (node (lf 130304812884133) (lf 12214829110) (lf 130304812884133) (lf 130304812884133)) (lf 132506252353741) (lf 2023655) (lf 13826023502)))) (node (node (node (node (lf 1597579) (lf 1080963977066709046) (lf 1597579) (lf 1597579)) (node (lf 925737) (lf 116561655005256) (lf 925737) (lf 925737)) (lf 102762974726248130400632852) (lf 8389615675)) (node (node (lf 1679493) (lf 6862945479326081286160) (lf 1679493) (lf 1679493)) (node (lf 138001528627387) (lf 14966620196) (lf 138001528627387) (lf 138001528627387)) (lf 6510321749) (lf 3522871)) (node (node (lf 10330573011789929414664) (lf 139648178307096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624304824) (lf 7010591488410552565774) (lf 106115624304824) (lf 106115624304824)) (lf 16040927463) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 116559507521576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906513101) (lf 8560118002699601379364) (lf 15906513101) (lf 15906513101)) (lf 140203907735759) (lf 878301994170105896))) (node (node (node (lf 13221798021) (lf 1080971125838446656) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357025861650) (lf 123159530176596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 974871) (lf 14093884494345342271550)) (node (node (lf 7600770206283894702214) (lf 116557896908816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115557187757) (lf 1062977069569114216) (lf 106115557187757) (lf 106115557187757)) (lf 1843423) (lf 3375437)) (node (node (lf 3959676955) (lf 1080947481775046680) (lf 3959676955) (lf 3959676955)) (node (lf 117111478853765) (lf 130852890460196) (lf 117111478853765) (lf 117111478853765)) (lf 15638257865) (lf 9664225296)) (node (node (lf 128104447402149) (lf 113261241024556) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 8707691958588081111082) (lf 44535523156041) (lf 44535523156041)) (lf 141303419347177) (lf 918828892922937388))) (node (node (node (lf 79791760605869319544422404) (lf 1008922877850550356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93696104730989123407757334) (lf 1144014369366966326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973385241) (lf 17248952513)) (node (node (lf 10134659219) (lf 864770301614358544) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 6125057697579801018376) (lf 4228341815) (lf 4228341815)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 10551960965571011592206) (lf 109961766567966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120453641) (lf 129754318340146) (lf 44535120453641) (lf 44535120453641)) (lf 15906726091) (lf 13087473688)) (node (node (lf 1053944578863022218) (lf 8855355984270085161004) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750363153) (lf 1153049060707205182) (lf 53331750363153) (lf 53331750363153)) (lf 1675403390463279188) (lf 13087752250))) (node (node (node (lf 7379454317793767399556) (lf 7084234350616960499728) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953526455) (lf 927847084676726848) (lf 12953526455) (lf 12953526455)) (lf 761883) (lf 3424537)) (node (node (lf 1237015) (lf 6715389545532692463640) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 90169483231246) (lf 105015911309471) (lf 105015911309471)) (lf 1876069) (lf 3178861)) (node (node (lf 1400995) (lf 864777998195752990) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 17181573200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080994218402152652) (lf 13087522846)) (node (node (lf 516139) (lf 113262180548666) (lf 516139) (lf 516139)) (lf 123709085524113) (lf 17114783975) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 1335420) (lf 1106053) (lf 1106053)) (node (lf 909351) (lf 139650460008506) (lf 909351) (lf 909351)) (lf 8855446076609906966672) (lf 16443580601)) (node (node (lf 11476787339) (lf 684626316519211024) (lf 11476787339) (lf 11476787339)) (node (lf 12953526441) (lf 918844283468480584) (lf 12953526441) (lf 12953526441)) (lf 104576584825608356753915930) (lf 3440927)) (node (node (lf 10671562903) (lf 8855211858086892765208) (lf 10671562903) (lf 10671562903)) (node (lf 1144019871287689398) (lf 104463134605326) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 15906709733) (lf 3506545)) (node (node (lf 1026915284316102818) (lf 8855392005370522796062) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15772278987) (lf 6789149506826970382372) (lf 15772278987) (lf 15772278987)) (lf 1080994217999302828) (lf 878307491057238046))) (node (node (node (lf 2483200005) (lf 878307492936286266) (lf 2483200005) (lf 2483200005)) (node (lf 3020234769) (lf 113263388508236) (lf 3020234769) (lf 3020234769)) (lf 9003002017000365523092) (lf 16846315707)) (node (node (lf 43432789811215) (lf 94567664025616) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010609527555859234970) (lf 14966816828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8389369933) (lf 3375425)) (node (node (lf 101715094446217) (lf 7379562404179991855128) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441906360) (lf 90169885884436) (lf 140750441906360) (lf 140750441906360)) (lf 15503777959) (lf 3383707)) (node (node (lf 2751782921) (lf 6863008542915004121128) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 8707718976887310499876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144046262788341966) (lf 1008913530189774888))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 15033401440) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1777815) (lf 9445881521099733975230)) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 78074452492296) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3408207)) (node (node (lf 1532059) (lf 756691607138664478) (lf 1532059) (lf 1532059)) (node (lf 8412670172895966150788) (lf 130853024677926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 878307490117713936)) (node (node (lf 828755251310133384) (lf 139649520484396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434569) (lf 1153025969620500522) (lf 62127843434569) (lf 62127843434569)) (lf 1153054011731804368) (lf 1008913530458210348))) (node (node (node (lf 110510650499205) (lf 1080987068958376032) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653869361651925158) (lf 9371810782835944980538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564368585) (lf 3293443)) (node (node (lf 46730922074131) (lf 1080943083728535568) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216705567) (lf 7010510420318724866056) (lf 69823216705567) (lf 69823216705567)) (lf 1876131) (lf 3440993)) (node (node (lf 105014031999119) (lf 131951999451166) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485861384) (lf 104466221613116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9224444023324234301610) (lf 918841536568459288)) (node (node (lf 59927477723179) (lf 105565330604086) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595529) (lf 1153051260938453072) (lf 132505178595529) (lf 132505178595529)) (lf 2023543) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 878304194132918326) (lf 1597573) (lf 1597573)) (node (lf 7449600039) (lf 116561118134336) (lf 7449600039) (lf 7449600039)) (lf 1728707) (lf 1153056760913526968)) (node (node (lf 1417355) (lf 7084261372214724771856) (lf 1417355) (lf 1417355)) (node (lf 1531963) (lf 954876379022393422) (lf 1531963) (lf 1531963)) (lf 1728715) (lf 3260709)) (node (node (lf 12282159251) (lf 109961363914776) (lf 12282159251) (lf 12282159251)) (node (lf 1144019321196298398) (lf 17181032462) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16443613413) (lf 3309941)) (node (node (lf 3691323431) (lf 1144001175227432990) (lf 3691323431) (lf 3691323431)) (node (lf 100344827939109294114947140) (lf 6567806592340562624548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584211023) (lf 1008913529518686238))) (node (node (node (lf 11074084997) (lf 1080971125435793466) (lf 11074084997) (lf 11074084997)) (node (lf 7583670289) (lf 13691224140) (lf 7583670289) (lf 7583670289)) (lf 729111) (lf 14020088513050675216444)) (node (node (lf 113809185431691) (lf 8855211853688846254096) (lf 113809185431691) (lf 113809185431691)) (node (lf 9224218816401005428890) (lf 2097363) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832804045) (lf 3547567)) (node (node (lf 972878684850667668) (lf 8855301930079440338968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 8707601874500905631764) (lf 1663171) (lf 1663171)) (lf 13282160193960349040712) (lf 3506559)) (node (node (lf 7046766629) (lf 8855301938875533361192) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 8560118003799113007142) (lf 113813078204559) (lf 113813078204559)) (lf 7584211049) (lf 11543273516))) (node (node (node (lf 11208417415) (lf 1144024269602144328) (lf 11208417415) (lf 11208417415)) (node (lf 34638441930803) (lf 17046683772) (lf 34638441930803) (lf 34638441930803)) (lf 2023623) (lf 17249067249)) (node (node (lf 1225023080250851336) (lf 819734305340571664) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 69823350956091) (lf 7010402333927667777544) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457315920) (lf 3375445)) (node (node (lf 12684845205) (lf 6862963501421172195358) (lf 12684845205) (lf 12684845205)) (node (lf 13893181639) (lf 103365502009386) (lf 13893181639) (lf 13893181639)) (lf 132506789159081) (lf 107212048400400)) (node (node (lf 1044936279962452104) (lf 7600878308063751618604) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434513) (lf 1153024871048380472) (lf 62127843434513) (lf 62127843434513)) (lf 16443662515) (lf 107213927448620))) (node (node (node (lf 110512261177481) (lf 1144046259834699888) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653868811560468630) (lf 1080966173472718906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843417) (lf 3326217)) (node (node (lf 10268876947) (lf 86871619387416) (lf 10268876947) (lf 10268876947)) (node (lf 8523341855) (lf 1153019370268934152) (lf 8523341855) (lf 8523341855)) (lf 1892515) (lf 3539297)) (node (node (lf 999903581552427150) (lf 819742001921966110) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 119310502109321) (lf 107764890763326) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930605) (lf 1144021517937393688)) (node (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (lf 132505178595473) (lf 8523800631) (lf 13825064995)))) (node (node (node (node (lf 1597575) (lf 954863187500105782) (lf 1597575) (lf 1597575)) (node (lf 925741) (lf 139650862661696) (lf 925741) (lf 925741)) (lf 64327135043605) (lf 1153055660596461752)) (node (node (lf 1417361) (lf 9371657637358869921808) (lf 1417361) (lf 1417361)) (node (lf 94905178124558541550665754) (lf 14966439950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056347) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 123155503644696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691421881) (lf 7010528438015769264142) (lf 106115691421881) (lf 106115691421881)) (lf 16443547813) (lf 3187075)) (node (node (lf 819747502366670982) (lf 105564391079976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12249124504285802504260) (lf 1153014974101405732) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192090831) (lf 1144021518340046878))) (node (node (node (lf 1613957) (lf 918841539252813888) (lf 1613957) (lf 1613957)) (node (lf 7583834129) (lf 131955220676686) (lf 7583834129) (lf 7583834129)) (lf 778263) (lf 14093884496544902529118)) (node (node (lf 113810124955787) (lf 109960827043856) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723839311931) (lf 140752455188542) (lf 68723839311931) (lf 68723839311931)) (lf 778319) (lf 3342661)) (node (node (lf 1269787) (lf 8855355973274968883224) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 107763145932836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282160193960214593576) (lf 878296495001272336)) (node (node (lf 57728185999369) (lf 105564659515436) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 8560226090190170095654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561) (lf 837764099630121004))) (node (node (node (lf 40133852274697) (lf 112163273277516) (lf 40133852274697) (lf 40133852274697)) (node (lf 93694038668630720082395158) (lf 918834387863830582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1777753) (lf 141304358904001)) (node (node (lf 14026940553) (lf 7527136352371890192400) (lf 14026940553) (lf 14026940553)) (node (lf 4362592287) (lf 93467615510536) (lf 4362592287) (lf 4362592287)) (lf 1153045214564942032) (lf 3359063)) (node (node (lf 120958896783508) (lf 100066161770526) (lf 120958896783508) (lf 120958896783508)) (node (lf 13893165191) (lf 130853293113386) (lf 13893165191) (lf 13893165191)) (lf 7315742763) (lf 774708756306296856)) (node (node (lf 837764100167843978) (lf 9371783753541599313964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395921) (lf 8707800054874742849596) (lf 53331750395921) (lf 53331750395921)) (lf 2007157) (lf 12214362166))) (node (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339772715033) (lf 9371864829330008408128) (lf 31339772715033) (lf 31339772715033)) (lf 1777817) (lf 3293461)) (node (node (lf 14295441557) (lf 92369177608216) (lf 14295441557) (lf 14295441557)) (node (lf 106115691372703) (lf 1153025967338799112) (lf 106115691372703) (lf 106115691372703)) (lf 1990851) (lf 3309923)) (node (node (lf 417827) (lf 7527136360068471586846) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 114362363281476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110016382146554406048989228) (lf 10603487262)) (node (node (lf 15906218149) (lf 139650191573046) (lf 15906218149) (lf 15906218149)) (lf 123709085556881) (lf 2023607) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 1080971125167358006) (lf 1335443) (lf 1335443)) (node (lf 532497) (lf 123158724870216) (lf 532497) (lf 532497)) (lf 134704470204565) (lf 8523833403)) (node (node (lf 1679533) (lf 7084306408210998558736) (lf 1679533) (lf 1679533)) (node (lf 138001394393267) (lf 14161330214) (lf 138001394393267) (lf 138001394393267)) (lf 6510321741) (lf 3359035)) (node (node (lf 10330573028832560988180) (lf 819738703387082776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620231151800) (lf 8781505941087655018510) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577798375) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 123156577386536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738501) (lf 8707691955289546227748) (lf 14832738501) (lf 14832738501)) (lf 9372026984762366017742) (lf 878304193193394216))) (node (node (node (lf 1006706695) (lf 107215269625920) (lf 1006706695) (lf 1006706695)) (node (lf 102816619585683) (lf 131955623329876) (lf 102816619585683) (lf 102816619585683)) (lf 103367511432038938879508502) (lf 115457101795695841518534718)) (node (node (lf 927820697673220230) (lf 123154966773776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12953559227) (lf 1071984268823871592) (lf 12953559227) (lf 12953559227)) (lf 1827023) (lf 3391821)) (node (node (lf 3959644179) (lf 1143997876692549656) (lf 3959644179) (lf 3959644179)) (node (lf 125908377247941) (lf 134151425392676) (lf 125908377247941) (lf 125908377247941)) (lf 15638257833) (lf 13087408144)) (node (node (lf 128104447402121) (lf 116559775957036) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 7010609518202224869418) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347153) (lf 918841537910636588))) (node (node (node (lf 84122371432583) (lf 1080980471888609364) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015777091763) (lf 7527136375461634375738) (lf 105015777091763) (lf 105015777091763)) (lf 6510288969) (lf 17248821441)) (node (node (lf 12013707411) (lf 9371810759746200797200) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148511) (lf 8560027915313891016712) (lf 34638576148511) (lf 34638576148511)) (lf 1892581) (lf 3391835)) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 130853829984306) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 878301993096364056)) (node (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1153051259730493502) (lf 62128917192721) (lf 62128917192721)) (lf 13724936101522781798484) (lf 12885426211))) (node (node (node (lf 1171595) (lf 7379382255796850196496) (lf 1171595) (lf 1171595)) (node (lf 101717107875993) (lf 9371873836529263165504) (lf 101717107875993) (lf 101717107875993)) (lf 680011) (lf 3490073)) (node (node (lf 2080579607) (lf 6862963498122637312024) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866551) (lf 91268994875406) (lf 140200551866551) (lf 140200551866551)) (lf 7315726437) (lf 3244397)) (node (node (lf 1466531) (lf 9371810767442782191646) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 130857722298476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080994218402152620) (lf 819744752982736926)) (node (node (lf 352271) (lf 116560715481146) (lf 352271) (lf 352271)) (lf 132505178546321) (lf 17114783927) (lf 15033720928))))) (node (node (node (node (node (lf 1138821) (lf 1597564) (lf 1138821) (lf 1138821)) (node (lf 909327) (lf 109964048269376) (lf 909327) (lf 909327)) (lf 8855446076609906933904) (lf 16443449529)) (node (node (lf 13624270987) (lf 9371630615761105649680) (lf 13624270987) (lf 13624270987)) (node (lf 12953526425) (lf 1080976069077368908) (lf 12953526425) (lf 12953526425)) (lf 1810635) (lf 3473695)) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 9371810785588751548574) (lf 114358739402766) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16443580645) (lf 3178869)) (node (node (lf 8412490009117514285188) (lf 954849990743326750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 7674593222366639472676) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 900827138461597726))) (node (node (node (lf 4630683653) (lf 900827140340645946) (lf 4630683653) (lf 4630683653)) (node (lf 7583670313) (lf 116561923440716) (lf 7583670313) (lf 7583670313)) (lf 729171) (lf 16846250171)) (node (node (lf 5301739535) (lf 6715389541134645952528) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 15839420524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101305045) (lf 3408193)) (node (node (lf 119309428007061) (lf 7527136356769936703512) (lf 119309428007061) (lf 119309428007061)) (node (lf 565315) (lf 93468420816916) (lf 565315) (lf 565315)) (lf 9076870068535266164902) (lf 3408255)) (node (node (lf 7046766631) (lf 819747499480105000) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 1153025969217847332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144045712696983758) (lf 1144021519011135528))) (node (node (node (lf 10134610055) (lf 1008916280780783688) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376418857106) (lf 139653010145376) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1728711) (lf 9445881521099197104318)) (node (node (lf 1140973577) (lf 7379517363785671557136) (lf 1140973577) (lf 1140973577)) (node (lf 35738356244535) (lf 6124958618387998687240) (lf 35738356244535) (lf 35738356244535)) (lf 12986944728738600517712) (lf 3440975)) (node (node (lf 10671579283) (lf 9371702681051725103134) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 17181229094) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 918841536031588368)) (node (node (lf 1044936279962468516) (lf 6863008545114027376684) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523123217) (lf 8781532978078582079530) (lf 44535523123217) (lf 44535523123217)) (lf 1153054011597586640) (lf 1080958479508570156))) (node (node (node (lf 110511187370117) (lf 123158389555296) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925142) (lf 8855355991966666555450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777877) (lf 3318163)) (node (node (lf 1243006692703223812) (lf 9372026932528314974224) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228309023) (lf 8560036922513145774088) (lf 4228309023) (lf 4228309023)) (lf 1925351) (lf 3473761)) (node (node (lf 999886538786652302) (lf 10604216350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 110514274869385) (lf 129754989428796) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 1008913529116033048)) (node (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (node (lf 114912858284177) (lf 1153052360450097232) (lf 114912858284177) (lf 114912858284177)) (lf 8523800691) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 878307492667850806) (lf 1138823) (lf 1138823)) (node (lf 368681) (lf 123158187999296) (lf 368681) (lf 368681)) (lf 1990867) (lf 1153056760913395896)) (node (node (lf 1679499) (lf 7526983229984559317008) (lf 1679499) (lf 1679499)) (node (lf 34638576115755) (lf 1080980467123880020) (lf 34638576115755) (lf 34638576115755)) (lf 2056403) (lf 3309861)) (node (node (lf 10671546503) (lf 112160387203096) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 7010510423617259749390) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 3342709)) (node (node (lf 100616656707719) (lf 94569274638376) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458500) (lf 6789167521225479897124) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8523735147) (lf 1080971123556745246))) (node (node (node (lf 13221568645) (lf 107214866972730) (lf 13221568645) (lf 13221568645)) (node (lf 4362412049) (lf 139651667968076) (lf 4362412049) (lf 4362412049)) (lf 680007) (lf 14020088513050138345532)) (node (node (lf 87420906365063) (lf 100065222246416) (lf 87420906365063) (lf 87420906365063)) (node (lf 9224227823600260169882) (lf 1004417077522071594) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810645) (lf 3195205)) (node (node (lf 7969822186296669536392) (lf 864774699660869656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 8707628896098669903892) (lf 1613893) (lf 1613893)) (lf 13282160193960349040680) (lf 3539327)) (node (node (lf 3825541129) (lf 8855355982071061905448) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125297862) (lf 1153022670817132582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584194665) (lf 13087637548))) (node (node (node (lf 13356032135) (lf 927853686511222860) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (lf 1630359) (lf 17249067233)) (node (node (lf 9731956873) (lf 9371765723749927010320) (lf 9731956873) (lf 9731956873)) (node (lf 4362592311) (lf 7231763262812585050120) (lf 4362592311) (lf 4362592311)) (lf 9445746397716005191888) (lf 3391829)) (node (node (lf 1548443) (lf 7527046288075924013086) (lf 1548443) (lf 1548443)) (node (lf 15503794375) (lf 107763548586026) (lf 15503794375) (lf 15503794375)) (lf 15638012073) (lf 1144021517400522768)) (node (node (lf 3959791659) (lf 7527109346167288709164) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 1153049060304551992) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243) (lf 1144021519279570988))) (node (node (node (lf 110512261243017) (lf 139651063988348) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 1144016568390221882) (lf 1515577) (lf 1515577)) (lf 15101272217) (lf 3522833)) (node (node (lf 117108257235091) (lf 7084261376612771282968) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691405495) (lf 8560117987306438590472) (lf 106115691405495) (lf 106115691405495)) (lf 1990891) (lf 3162467)) (node (node (lf 8191210140077751713934) (lf 7084387480700872769566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 129755123646526) (lf 128106595131529) (lf 128106595131529)) (lf 62129722466349) (lf 878294296917508126)) (node (node (lf 15906218155) (lf 123157516910646) (lf 15906218155) (lf 15906218155)) (lf 123709085556937) (lf 2023667) (lf 13825761358)))) (node (node (node (node (lf 1204363) (lf 954870335600754742) (lf 1204363) (lf 1204363)) (node (lf 532521) (lf 112163608428616) (lf 532521) (lf 532521)) (lf 102762974726248130400632900) (lf 2056315)) (node (node (lf 1679505) (lf 92368640737296) (lf 1679505) (lf 1679505)) (node (lf 94905178124558541550600218) (lf 1004417075643023374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9224371956932425629850) (lf 3424567)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (node (lf 141300197744829) (lf 7674611224670521081870) (lf 141300197744829) (lf 141300197744829)) (lf 15369543845) (lf 3219847)) (node (node (lf 1035927981128999074) (lf 112161460944936) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13758980293) (lf 8707664933691781955620) (lf 13758980293) (lf 13758980293)) (lf 140203907735783) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 954870336271843392) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 13825441870) (lf 1466419) (lf 1466419)) (lf 974919) (lf 14093884496544902398014)) (node (node (lf 113810124955783) (lf 112159850332176) (lf 113810124955783) (lf 113810124955783)) (node (lf 68723570860077) (lf 1044951125986181200) (lf 68723570860077) (lf 68723570860077)) (lf 1040479) (lf 3408201)) (node (node (lf 2080595987) (lf 918817895189413912) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 114360215797796) (lf 117111747322053) (lf 117111747322053)) (lf 16175145191) (lf 9663963152)) (node (node (lf 101716168335525) (lf 109962706092076) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 1153035864956862502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449) (lf 900814494413422636))) (node (node (node (lf 40134926016521) (lf 1144026468625399884) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855654) (lf 927841587118587958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510288981) (lf 141304358772929)) (node (node (lf 114358941237384) (lf 7600923328666862616592) (lf 114358941237384) (lf 114358941237384)) (node (lf 8523358271) (lf 114358336749576) (lf 8523358271) (lf 8523358271)) (lf 1153045214564909264) (lf 3424599)) (node (node (lf 1302559) (lf 102265185058846) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 134151828045866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 878296495538143256)) (node (node (lf 1053944578930204834) (lf 8855337969871575646252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843418129) (lf 1153051259596275772) (lf 62127843418129) (lf 62127843418129)) (lf 68727329415253) (lf 13087719478))) (node (node (node (lf 7379454317793297612932) (lf 6715299469142098378768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737953443865) (lf 7822347334334842257472) (lf 35737953443865) (lf 35737953443865)) (lf 761931) (lf 3326229)) (node (node (lf 14295408773) (lf 756688308603781144) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117047) (lf 7674728314962298044424) (lf 140200686117047) (lf 140200686117047)) (lf 1990819) (lf 3211625)) (node (node (lf 1351843) (lf 7600923336363444011038) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 129755526299716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057873069) (lf 10940039198)) (node (node (lf 1062952877763674276) (lf 105565599039546) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 132505178579089) (lf 17114783987) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 100066497888310) (lf 1597587) (lf 1597587)) (node (lf 925761) (lf 131954818023496) (lf 925761) (lf 925761)) (lf 9003002018649834406084) (lf 17114816755)) (node (node (lf 918828891648376964) (lf 7527028265980833103888) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 138001394393259) (lf 14161362986) (lf 138001394393259) (lf 138001394393259)) (lf 8389402717) (lf 3391803)) (node (node (lf 10330573028832560988168) (lf 7084387477402337886232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 8707800029585975410702) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257863) (lf 3506557)) (node (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 1153022670682914852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144046262788374758) (lf 900827139132686376))) (node (node (node (lf 9597689991) (lf 1144021520621748288) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 14228095060) (lf 133603213631667) (lf 133603213631667)) (lf 1777875) (lf 141304358887615)) (node (node (lf 927828394321764490) (lf 131951059927056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 1071986467847127148) (lf 12685107373) (lf 12685107373)) (lf 2089183) (lf 3457357)) (node (node (lf 1302683) (lf 92369580261406) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 17181212708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175145189) (lf 819744752043212816)) (node (node (lf 101716168319113) (lf 123156845821996) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434573) (lf 8707709972986590625834) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464107210014928) (lf 927836092177694764))) (node (node (node (lf 110510650499207) (lf 116559172304980) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107859607) (lf 7600923351756606799930) (lf 101717107859607) (lf 101717107859607)) (lf 6510288921) (lf 1157564758318907584)) (node (node (lf 12013723795) (lf 8855337954478412857360) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 1153011673687425032) (lf 69823216705591) (lf 69823216705591)) (lf 1925349) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 113260301500446) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877828) (lf 17181327410) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943787) (lf 878304192119652376)) (node (node (lf 3020251173) (lf 9371954890327439704108) (lf 3020251173) (lf 3020251173)) (node (lf 123709085573325) (lf 1153052359242137662) (lf 123709085573325) (lf 123709085573325)) (lf 16443662549) (lf 12886237248))) (node (node (node (lf 1269899) (lf 7526956208386795044880) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 954868682440998976) (lf 12416639145) (lf 12416639145)) (lf 1007691) (lf 3522841)) (node (node (lf 3691192343) (lf 7379472332187444281368) (lf 3691192343) (lf 3691192343)) (node (lf 140200551866527) (lf 93468018163726) (lf 140200551866527) (lf 140200551866527)) (lf 7852630117) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 8855355976573503766558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 134156257230956) (lf 1663051) (lf 1663051)) (lf 8855504637150434525356) (lf 878301993499017246)) (node (node (lf 909355) (lf 123157785346106) (lf 909355) (lf 909355)) (lf 132506252353681) (lf 16577781943) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p22546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c2e98c4a99ff10b4215825a883f102c20f4c3d881630f267ec44519f711443074cf9831a096a606c3e51819311e25c8c46988b0b2c07e8313188a317a67bc2e5180712dc6014c6f896e31ba67ac4c10222052c0b74cdf8966127c30c8cde84cb16245b4426384c611441324c0398060572679c0f5021211a40964c73898231ca678c2b5062530de17e8c3699df01ac60a4cc98c3a3322676c06300ba0082675c4c1027e059c05780ab01a631a40954c278816309a34fc71d0d3d33a62048331082d1a56392869498ef12bc63b4ce780fa008236ac7250daa10f2672c5f70bf613e2575c40b15d531d62418c74991712ec1fc846b099d1aae35686aa8dd31ba415a8c8a99c71cac364c7030d91338602a811e998312e41758cc099bf18dc64384c899bb0ffc26a4bfd89820bfc5fe4c9b896e0bb464d4cdb85de0af418d4cd9827e3252262c45d07b2131266bc40f092d335603f802099a70fb41da4cd18bea183a667c61918e90fce25483f3099d333621c811a9997015408d46a589821a92660c61919822fca652c45d07b6131a352c2f117f91a0635286a90e4a1bac34086e9194a0572664c2cd096e1b84392869d0e460a5c0ff863898e331c407e86ed02ba1a2e356868a998f12a41fa84d08d2f1c4c34b4cc58dca19ee389867a998712ac2114c518626187409d86a50e4a3142660c2a718e9311e623815c9917322c1894cbf8d4a1aa439286eb0d021ba40ae847b099131b61698c6d190132f62cd83ae997712fc17c8169092a191264bc4b30276131c370872501fa0b8464b4cb9897e0be45fa4c9999321a0265bc6210c3e13e22e9c40f0c3e174a65ac4bf0c460bfc32544238816108a20fc337083d16c624f84b30dc21c6426585b10c5d32ce0888bf49963102c20f4caf8dd61ba2656c0dd048132ae604811c995303f462f407b821e0d44229407980f2001403d4ca78c460b0a625c53f1895329621684c8994701541b04ca18c360ad43164c9f8b26165c27c4c9d88ea04b264dc58b0c71324e25b8c9299331c943704c51896e314264bc68102b9325626082f5022205a2649c4c90dc21c94628c6810e463142624c47518911c6e25b871a815f043c0574c91829202ac0b34c8f8956055234dc6ad0d3532365fb83130dd2322e37586a8991311c42a4861298bb12ec2368c5c990f1b84642c7250e45320e2a485c6990312dc2f682d30c6d31fe071815498fb052c2608bfd0552042c088824498f71b845fb4c798156024c0104c7781ea055263ac4b70bda0bac31b4c7385f604445fe4c7188be1322637c63718db1c8c39286a50625315616c84b90e37127c6218c550e3610ac38e86e3099131ae2f682d318a931a607980ed0041319e25d84ab09a531961a6837a98c7304c3164c618e3a1c6a62fc4b9059604ec0ae4c5d8956197426946cf86ca1b3c35bc71d0d6d316e6098bf698b311d462bc2871899315625b8619188618dc629c71b0e3a1c9a628c15d087618da627c6230be212fc32882f30c893136082812c9827304c38d4c4b8be212fc29b84f90c42164c3214c49821204b2344c6eb0d11311e1898c458d021c943524c438c3218b2100c4bb04013106233860e987f11942578420987b12b419b8420986f188c292c5fd0c8909860bc8c3d04c2114c2928c36987b05e40cb86698be619a233ec6eb0cf930b60be8c2c987717d461cc4710a9e184261bc04f033130d604281d8986705f42e682448e2305f42e882448d671b7c3594397872e125a387c9f705ca2562199c35100410c9e193841506651c3623284528e13141c2a846698a4a114a30ac6690e1d183630684430c291bf62858c2a8cc31984001467f8e121c4437e4335864e140c20a83348cd7047c335867e8bbb177407486670e1906260bb850b031130c6288870b82ee06221a2c3290689198e027845283e31ac4331870b0bb5060e0bb803303e2060a617c515030b05dc0c2458582ee1612616c0dd15c91bee37d85748ab715642ad8496832713e4010819309f200842ff811304d515762ae81d8831705dc003818a8d23198c3484c2b82ee062a33ac3290076145c1a046678cce19d2614c1770a160612613c46515d712bc2114ae58b9a091a570c1770305161628a85cd048e00240c545818abe0762100c4a708c613420fdc58109be1612060c7250d0102fe05f800f018107e60fc8ae104022baa0fcc1f903f62b92612c089092d308e25d846b07f61342057c0af18392b760d381a115b9308625d846d0cb2134a60fc4bb07be0e0c1d84c1d827e059a606c4bd1819306e2b081d88c4b189c31284f8980330040b78c19829200821bec34f06a206721bbc37d08820dda60bc1770a2e062a0a1c1410286008260ac473026114d637185338e3a1b3a26cc53509b214ca609c71d0dc530461c0838e981f0e1c1db4435887610d431b4c0d869a0ed2605c6230c8d0e7e1c1839e8b4b188c2e882468b47169427385a298131a043928678980f0a04602c4750261300e31b82a78d121bac396413383aa07640a285610ac6125a094c133088a04a2152c2a7092a0a92600c10b028e05ba5ffc097012a15fa5fec14b02d12fee037837897f30b445f94bf78966115c24d84c897eb04fc0b44bf3820205725f8c49d07aa0e3a5f7c4b307ba117c266408388be131203fc07f0106125a5f6c0dd0489) (ReplayFast.packedGroup 6 0x36e6360872c890b186c2424d8f8202333c2f6843d0e511c866c7815a8d431a843904db7995e13226dac10700e936ce0528b069b63188c3254daf869a0eba6d6ccaf099536ae03581289b530e04242433f806a0cfa6d3c3491979369623a854b0512184a35bc49b08ae0f3c19886b69b4702c4010439f87c20e7a37dc6ef0df5368632685f10c25367e64c84c69b3b0a246cdc069025136660828c91015e31a26cbc5f10c8536562f68d428a8f151c27c4d938a2e0d126a6c32f1a991b9e36486e69b2304140984d8f88720e8a6c6c3bd1979362e16e813b1a7534c60838d309b1312040ad4ceb820a33aa6c3c6c90e5618ea367c33109421b3c20c4d8585ca34426c1c03506812fb62e88bec9b031ad41ca4d699ad21caa363c67b0d8d35fe05b8c1c82d311440b44d6187ca35826bec3f9095611ac2684ccd8d720d821b1c36506c610546664d7b872611fc3154d79822217f418082668a4f06442ff8526867311942f08339196134b609d8d2c9aef00fc0394d7585fe35ce31186449ae3191432182c50b0e05840bf8d6f8d921a1a6b6c58b0c7135ae23f863480ff01fc04f4c75818232145f9cc7517e51c76231871c986b0aa41528627186935a6364817e8b0302142c046c78d0a1b1c3894d6799ca190a6b2c43906c1358e014809f001e01ca6b0c34d0761357e2c68d5d814e2c826adc349074535662c78d578a5e1b5c37b4d5588da196426b471782261c5a6a9c72d1aa31a240b044cf88da1964267453581821b8426444178a6a105a6a7cc870991353620c85330dc61322368cce307411afe1988419071a1afc3684d4b886e0d826a3c0af01a2022c0498d469a930e9467186388d6f106429986e3098d0d7e1af86b70719351e60e8d45821600826a1c6190c6d350628983409a7f11b469ec4ab09a134b630e82dd1805349e1c083a29a0712041d14cf982160382669c5fd0c8932fe08f867b0dca133265ec381074132962c582e90c75325e30c8c9a989719346444c178bea1842600c34d06e52b7613a8d26805700ac01784208e4b0114229471d894e133a38bc10d00411c561df856b071a0e8436186ba8e2712d469640ef88d203ba259c4b3197d1a0625986808e071304600413382f604ca37fc5ed19f11bd622f8c968de7193462546f18066305a375c3e51979088e1118d028db712f466946ad8966329203dc4c100f518f60d28adc82bf12e40af44cd8966133211cc175047108ee0ba823a874712d41d1441b8812106a20bc409082d132e25984ca8c6f12dc31b41638972058a0adc4b902b5058625c81608c7312dc31c4635896e18d21d4c4b70c790e9e25a83a8874b12d41d343a1896a0e820bfc4b5074905c60b8817e8d431ab435046d98dd61b6236bc7170db51abe38b86ae8d7f1c0c35f443d8e2610f235ec71d0dad1ad638e86bc890b1c94242469d8e4a1a72351c6a30d6919ce37f86728ddf1c5437746618e2a198226dc6f309b51bbe37784da8dbb1bd426d46db8de2136a242c6db09091b5e36e8484887b1b5c21e46d98db210f267bc61d027633da262c4b3098934ee080815d8972057269cc45f098f12cc263441f88ca12b420f4d37827e34d608281688c7712dc31d4bf989722fe2663c4bb198d342e23a8d0a98930a046244cad82fa32b261fc40b187d0cd60138334986b05ec61a4c3b84fe30ea057c4c1015d30762608c1c95cb05f4572437d82f20df260dc17b1835302e25f8c0a981f12f460745a582fa16921a1c3290685038620880e0830f05dc0c3419b82f2066a0cec179033907560bd81d489ab12ec26a44d38976134a268c4bb09a1133e25d84ce833305e40cc419782f2065a0cac1790329109620584248843102c2104389865a0e2219fc329067d0d061948340876312f41d844d78976135a1abc32b06ad076e0bd81da83af05ec0eb41d982f607621d9c4bd07650ebe25e83ae876b12f41da43b7897a0eda325c4bf0c95190e25f86428c8f12fc323424782fa091a124c17d049109160be8244848305f4120424382fa090a5f6c17d17d9301e0848c0682db13040b641678982059a0b4c4c102d105ae260816a8c8b12fc3224649897e192268ac46b1a2933d617d8cf49a67024c0458d31804231a4081812a99bb12ac66e416f898205ba5fac4c117e90d3e1a784529a5f0f4c2b58be49a5b056c24083a29a570d341f3837a9a53004407c4d2781fe020e22f84b3023e33140414d2588be2fdc335c66b0dd9348e2a4860a996712fc1808cb29a4312bc0aa80f701e2347e04580209a3b12f41a684529a3718cc30c865f0c5a15242ea86109a331a7c34140ef825a04c40778cec992313046484d1785f604441334d15897612a41f784d08d831bac36043f389760fca35bc6b70d79344e0828bfc899312cc2644d11897203f40ae46b98e261ae2455c05911551c8e39284b70e4618da687c61d096e0b7c2f686369927324c686c42d0856300a685c5f50502184a684c41108a5337625d8cdc8a4b130418085248833102420c448d891a114a36fc5f10c1d1996198835e8007000c36f866498e312e4638458182f61602683c0fd02392fce25c82eb17e530de25f8c36997b0d3465e46d38dd61b4a337c6ad0cdd341613b88f88d871c943614d03846208bc4564d0180a6015c47f455d82f6157267cc2e919f107e602c81f88ba7)) (q (ReplayFast.packedGroup 6 0x2f72766c463094e32c23e7c32d09e20cac27583eb1d991f063e087cf0b121f2a67dccfb19393b4e14385f10ca2095a768c629092d372614384751b913b3e30e8619105d3b362cf83ae9d97167c1db4bff89e2138c5ff4ec98b1a16444364adb8936144231ecadb0c7a2e240d58ae69d8f0ca4195847306f1377e6ef8c149d8b0b9431b815d887605720e5c54b0395020e02980829777077c0f48bba9d6f39bc0fb4bfb88e60ca4195854d17f5213e2fe8eb69087213c1de83cf1085213e42783c310812f762348bdc9d870ca4195806b08e60dd2760c3ed065a0cac6f04dfb86520cac6fd4ebf88ce3af625784209d77119c2104eb988ea103419585f51d6f04242294eb5850e3272759c835066220da758c857109a0cc44314eaf815a0e1c1d84e7f8c9a365a2acce7f0af615643214c0187ca300220ec4a708410a4e20e834285230a4c24182908a8f14f42a34e8b89563a2a756c479090631c2003c005000e030a753c1d503ae001c7534eab82fa05ec15641ef810207ba753c4df030d2a6e7538a9a9d5302040ea4ea783be2a82752c521032d1e8e3d287a319d93a8e09d8d109d3f152c32f41c38a16070c0168186837b06f474f4e758702186473a4ea1814a2a52746ce8d12f9293e1728a4e9d3f1484021819a9d3b01240ca4e9b8086066274cc043032925064a0894705ce26a24a0c2ed05d22502696c5ed1a593a5e24f8dd09d2b066400a84f89d27126c6e84e9185d60b7c4b74e8f8612099a746c2dd14c9378e22b8de29d1711bc269425788ea184a12ac25708760952744c47108ea01da743c46f198d3a162c886389d070d241e183a29d0316341e4817e9cff155c2bd4e7d8b320d4c1d74e7b8a0a14343054e7988ba0f0c2634e7788ba13326ecc61d1bb139d61e485891ce618d42158437098e1b9c1d04e738e561cb43648caf074210a42634e7181ea12bc23484210846144c049809701160d040358d3102550f6622e83d90a2139be04081da86df00bc284836f06812f7607a842095b706b40d381b315b521661e2885910920f4c420485987b20f3c42943c590ca211c1e28858978b00cc570428f851e2d625dcc1cf16b12e5e5e281df03c62e9c0fa8bdc8abf157c0eb4b8d971a078c0ef8b96971b2ee40f48b8c926b129c23184d290ff21fc1ea83dd126921fe44183d310fd30d60a58c349cdb0ba42884e6b80720082734c17f1ccf11dc2634e658c8e19242fd8cb6987f153461f4e63893a131a730c49d07a6131a72fc0b7016a008201dc0370076108272ec4eb09e2168272dc4af196137b66f684c89cb312bc0aa4dc1893e1274516447d88fa15b46e0447d945a15bc4e1443d8d0e1b2434284b9014a0d2421e847d0745339e7148bf5027e03dc0878ce702d536e61c08589072636e431a4c35986a05aa2e7c2430ba2173c3224e5787fa15341bd4e55889e043c1d88387004130f62328c3c9ca7080c12d4e51895e387a5aac1fd040e2d52727c2031689393632a82f90641392e17486d09c9300c401a84208da316441a483810da20ea25f6c2ab17da0a92690c1431a413066714816d02d6043c60c4ce599ca1922723c4af17ea38a409f8445021e05ac210807d006a00820fac03303e9391630d862c9c8701f405e4c79827e02bc7148c7902d5384e1ed8e129c830f942cd85c483931bc40e44e3f88be132271ec2bd064138ee03680d69c7304fc25881549c6f0f242884e3585e20c82719c61d0a2138c60a5816a9bbf111422783789a77377c69d40b186aa02c41d84b9383d22e4a1bbc06d06ed38be64c8d389c5b17b466f4d1f8126347a67cc14719f138ae08586a49c53042c5fa4e27827e0552712c3bd1c470e040bf4d45821e35121fac4a907e932ee2c88b0a8caf195c0b484d30887110c2228cba82d3122c24482f902d2135617c864487f711ac1fd84d687eb0fd426a4e218ad6186c317438982820e2424b4df19be2058a70fc145057a055270ec2db039e2f1270dc5730c5d0dde2a683fd06ed386616f82eb12ad2efe0ef81e903ce2efa694c0051a51385e01b8e158a2a30aa655c0fd19563442709c0550105147e31d8c87098d147628f851d08a5384624d841a8d9f0f443674e0f8936115c3914e0d87a61442391c5ed0a231c8c26341f58a2207d46154e0b898212fc1864e0981fe0472703ccc50991381619884188abb32bc26342a98552306c15241ef83de1572701c1d309f1380601880f88d371a6c3974dff8562055261fc34d07ca0dea259c2d1020212cc189433b867603dc61f4dfd84f617d46f347238e461b82455c98f00a622aa6fdc4710a920dca6fccc610d0537de003807299a309ec66846bf88b21afa6facc610c5937ce042802093b30f644ec4df19ade0e926f7c61d05c618da6f6cc750dc137ae01783449bd30cb424b4de78cb632226eac2ed1ba937961a480a70749378e24d84c69bc3166c1d74ddf99322fda6eec51b196d376e28d850709f137661718d6c9baf0b9c6eac0a302c1158e65b86428113158c04481d89ba70b840af4bf38d321a5c344872917e5374609d82e50c3a324a6e7c5111b9b00cc6154dcb8a1a155c27c4dc98ca21b7a6c4c0a51b1205fa6e3c54f0c253716052815a9b8712c424b4d85827636126e0c56b13712b760298adc9b7f152c3064dbd829202d40b34dbb86ae114a696c1011a59) (q (ReplayFast.packedGroup 6 0x3e5e65786891f2b38fc23d8d109f27117c07e82eb0bda37b4756847b1805346e64484711a3536b66d6872c9f2309d408f46dd8bae176436e4f8f85da3a127c6c6c301820294681c16102be10e46814f8b81fa05827c4c45f1ea13b361de8ecc9f0f126c5134f1987ce3c627c2c2d502c114d624e85351ba53e0e6eb89e49bd310346f44f81893e18ba7bfc3dd09993df67a88a129ef7127c6214f798c36127c7a88c130c5d337630d856d19b93dce114822f131d32fe1ed8055197d36267b983cb1b113dde0528f759b123dce21c83a49cfb0b846384dd38276374a733c68701821b243708e670745335e25e8e7d19ad3dc632186450b0e0b14734815f08f6120426386e702fd1c861e5849d098e1b8406086c30e41335e27c862519ad3dbe23d84c69edb17f417b86488e430e0405287209ed7056c6c4847b0d863da63708d389cd31a1c06086c90dc239a26f0c38307c237826e9c0a31ba53d9e1c186ea9ecb0fb46f04edb88fe3b6a070c23d01c13d4e1e18f531cf13356225810719a9361e2c48d8719793cbe24e8f2e8bef17dc3224293828a3aaa01cc03905253c3e51786b714810d0e28b8342995732ac683847b1e1d36361a48e770dc21b0c6c64f639b6e1aa27b0c10105a205827afc0c118bd3d7655f8c269eb705f40bd82a48d971b2c345815a9e0b0ef40548e229c030b746384cdd856e18ba638c49f18e10e361e7838c8e0f03f4080891c8ddf1bbc383433d867a1092111c2231e0a3804450462b871a33743154da78776369a19bc33717b93d662518ca09eaf087c10e88be9eab0f7c2684f53999a1b927a8c49f09913d3e10e88bc9e9b0ff42e34d27877a349a527c2eb149d3d2e1988a069e933bf40104f03814a0e0478142fd8bfa0bf46d84e7197ba0ca47384509869a0f9c2844e1b894a0ae470d4f47856a31aa781c1611ade3c0a1e0c3c1182112e60528381094a12e409d82cb0c36057c217868308661af27a2c5871b613c0e1e083a29d9b10dc65e433386560cca231c4631c921072217c4b9070202941e08f0302b610bc35e868299bb0cbc2ea8ecc9747077c5d14c258c32186c53246538ca63372099cc2502653d0e0808c469e830e043484f23894a3c8a79fc08b01261c5a350c61b094a1a8279ec21f14853c1e1df80a91e0d3b4627a84f1065a3b4279dc32d070e31a2765c4eb065613c41968eca9e730c3418f4e9b9d3604c279bc03f01713bfe13582630bf2091a141c0f517ba0a0c094806f005e3bfa06ec0dd048d330e0ca8197009a19a220ec4631986350420e439586d600ac1a04391872211dc1ca4f35814a0e8a78bc2f719a50436131826b021a091a0e6c1c71e2e07326e2c0fd1b893cce2fe86489e6314342878424890b12e42424f2f87020ef42c88e730c753cb61de8e629b470af4179c65505e60c82056c0ad1b453cae32a83228e1714543854f15895e309c78a4f298182375a2a0c59b0a812e565e081e71729390625784969acf12f41a6870c8a831bac7208491070a15046b34f27879e0f5445a46a19e460adc0e786a09e47186c7914f258aee13e2469cf2111a51a8635082969e470adc70d4f2185c23a8a1c9c57307253c7e30e83d50a21036e09f80db17e93c760598c1c81b705ac03e80da903b33644f8481b903620740104f1b8c32144278cc34d1d5d2f262b98bc8882f0f3c1988417098d3c5e021819c9af7318435a84a50ae635ea78ac67508493b962348ee486a30d442844f13839e0a5a788c49d1c7d3c3e6628e3e9e1b120c0af4f0b81fa33da784c2b518893c1e2c68e229e0b088c114898e9e070e04052815b1ade0e8a700c2310456263a55fc0f101ee0082159c2b50566270a55dce0102a916b655d85ad157d3c06195840d08a50e2600b841107113bfe5ee84691a823b92698c4451a613bf608180e09df705f40bc82689df311242078ef7848e09a277ac2d9059a255a284c37b06ea14241a24ee9895e11a47744ef3807e3bc601480748d23102425086bc89b71a4426d4eef8b1218ec6718e22890b04ec242427d821201a413e81308efb1df43bf80209ddb1e443c980209dd7041c030812a9dd32f7477285131c920d02773c46f095603542684ee581ea2baa235c46b07c6134271dc3fd1c753b8e1f584d1088211141d88e058926059a087c4a11c09036e08780db00413a560bc8e949c43129471046cf88b21b3a0e5c28503953a461698e90994b17b46524dd78202375a67dc4bf19f50a4e28982929dc318646404edf810a0752375c4bf0dd53b7608286a4984712ac611441d88c610722fdc61905b2324a2fbc5fb0bee32dc64f86468e1b102c3864edb87860d241d047158702129438a4ed98296059a76ac105026232446764d9b87023a0a67dc40d065611d42f8845297ab0ad47104bc9979207845ea445b88be116c42d447d86522f7427a84eb09c6178c23a8ed508fa36ac6cd8cfb025a154422886109dab0af476a8ed78cb60c9276aced5012a1ebc3cc822710053b56271800d09d600540348c07033a071404a8c2a8f9b3b543e688550ade21aa67dc4750cb633ea23eced703ba0ca45ee87db0ff6201c15b861b1db2201c251865b18ba200c3ff809708fa115c3f5862f07a615762ae871e9db30a1c0a883249daf02543d74ed59daa15ac2b987ca9dab214c2b687bc9b730efc6dc4bdd895e) (ReplayFast.packedGroup 6 0x41460e813f191e04ac14c803f00523cda087cc5d1fee11bc0828c1d014234dc16287df100215143e9810f01c63274095828901a61e5c1178738a05f17d4134410f877217b46ca87270e5614cc364810f0fde3bbc2c487e9074a34541a487e4821f0f7c1f187e9021e1f92100cbdd1fee0e64100502d8be235ca26bc46d0cba135a815c5f10c9e35d276ac28708ea3b52814c2d71e5d409e772860304013f1e2558fc71fe9346668c8f12a00704ec638451b89ba146c2f1860a9a6300c47234ced893a0ef4801405d88ea022c0498d3100ba33b46348103193934c66988130a04b0b8c2c8861d07510dee238837aa0470eac2d1502182fa05e41314f0385b203f478145bf9ff616fa79acc411d3e1842283c5f5050211d4685860f0a0e3cd2150cd3718e60a847d58496a03f01bc60a4d7f99f620fa083c1071afd407600980190179406e4b382b512ad40664ad833112c1405e2078246935b0ad44fe48d9820a307244ec221116510f621e8162844f089c4d6822d1139089e112822711b1021e04380bc872712941c9484f897e213a3c1c13f0f0a1e0c0a14725820e1c9280ac109020a0c0a151c58b0b222772099c145054604ca063c0c7023d2e862558c20972319647454141977e2e840f18b90825b11a407a8e5117ba31dc2578129025a382c01781409b5f16546d74df186920f1c0528df0a0273f2c2838dc8a02316dc7fd425f84be330a6b4c591014e35a431a500f8d86321465e84370c69036e13d85f504cd00c601880daa01b117c66f4f558212099a254c4a91ea9402e13c8cdaa0130bc418f4f959f2a1c7a803c7270d3e3c4a802c45d079e3c8c609cc131cc539f609d8e7c95672acc6618bb29e27186c15b8f12a00716441c08e731d0936de2158db68ddf1bbc2ed43a7886e0e9a800c61918d93ffe32c8c66809f013c0cc4ffd88da319a7fdc6f30c3e39fa7f7c49f08be3d8c7f74c39851230e27fcc64f1d153fde2378d3c9feb0c1469b4ff3820e018460a4c6d84e631b2686cd0d1d8a1b827a9c45d06923d4a6d4c3bd1cc636a4370463f8be21922130c63f0b4507c620a81f1064d097e12f82609c9f3fcc7278b0a9fe7081c1028afc9fe312540b74fef84e633c2704c2731c113fb6054810102c133862308ce09fd711cc199802100c20dd27f4c6e1190a37621c7c6b5071d36d608281311daa034c0a3c14702cd122e1f5848a872b04b46da812884033b945ee851301ea12bc2348129072a08027f3c0f51ca13bbe1df8eee851f2dcc1478b5e9b0f004400b80bc97b70efc6c34ba7820a32e25cdcbb3034e06940d08bdb15ea2e6c5d34fe593de06344ce45cd8b9a090a1c7c331071d3f8e59981df16993f861e58f8c9fbf0c145fa4f37819e01f403880211e6e051c77e4fdd898204fc6f44fdb8d8632146b542a785b2186431c82a71a21335613c8cf2828312540a08cd49fb334dc713831518993b3664286c30b223b3431a4fd788ea183a7eacebb0bc52e6e0168188967b2e6c0d38b84966b04fc0b54b25967a2c9420a8b349fa719a46dd47058bda096a2b0c56103ad1c0624e83d509950e8638087050d8632bc26584cd08ee10a41d04da9896a12746d44ee38816103c2f14d9f87aa367c6eb4ce7827e0bc471582bd1c3e339c55d4d6b874a05fc21b8d6a891702cc771848709160ec47bbc44f02cd362613c8cee8d970f2c7bb86e11b121b2a7e8c16102be10e421d848109060e9c67183a89a530f2c7dd8e690c871b847b741278c46190a023c0470096114c09384671a513f3e6d68ca49f9b0a141924fcb850e095a678c2c719e13f261ff8d549f8f11b432784d29f8b17c43268da49f8704ec165815e9f670b647d94fb9821215162fa82811df514ee2a2853b196d343609d861d1a1a13327d9cc8501823ee2530ca650b1229827b7c16102be10b47b74f778d8603047bb4e698d0e39a4364842907491b2e26584cd08ee1b2a7c6c49f09953dd605280c10d863e3416286490b0e3dd27b8c3cb1adf3e343708d6e9de7127c66e4e1188ae3842087c459021d3bae0678ef29b0311cc77547a3894236021b1c46106c517ee24f85fa80d301a43d1443d878e10f2368c3bb0da1392e2f68e4a9a43024c6904e55821639526c7c4b71b1d31f67ad8c7c97ab12945ea4e6788ba0f6c0528e669e6b17342f14f0d85da3c32762c13b190a030430e8ec49e1b03047868fb29adf02941e58f71099a11ec23b842902be35bc79a46cb885a1b2a786c0a31e19362623d84ca8d970294365817e8c9702941e58f7109960b14370864b01821b0c2c38d889f830d1c1d34fbf98ea3ec2733c3491ccd3ef629f86109f770f2c7c64fb982be058424184349f6f0f6c73b4f718796132c7c686e09beb02a47b847138796029422e86ad06921b8473386c30e251a9e6238313090637d43534fb58a96184a0aec0c1190a18e431d848302b93ece64280c105da10d46ea4fb18dc2132a7d7cdd71932132a19ece15067a30aa7d6c6190c5d3e8e1768fa29f57104420782449f5319342f886df0c163e9e2a5828a9f4b193461b4f8581523e127d1c6191d0a3544396842d1f2b32bc7a84d519aa23a12259c45f04e612ca6a8c72d0152354233cc6790cf603043728f949f43321c7424f9f8dce0e8a7cec2750dfd3e460298f909f370f7456e4f9985da162c75686390e5a)))) (q (q (ReplayFast.packedGroup 6 0xa6e0958d99011e151410e8219113a26547e28a10811f15140478a15043a0a6a2a2c08f01e6106c09580f501c6041465c8a4114460a6c22b849b0796131c37185331c2217541438c1500de268c10d8a4b0cb61524306447f82561f7c3f18d9911650a6e095880b10123664461408f81e604ac07a8105183a028414d808f079611fc2a28a0c88ff03cc04783cb083604ac07a8d37058a336476e847f0b5a286c70789e68b5b34dc76e8cd901e6023c09580f5058a04141438c1500de11fc12e85d288ff11fc30e89e30bda16b22e9c3cb0ba610ac7d084c68ba70f2c28884570432266a2d6c3cb0b2235a431d84791ce5023e14d841b020a023c39c87df0fca0a1c677408f883604ac04787e71b3222d2047c29b011e04ac0828cef1b320a1c3f1408f853616b424d845701e634dc16288b319b23b7445788b10bda187479785110772023a14dc0f30836174c1dc83bd07960a6c2d6845709361064047c08f1d861cf220cca170e71023e2d6812b01c6041460e80a11a6e0b146cc88b70b22023c19784190d9a1b0c64286390c760e9e23f83a68ba703cc0828c1d014208742a285ad825603d43fd87f71b3222ea2a2cde30dc216447ed40f38256019c3f987ef1b3222e42e980f300ce16b451c812b01ea28c424d84571a6e0b142a240f380ce04ac3f987ef1b3222e407a8a310936115c20d8a1901c60ee41ea8a251a9a023e07680f3011e3faa2d6c0670fe604ac3f78d9911721c8c69b441b8256019c69b841b0fe61fbc6cc88b90b5a28e4391c2f90ba7087450545ad80ce106c09587f30fde366445c83db01ea28c424d845d1a6e0b1451b86190a2217b44f5821d05ea282a2a2ccd91dba27ac4fd85ed1c6511a62f885d2883704ac07a825d01c6041460e80a11a6e0b1473c86e10d3a1b0c6428e83090211fc20d8edd197211a47428a4c88d33a147878a05013a3c4c4e2441b820a3074050812b01ea097473c86e10d863a0c23f834907860e946cd86e318c214cc642845d1a6e0b1426084690836202c4038d951d721f5a20dc45d025603d412e8e790dc614cc6308105183a028437086c31b360d241e183a51d0611fc234835901c616b42a285d5083626b451f45ad820a307469b82c5025611741e180f504ba028473c86e10d863a0c23f86e30a6631846cd8349074a11a46428c730b5a293439189f28b5b31cc0958d37058a16b46cc8e85142a2a7610e88c28b5b20246ca87d28a8b04ac0798047020a307469b83050a8a366423a82810bea301c3078611007e3a7c03a4469825603d412e80e300ce041460e8d1319f611a44d685d50b5a407450bc0970fd116b60828cfb025636642d649ad883618b44d68a0c8b5b161c2c68abd08ea0e262f8838888d3161c4028a3f0b1a11d42f88e11149217541c4c64d1ff6182a14dc3bd0796285c04b88b484bb126c234412b80ce041460e8475025600fc7218105183a11d4067812a8137090c27785d10711019e0238d37058a041460e813f020e02d4033863304ba0a6c3ff87fd13de31a42f68a450c32350c393872918c21a5c2d68305141e026c5148e1b137e02640108efd046e327413782891fca09522d6c105008e0a6c60e80b5020e1ffc3fe8c691d690a6e12e80670c66041460e80b31a6e0b1414d8c9d04de0a1c14483050b5a026c54e85ed13ca085c4c84a9d9b822a744f288b3132a284c504818d0c32350c1ea87290a221a5c67f4a9d843a180610b88968b5b1f7c150c2170f2d0a6e23a829b04ba019c0828c1d016a041c26085e50bda3c043e98c68853703d40338105183a02d40838d37058a0a6c63487f708ae337c402429b8ff6115c66f88068137041460e80b5020e34dc09f84c109620e0c71c82a10536026c7a44469893e28fa156c4af01ea11a47ec425d820a15140828c1d016a041c2608c491d7231a2033c067055a11cc0828c1d0b5a02d40838cb9101231a462b406784ba0ab42398105183a16b405a8107142a1f7c634812b00ce17c401084111a390976156834d08e6041460e85ad016a041c69b813f09822a746348c4d0256019c037802108223bf4229825f04ba17c430089a313ea323e0c68b46953b0ab42398105101232cc6478a9d187e33ae10f8800953b1f4c0bc8a9c991f1f4c0bc847300de2a763cb85f1031a2a7468e42ad820a307405985ad1a6e0ab4404873905f208743ef45ad820a33ec40542ad820a307405a810718d2043e0828c1d08ea327409582891dd5011e7fc8047021e2932100cc1d002a006c05e410f808e3fdc1dc8e8b0956041460e80a11a6e0b1432c8805100e29240878a21040228dc2c48349074a1b2439586390c7618742f68a0318e627ca100cff708de33ac0828c1d020e02d46348c9d02560a24778410f9a2a11ac5168a3707021624777817f0bda1b244f9872b18e618e430e8a02808f12ac6108ff91d16011c404810f0fee3b943018200808f041460e84c1008e31246038eb9007e01f46344047808e0ab214dc13f098210347ee829b1da10ab60828c1d08de04c401f8ff701a6313462e807d18d2088e39e8803046a1f8a023cc5d1fee3fe4745846f020a307409f84c10c0218241448f0119d63f1c8118e9d191e03cc092822300fa31a4023848f1f560ab40f785ad157b3d5c50845ad8b5a16ac2d78abc84470afc570863d04462652647cd3708de) (q (ReplayFast.packedGroup 6 0x163453e42a98af23c9213ac34906621c520c4c5ed1e35060e7a8842b1a8504c622f8e2c81df041478e406385520764277824480731eac4c7824b031a00e40c18b4300c6194403182e9131e196c10d89e080c7263c01c824b0f56060c6474039931e00e416282f905e203bc031827511f103be47e89d501fe3e7434b87291b2a270a031c2f9138a0b144c7818d007217b468787290d2e096c07f88f88073263c125810500720a1c23a8eb50cb604c40318e9901de0d146cc817703110d164c784e3030e06260c681a9171503be4c78baf034e06845e78189173d00e60828c9109820a1c23a803909ba13a427584ed0be63b5407784110bc614743084039820a092c143847502623a646778ba71d6a270c4c7803903860d142a84039820a092c143847502623a640318cef174e3ad44e1898f15c200e41a2c4e309ca36d426b84fb07b20d144ef4039820a0a1c5d38eb5007219744e283d9820a33bc2f682e90c321abc3e287cb07b21ee2357c10519de17b46cc86190f861f1c3db83d9893e0f6201cc287020a33bc75a8fcb0c1a17bc01c8bdd0bc51a8e1748f2e8d1f1cac3648da68c8b17d413f86448d1b3b7c14746778bda40a233ac43318f519ce0808bf30e0919b61988ca28c8b11b432c8fb48c030f34300464388ce2baa30acc5d1369180616c85448bbb0efc2b586190ba73eb42c4855ba01e1c622a2c5890a8a02947e845318a62156c5d089d68b5f11b466345318a62156e62e853b843e26d2298cd7d138114be2b58be880cf0294033451388da322c1fc85491912129c306844d0a2514662308cca8a2f0c0479943c7814a0f1c1a480fd0d8e338201dc03b1c29144e1b9837b0a2637aa287c6631fa5143661682688a17042413482ef185914160848e9a8a0302947338fbb0c8513f62f985370c2513662f985ef09b113ee27d8bab03422e6227dc1a903462e1a26cc5c71b9617121cecda51b7e152c2f98e1703990e5e07f8f9c86bb091c133434593b227821a1c06b19de3fcc09481031cd50d0624e8d9e867b005400f81151e010cd617b826a864f119c30942b38be211c429d861283cb06b45d641c185ce3fb20dfc5f10c7e377432241b98be23fec12b41b788be06d607f8f90830b05b40b58451092a13520c1c1971d3a065427580051831048e1ea8adc81930acc4d9407f998a382201bce7b0b0500060f18000806b11b42684017806a0e5c03f40018372005c5a58123169e07a45988183037e2b5400080c8802f048c00b81e91662077413781b715c2061401b802d0a162c9c56a8ddf16a206d408c88f4836f06dc0dcc1eb169906de0f48b3102462d3c280801706b2067c0ee80331c2a2d5c6e6850b16a216bc26c86f70d5e03240138326824707a459881dd0de1033e0ee8bc4802f07a459881dd00662b840f58b4d02a207740f48b310066005c56a8b2700022d3c33a8343073a0cf2000c023033e07740f48b31006638545ab84ff019e1ac435986a30ce61be4336812316960464000835d16a2142c6e64123833e06dc0e08b4116a214641ae85af0a61033e01181dd03d22cc40198e1516ae13fc193835d0dfa2d4200bc1e91662159c0ee802d03862d4427e85af03d62d3470a8b570246067c0dc8b410a3214bc37b86af04062bfc067803f002e01cc772815107160d0c5938335169d048e0ee802d15c1016e020812300e1000602d800101cd05c60ee85151b9903ae5988b3903ca2cca06cc0350682309c1a240c982a22c9a012c01703ba036454d802501d605c40a9814f0192156c2c1417183c23f8a064c153019103ae0ef8a98819307740fd81511e62143c28681df164a22ec0758ad300520322075c0cb01d503260ee81511e62143c28681df164a22ec0fd809f00fa2bec06480eb966e16f459f402581b22a6c0ee8017153e2cc40f38b4d02a2054c0a78b27004a156c2c184fb0a0a14342878b5116ae2d3c0d6841502e21a3434786730d6603ac193811706b20d746b18ad481b307d400bc1dd0a2e2aa45538b5303c2077c5b38b3902a2054c0198b2900fe027c70a801716fe3c542ee8d9316b62ddc06c85c90a06105401380e90cee18542ed451783ba07ac0f481e316622a845a68a9f006605440a9809f164e01fc00b8e151e2a2d5c27f85dd1692174c2b98dcd144e145c20a8b4e8bbb0a742e882468ba72c9c78a8b570ba6364c5a745d3882a009c06c85c90bb916b60578d1e88670b640ae4431886610c460145458d161cbc34386c9014a16246b545338e4e1a0c30e843518bd10f636286831a05106e23885f504fe371a1d2c02900e5033602a83c701990a866a28452825717d423a8d0b0e12183a033c1010bda0bac21e40479a6e041460e82c50142011c033812b011e1ffc3fe8a331b3222f41508a0f19b23b7465c89ef13fe291c2f6861d0b220ea439586c904322674142901f143a0e8e1a483c7074905fe2f883a302fe0d1c2c38453091e39fa150c08f008e04ac3ff87fd1b323d3a079c5911a91023e095841b0a8a023c0798a070fca366410e88b481e7023c2a28067020a307407987df203a33bc14482a0811f023c23fc10519f503ce2a2812b01ea36640798a0d0537087445d40f3825636642a280f3053611fc29983c9117e18047e2808e8a67023c0958d990536151423f80e31bc61b8c2998e110baa17c410b8c39112d) (ReplayFast.packedGroup 6 0x2ae454b820b155d07ce16282870fe60034278801f003613ac00a88190e820f2c0f989f11ade1df45d381050b3a407c05e858d0f8907ce3f983cb058a0a1c00684f1003e006c27580150cb6152c7e28bfb102214043be8c591f9a07342d3839d03e617020b6c3cd08fa10bc14687f3001a007c00d8015086220643a083cb087a3f145fd816d104620443be82e50a0110f63f9842f051a11f41e6843110321d041e58287001a13c400f801b09d600544f885550efa2e9c08288230b3a407c2c4840716f110c614384f5003e10c2213c65b1b490f36143847d051a13d400f83cd02da109c218c1090bea0d72213c4eb002a1e6c0cd842682db006c00a810502d9109e3a087f3001a007c00d801501761df417080a51636068c58743cd879a196c143847d085e1fcc006801f00360054162849910321d041e5842708a20414644877d0a022042213c47d079a12643a0842f10320b1414384750fe6003400f801b002a33ec411861d097201d46fd83f11026109c3be813f0861109e24e8381079612d409d80a5087a1c8421386bc89730a1c60244998cb60a1c23a800d09d6005408485f51bfa334403a81990a1604ba1e6c47d08ea10bc3f9840d06561264432874910320f3442784d7097221a43c682c50a89126623e828d093212e44f8879b04661d022aacd6f0d960b942c388230a0b194431f44b9850e13c427a84eb09c604242fa8e9504d5126616287f3001a13c400f801b09d6005424c89f10e820f346b7877d174e167405e858d014e2c2a24cc28709ea007c2758015021217d40cc8ef688fb057c23e87e2890b196c14384750bea3124282850b19a110c600d8015020a36440b380d3017910be0af8c5d0fc509d62c4827484cb03f4217415f84ca1d6c218848502be12ec75c8820886312140af84990862099425c8ff91a5a21ba25cc24b08da12ec19e85f11a5a1db2242c15f08da12ec24c8431027609943f98555090a1d7419e85f119821db2242c46d090a1d941f98769046a331c3984485856a13c4271838b0702129425c87690af617745ea856b0eda1c643278ac1090912e625c8731059604ec36380fb056a003400a8659054e19141ff87630ea601dc1dd8c47035e2be22aac15f0fe6155415a84bb1d720ca47458bdd1ff2196440b89f11046128c11a85dd0e823a1c409455582be1264218813b0fe6155474585ab198215d22d5c2350e7a3a1c3f545558c3604ec25a83810aaa1a443418bf88aeb193c32c886c8aab0ad41948e8b0c9e19645ee84a510c6177442e415f82be1ffa24cc15f04ca0a3424c87670a6711b4260840d095604fc633864f1da112662608eb908fe0c3c1468ff488631fcc0af878d04ca1d445c8878f002a006c006801f09763ae43be82c7061e0a3427884eb1ff21e542ce83070b122dc20afc4310ef61fcc218815f093214cc4058cfb01f6317c06086e117ee0ca45ee88608a670b2c3f9843102be126468683c907f30fe443544998c36127c24c877b059604ec649880a893333ec07d877b093e0ad430d82cb0276317c34180c10d3e318437085b1052a0a5c3178ca117ee132c2e4855503c613fc1de85db0cfe15d20afc43104ca1fcc3a88499093e057c22dce7908b6132a0afc13b05961b8406080a902bd1266132876a88630994218847f0eb5116e3b183b9079237ec3b4443184ca0a343f984f109ea10c430d8629011e1db41668fdd096233b43b244318982099414684f109ea21bc3b586291d722084687872d195e10c424c8fdc88631fcc73c884b09960ee41e583c907f23b0c47243f98fe60f0c1dc8dfb10950a9e1fc8dfa84cb1bf43f9880708b6202c16682b50c3631b43578265054e03f46a842a78c360b343c6845f0fdd09962068807051a1bf425d87f309563b4409a845b10160ad430d84b504ca0e0425285dd054e30843c742a7859a14cc21886bc84cb1034403828d0dfa12ec3f984ab1da204d4236845b10160ad419484f109d616ac15387890f160fcc210859d0f1e053413242a79e120a9c13b8589100619141f987a08d5f003400f801b002a1abc3be85e51e1516ae25187330f123c242d5827710a619143d0473388da331c39983f388da19641f9473389461ccc4cd82350f1d266e25185ab10051cce39985ab0e95116e27a86fd051a13c44038629056a1fcc7ee8499095612bc258845b10d2218c42b8fef1046135c23882c9109a3ac464686b702323d4a22dc7f30dfa13d414684f1100e18a47ee84af095612c415a861b08b6216c4288c6d1032135c238884706920cc41dd82cd0c360a343f9832909e2006c275859101e6169c0ed81fd178d1fde1fe8dfa88b70b3427a828d09e218a47ee84af0956116c30d87ef9f423d423e2c4071ab91f0e30e85890c711ede2368fff10d51bf640386fd059604ec63887090ffd1bf637e877a8d5f045c006801f0036005408a86af0f6e1df47f7878c8f6f0ad4165813b188a31c413988188e4704ec69d47158c9a36fa37ec6fd19661f5a37ec7090dfa201a384c46d0c9e319a37ecfef0ffd1be631186cd897612ac0a28de88d8f17d435745ab856a3b1409d8719054e16ac7d646c58be235d465a864d1cb905b605e816c8d670b4c71646b18982052c6f446af897611b478040eb977e03aa27dc2e91c59135e2fa84c102223c0223ec28708f90f6615e82a4868b))) (q (ReplayFast.packedGroup 6 0x38c1e284cd0dc20a7c642884d1022320441943c5857a0bc404e8c34853f1b9433d83c50a3105be105842f012e005400d87e702de1fcc1a4842f041612d47db82530962117c00f809d053e12543d98229101d1256372867b0dc203fc670849504e6102441b449581fe09cc36a85ed107d0a7e0a582bd157507b621e842f0fe60034278801b09d6138c129809d0b3a15f414f8151185607b43e081d901d507b6271800d18562da45be8b3b03da1eba23ec2f1017a38c214fc4b104a6130c70f865f1d922e0a105c015012e006c05d87f3079610bc261800d04a6082c039809d053e101c6d9847c853f0a7c0528ac500aa212c7d1884c853f1e1c3b9805515b2196c1148784841713c42178253087a12c40a28015012e006c05d87f3001a0cb420684e3013a11f4052820b1d421f0424b857d1612000414f8b0303da30ac57d447d8f1e08b43b9445b8986015c3f9874307960d642038057105a1d0c3f9801b002a02f472e8d5e88ab3f84417443d87e237ea217c0570fb5106e2568eba882f0a1c19144158ed6116c3ae876d0dc210066428ee087eb17c43268d74866b0ba409842538c4612fc196840d028a370a105c0fd014a0f2c7348f6a8337006c00a816f817a33d20b6c01b002a195417c80bd0309057e433885519da21ba0adc3f5126a3ac20a0c0970ec904566298fac81f32f040f18bd680b70c0429281111fe1015e0af87e3028205b407c805704321d4a02bc057028203140b6800d002a016c03987f302b60f2c105842f051a13c400d84eb03b605bc053819d022903e6146842f02da0504105815b00b6015c07c80c5001a005403986510fe60f2c275816f033a072c2038b7a82df0a142f884f5003e0bdc1ae41158036005405e84f109d6072c20385a1162e2c441048b2081f317c425f8f0108ce0314006801500e61fcc194801f0036094c05e81150c0e03e40538ac3159e2b4420a87fa822b13ac00a819909ea007c19a8249014e2b2c5638ac9049e08643cd4057828203140b6800d002a016c039820b0ca21fcc0ad83cb0be213ac271844502de04543098057033615442db8ad704a70154029879e833705b410585f10ca205bc08a84450c2613c4275819a80af1fcc1e584f109d6015c0cdc54b0b41015e3b180c5001a005403984eb09c615443a985b700ae2b5a08ac14102da0054105801f04f6045417c80c5030f005400d818680b7082c32885f1097e05b42388f0100b605be00f80151eda192417c811480b7082c2f884bf08e23c040a080c500b639720adc20b0be20504062816d085e057c14687f3001a13d400f801510721d9c328815b05f2135424a816f04921004238819b00e20a146e3419b88e22064194832b09d600541bc854f0f4a066c0298ae915ea094c576405b88e20ca4006832b1bce1524142805b06f110062178141018a082c2f8815f10721fcc0b6815b05f2194426a849502de20643b3800d00360054039884700aa02f405382db159905be00d8015022202f40b7415b8ca21d9c2f884bf018a003427580150f1a04ec05280fd02b61a1433d84010b0e3db440c833d08aa11c40ce8f9100e608843d281cb10c910063c6876701fa04ec052815b0d0e1b2420083a3108e37f420d886504661e92200c7670f1a03f409d8819067a0b742388df1108d0fe622b841685eb1fcc27884eb0b5216242ce840517cd082e3f9815f085e050440588070ffe0f2c24f8dd104161dec3f18cd90fad07e609d8dc483e721743fb88448283050439e4187817a2cd20a0c2f503e6202c04a8097001a138c0fc83f9050a061c0a043f98ca20c920a0c4f109c6160c146801b03b6201c3d782b7028107e62788097051a006c217816d03b60034275801507f21fdc2008f2b04f60a140ce80770eb61f9c0fc8798880317c432884bf001a13d400d84eb09c6005417c82f7062a030c19e819d08ce178c3068dbf1d12035c2db8e4e87f313c427185830be2194425f84eb0b421f347b6864905f20cf4238885908022f9217ac15f0fc507ce0b6842f02be0a343f9861d03e620e43b0874508be0bd43c2843d101e17b416f8785107218cc3f9800d002a1e0c23e8835093a38dc41d87f710860fe223ec4c1081a12c4768443d9072187408884d708e220cc1a483c317ea307416280a101e510c63708f2c85eb05b40af81f30ec210bc17a883887f3127428843cd894a219a17ac2e50276117c6388d1101821a2c370872f0fe61f0c1fc84cc83e705b439e875b0c6613ac27885a700361fcc217801503e6030c2c884f1051a006c0ed8b55161507ce2c882e305ea07cc1e2c0ff0fad0bd617a8b7083e7164414684f5003e13ac00a8249033a07cc1e28b6116ba093c5a243c590320b8c30e8ced012e204a0f9c2850fae17b481287290d2e3e743cc416d83e613d40b6847d085e1fcc19484e317ba178c6e483c50403041410043c5878a1ffc39e8f710ef50f1616e82df0f2907ce0b6847d085e057c3f9832910721d141e581f30f0a04146bf861d0bda0b7c5ee883708ae2b6a105cdad1a1d07ce41c83cb05ba35ba0b6c47d08ea057c3f9801b002a05b43a2880f1d72135c3c280bb1d4105b623e8475085e0a343f984f1081a0cac00d84eb002a0f340b681f3109e3ae42fa84d7084e02ec0ed85a7073a101c10583c507860f2c1e488de873b01bc2a78ec68417) (q (ReplayFast.packedGroup 6 0x1ffc02b846d198e05640b7815b107e40ac412415b89c613c42368cc71f9215ec3f9832909d6195c32e859d10da21bc1fd815b0b1a15ac5f0416f90ae195c41a415988da135c6638fc900ae1fcc27884eb0c6616740ac883510a620a440982f10cba16241748bde82b311b426b8c5d0a661b346118d3d101e185c41983b91c9502ee03887f3017605640b7846d1f92135c29986cd184634f430b83b9043e27c4725884882df1fcc02b80710176056431984f109d620ac63988190b4e17b41698591071618cc18784f109c6219c30c86d1108e1fdc432857b0cbe14ba0acc159012e21420acc46d1f92331c4298cc7045602543de40bb80e2015c05d86c50a6620aa05dc07110d23f2410540718fe613c4275816f00e202ec0ac81f3085e08041fa85a718e613ac00a819d07ea12741de87f7109a117426386e10d86366c0508e4e8403056421786c50402082e10f886c840310bc0a587f307020804362886d107e3b74178816b0eda028422f8e810dce3982100c3f5107e0bc432d8e3c83e705bc03880bb02b207cc3f983bd0b223b3c0b641f382de01c405d81590fe60ef424e859102be3cbc1628e310142066e7ed8fb082bf0ef424e842b086e131c3738cbc82b305643f983c910861fdc429415980ae20a40ac86c510ad056602b88290fe613c4275863302be214c3fb8841033620d42d3859102b1066e73b86e10d8632142c882d71db63a120afc63300ae20a43f984f109d616a42c4859d02b220d42c4863305ae057c7e784cb10261b8467a80a11fb5057e2618479093e057a0acc2f118e62dc41748812817701c40b780bb02b2066c3f988530792015c414858d0416397442b80a90be20bf46d88813058a08020cdc16f00e202ec0ac87f3093a0ef40cd81f2840339a47f641f383e61fcc1de849d02b2015c4168c4f1076132c37080c11cba0bf40548f6113e107ce3f983bd02b207cc105886c83e71fcc1de849d02b2066e26586e10d863c1a0acc78f0f121fcc0cd87950b1a05620cdc2010f1d05660ac87f30f121e3c25f85f104a20ef4194832b1b1a0e843c385b308e214a419e806b06f1056627884eb0f1e1fcc3c480570f02168417e820c817701c40b780570fe61fdc42181590176066c3c082530b221e520cdc7f300ae05bc03887f7108605640f982530fee082c42b884d033639da0f9c7f71052209c22e8f2d03371b8436180a91b3502ee3fb80bb03e60a7c22e8d8d0416066a14fc7f704a6082c42641f38fee07ca0acc7f71086015c3f98587017605640f9c7891b1a1e1a0acc7f702b2210422e88430fe613c4275819b0c66169a0cdc8570be2188c3268df4830f39dc21986e082b31fdc42187f30b0e1fdc0ac832917ba12740c386e10d86369c3f341879a723e343b541598b52056436186e11e5a378c22e81f282b3161c78240bb9052209c22e8da70d8610c2038c16f00ae1fcc39e80710176029c0ac8587030e1b2c3c041878b0e1fcc1e581870be219346b982c51a521e243c98e230dce3f820c3c5870fe60f2c36587890f261e5430c816c82b30f2c0ac8793105e094c105886e82b3061c0ac878104a61e520acc49f0796066c1298857053e35bc17388231bfa213422e871302b21c8214fc3cb107e0b546b742538be21934093419b879620c42f8864d1eea1b8422a41878796082c30c83cb0f1216440b6c49d070239cc80786350dc210ac26340bb8336130c2028015003602ec3f9873d0796015c27884e30af605b40c385f10c46029c58f82530f1e214c24e864a84a70f2c1288d6f0d960b147a242518f1215ac3c9418789c613c42bd84c3080a005400d80bb0fe60f2c0c382510cbe34bc59180a50f1d066e2618405002a006c05d87f30e7a0f2c02b84f109d605b4627859d033602943c4878f041b1e54100c1ed0f25066e1e58ec9164105b627184f10af620a44178781105a02942b58b1e80e305bc038820d02d901c60b78071107a05bc100816d00e21fcc4378855033619dc410425190de197c17a886a840305b4038873d189e0fd44358235107905b60388057105d01c626180570fe60ca4006832b002a05b42028201105220b422d81ed104e20c4238837506e611fc2a78070840305b426184050fe61cf41e5820d0d8a197c5bd418790a6197c17a885682db05b43f980570e7a061c1fa849f0796132c3708201106a094c41f42018fe6015c39e816d030e127c1e583f509961b840cd86e50cf63214194832b04a2080420a845f053e208c07f82730246338408f87a7109a01442a5847106f10a7e1e5849f09961b84129c6191d99094642b8ee11025061e10e882482db083402b8cd9040205b4406875f106217b480682c5030d083600d801508f9082e054859105da39a47e841ed893a39d20b7c16f012e1cf20b7c16f002a025c00d81ed01761fcc1e584c3001a007c27580a7152a2c1c75c819d15fa082c228820d0efa06343b78289073a2c042038251084e3f141858b04841b1fcc21780a7002a025c00d80bb09d613c410682530b4e32ec411420d87960b9c6b7420b8fe607b40538015012e006c05d84eb152a3ae40ce8afd09e233ec2d38b0b0b1a0f2c2c8820d0f2a21b4280843d109907b621780970036005408280bd1db105be3ad87f3079610bc194801f08be082c0f684b104a63f7430b816f08ce32c420d84d71866) (ReplayFast.packedGroup 6 0xd46169845f06260d4463643839fd22fba065c45f190209cc07f87290e5a19ec657811f019613321b7c2ed0b1605721a8c4791ec50cd62a5849484d701ac26b41af8c32127c22f871b1ea2337c37086e30bce17ac6428c610c723eb427f85530ddd06b62c48619094a15ac1c0900f0d761c6431541ab85ca1f0a077cce7057a0bc47ad40878096111c24b83ad010d035e07d8149005a30c2058ca151216283c509833513c901de1e78e76805302cc1f6802907da02cc0d58f1d089e09ac24881a30162124c7558111035e166c0b5830507061394009859501de01dc0d680950b0501de1b9807701ad06ae05983ed034606f40d580b1005300a406b41bd8b3606ba0d5c1af035602cc2458f1d088a113c088810504d6121c1bf8493070605ac3fe817702f206f471d828b06a203ec3cb435182ee16d40d08796837b161c40482c509ca360c0a884210fd21f9422e849d079e398c28f86e30bda0e3c40a41ab8166068c1f680d7005202c40d581af81660fb41d986db09263dda058c0b30042395470280b08357054427b84e50b2a0fb405980d70582054c04b8f1d166a160c2228451062e0c542e3836f1faa183a0d4c09300d611cc6998e7106a1068e19683d08343068c0d581bd035206845d741a3973e06bc0d18adf037a2e2a2a3c1ab173e06bc56f41ab835606a45784545972a07845d1453386560cb41d78056896b0cac196805707da0ebc2c0808907610fee25083fa87a30cac1358056872312d47a0426b87da0ec206dc47519a204246248c2d01b5098e1e883310721075e0008b5283ab27144d98d2d1291070e01681c31c2a18320c5c1d703aa137c0c5403b807632c20ddc5330376098c2c2826a8a6717d430686130b0a111406d426b8bea33f4135452f97762e3c0f18b9c8a4714740f18b2c8a4314845d281df178514860f18b92837706ec614451d965e07a4595451387a6321c731412d99e604b205ac0b5181d0a9615287110555142e28588a107a6227a285c3dd07aa26ba281c3dd0ab904360868cd283130f4c0c440f3814e03ca280c4ff0df5136616f8e2c89af11cc69544b98dc21c02256cc85195e060a253c13b05961a04189449988e217c43268d22892b196c6df84d90c25123e14285470c1911fe771860a88fb119c229435d85b60b844aa410d8c3e188c2fe810d1eda148c0cc801102260d72231c61f0c42327c672445b87a6304c7104191832209aa22ac5d51b7d112e09d8e0084f3361c2d2407584f20c8a004c00900e910f60848d8888630b2416789e2885f0b2450042b3897e3ee475c861f0c42123c25f8109050211d468582b30372151c28e812a884f0b245e9441b8822405a206c61d059a0c4c6378db70d510eae207840d1bb509861d585b904c110562de857a880f102c7204405802a006c05c43fb88b233a21fccfb30dc10fa678686e0879b113432083ae875b12f422383ad092d0f2651f833114410f1e1f48d54878b118465f4123893a048a1d1c6590a250e861788e3c830b0be40c2439d857a40221bcc5f120250dce32d8fcc86bf12741fc420b8822082a19ec49d07990c9e1c28dae85fb3b2c02b42f58f9e015a153cec100ad0a7e10e8213136909466f38d1a832740840c9424988be32aa106c40d1da1082e2258ef88413117c683420180da395a0f9c4a708c507c616c8a4e83cb18d467183a2809b382c0ce804d0cc5076e2f9852104ad06ce26e84e90be614f40d8c3270bc506b632d8c82834f04ec6e981a585c234620b7ca4108b20cc435f835f01c614ac6ce89a282b7056c0d081a71751056e5da81ad170d056628181f0829305240ac81b1035e2b9a0acc14915c606cc5d64149834606940d38aee81f703ec0d081a3167903ee07d81a903c903ee5c281b11711030e43f888112720f5c49940bd9dbe05ac0a481d481770bc40598e3080e3164416b863a80af015c05d877a80af015c3f18c5d00e1015e0388057018602f43848830817b030c03880bd0fe603ec2d48159101503ee25d8eb90652003400a8575186e1db443683f3054e191442b884d0f4e01dc1dd827700b20f1c3a783ff0e3a3ac457b40c380e2030c3db8071017a1fcc30c82d90d8e03ec6a840c385b201c405e86c701f61fcc30080c30e9a18646a840c389e218cc27585a90b3a1fcc2c4807108da2ffc663809502b502f6038846d00ae1fcc006801f0036005405e880d0186206c0ac882305b2162441086190c721c9c63086010e82025466387b31c36204a0acc07109e213ac2f8864f0b42049a061c0c30df2208a061c3f310260a9c40886591f921d041a48f031d161d7205ec01509d6067400d80bb01860b44187807108da12ec02b87f309e213d400f80a9017a092418181db16322c3c58a824f031a082458d879d163a0a242d385f1067902f63f980a905a20c3c03886f9002a13ac0ce801b0176030c27885a706162c741028b0e80e301c43ff40bb80e21ffc05e80bb02b208d42558c211005056623684d700ae1fcc3a187410e9a40ac3a7815917421d2a0acc1590e8e0274115873482b315ac25285ed0c3236e205ec0bb017a31740ac415b8f9a2df20accba100ae1fcc27884eb09c61d14412883b107a1b34311883f0b3a162411689b5013a20d42bd856b16f902f6038883900e2015c41582f1029602ec00d8015017a05aa05dc0710176))))) (q (q (q (ReplayFast.packedGroup 6 0x284220dc64f069207e41d28659022e0374255865d02520ac44ac8a09001e00d423583b9142215ac11689b5057e309450a85d314150e96251844c83f311b43278129022e0d5c32c80dd0cba22cc32e80dd0692284450a83a5095207e21d2c65d01ba07921ccc979045a22321abcd15001d0d2632e80dd1425066608481988417156438c414d9a6e05347dc8304807f236401f81051a6e0c140ccc281033105360828403021e36f463440dd8d02035609484ab01aa00d2021c5f502123ee4624828100863cec0a68e8f083603720ccc5f50c22114c7718199041509d623785f50b1a3bfc20d850e8087010c105872481bb125c2e880dc80270e645ee400f801e00541d2400f874a003c0028013007e0dda0f9c659125906ae09d81aa82530d242738c2318ba12ac09482b10b12193c01a83b907d607cc5098a0906ae2854503827514150d5e540861906ad156e498892f124e24a40d6855a8b1316bc273456394ca2974315900f14bd0d5e5408a2706ae29da2adc931125e249c492892b04ea24a2273cc5d025219645088c5d025222721f9c42f0e3232146b64265984a29d44be8a6514fa129409d82648727237446a8641085d0d5e2c4855b085d07e6612858b0e1e18e4396868903f225dc6c28a5e83f327dc0fc8958854308b443d40a592620a8443d8931123e18740524349825219641a2cc5d1421045644688dd11b6231445d8ccf0946045217ac63f0689019e50689f713ca281c50584590276019a0f2c2bf045a26d2052c8ef124a24a417a80a50876079217ac91f11de04ec4778925125216246f8416f82de3a3452941f1845a22ca0b7c1f102dd0a8648f82e511dd05be748896a82530d5c61182a10956158c32c864f08da0bd45258809006a288c66383b907d628bc51c84a50ad60e041a4812912360e4c6a38968825304a40b74393949628bc3348a05057e08ac4e24357854219643278a4b046a230a150c5630cb20ac423682a1057e0d5c69e8cc707d60e4c11589bb07e626e21c9c46d1a7a0ee41f58cc70c3227045158a351c360e0438f86c1072510be2b5866486af196415082bf06ae08d411588a486af22fc11489c08543087c21740b5816a0a82043c04b010e0d5c27384e90c5104a677280f50c0604a2217c5630cb211b430c8681184634f466383eb143e28ac51a842f0b551a0632c8f568cff07741614647843a23022b1c21f0cb229220f9c15103e511362528a2688830f4c46a42418882113473d40df81be09021d8c4670bbe182a0a3c10b028d0cb6195832d0761003e0078df6879b0ebc1e683530ac515860ee81d8805b00b4385454d98161584323449384a6124a23ec40b08f9146e274851a836706cc30642a189820a821bbcd45183906c63068d970be2187c0d8419989ba06620e4c91504e627ba036c06d06ee15340e445078a0e013a03dc47100f519de33b80a30152235a33bc88d014e25da339c221148519a65ea8df9195119962528fac8a4725d42b5897a8a3b25cc687896c8723148c0ef851c835718741c8872703550efe02a84610d7219ec1df466380022d9a095c1db0255197e1748d948adf197c2b6856f14e5197e541857314e1195e7a58a088c9334b4501464585de0c6a320c719190a325a31fc58b0b2229e2315ca6114bd0aae31282aa8bf31ca434b86fe877f359428c41ad877e06b211fc5f9047e345a06dc65b01b517fe32d831c832317fc0c8440f8302103a303c0570166068c17e45dd83ba077c6e78b328b7f0c0c5e94385870a1a1a155ce03055505b61de816c87e712942ee42eb85d619ca0acc64d0b7d009e013815881df3b7407742af8c460aba1d1c3f307450de63288378864f0f9419345978b2e164c2cd805709f10eee1dd8c1082ff12fc0bf4605956a2aca1a1c329068506e632681b88b7f14cc2df44698c9a11a22cac19f1735143e25d8d150952143a1c2c6c90b71074e2ca81d3070918062c885a68b730e042dc45c38b0e170a1d6c32b065a0eb22fbcd2d13fd176e02b83ed0a6514fe23385e10a7e182a2dec4670bc23ef2103c2071f6516e61dd8d5a8b4315242d044338296130421945b780a609dc08f45b58b3639fa219c5f50865169e1de85a71c49097e2fa84670816097c13345b38bea119c13f8f3480533abc01445ab8b221a3c742425f84da09fc12f45a78dce132a1d8c3b100ad16960a380288b4301ac1fe837a8b3b0f3c332455d8aba27ba2a7c54908e230021d3c27f1b7d01c616b859100e20e9c74244338a9e33d2103c207086516362fa8f54809f013c134435184e60d422a1c52906c5013e2298669009d103e26e854303990abe17f814b055d040e140805708ea19342f884bf0a9218143798469081e090400881031b7516167e082008af703fc709457598c63d42277c4e909dd0ace1598d968acb32dc6cb455d84e226722acc42d1ebd13be27785a08aab36f405b80208aa32aac229454f810e114a1c2c3850ac91426239806b0a1113f66298dd880eb0bdc03a44d78be239ec2ac44958bda1a8a231c4630bed07962c481e4892715846cb448785ee0c8a242c3dd1f5d10ae76286e11efe10b42158cf688a30b3415a81ae888f04ec1728c7088430a042fa8fd681b7342c2a5828708ea13f406d43d18aa614021dbcc871f1906860d080fa81b7121406d43ad876e015a1c7c2871dad) (q (ReplayFast.packedGroup 6 0xc61b5809d0582070c10d845f054200c426c816f11cd00c609f82f90ca205a40aa8803100200c2150c45f093e3e6c1cb88c3116e17b416f82a084370a1c10d8916872f0be432883208387127c142827b0296070c143814b124208cc43c436b812a3174143827b029609bc10d89f107460dac4f88917093e0e5c4b8839911a10e8e4c58a9314da24ec47282dd0cf206da1cbc44b12c90d3e6c0814285770f541a7414b98ba052a0cbc1971d4a330c26e85f308fd052e0a5827b05760a14627899d12c629144f7826f074a291a1b5c2190436238a175c9f10466233215dc2eb02970e8435284451c560bc476e81450576180c0a58c7d09122aec07783291cb5052e3528cd905e20aec27a809902950bae13d828504de0dac175839712da269c07e809d14aa020c04a88cc81071274041439785d60dac1428c4f074625144c683970d3219f40db809511250e8e04e809506e3117c1d18f93093a2a2a175c36b05d60a1c48e42eb86d6313c175828711e50bae142826f050e23dc175893c86d7313c1f183df012a0a14137895508be3d44370849f06e20dac44c8f0d13510dae22f8f510dc203040298059119e231c176836f1f4605747c589f11196161c1b543df812a0f8c627828504de117c04e83df12823d4471686e111463ca44a343df87e60ec41ef43f3893e3e4c1b8805311850f8e14383e3120d0fbe78684b887c70a1c14288ed11ea0a1c627826f074a246a041c3d501050f7e4c1812311290f5e176888a85d7063417541b588be375c60481b487630e5c174869b1b290e9608085f9199d0e8e18388e91bda23321ccc05306e10e4e20282fc86e3117c07e866b1c7d0dae0508c0c825f238452a8485150d00266168ae5001204ba1b4c5d5010d0d5e2c38e248023255c4aa812912d100260088008869f0f744bf4349949631d44f84335936237b44e24309857617fa183c4c90dc203046eb8f0d14b50bd651b8f6714410a96461836f117d0a861e98e3284eb13ac278859f0a65093e2c5851e8337029c0cd41d187ba11020e6cb6316be093c5a341cb8be60d3a0e1c8b11402264c7cd89e2800b36fc2a581cd0a2a30ac0e18005033a072a0a5cf5b0296042c6a281d10549099645888c31bb222fa0cdc3cb0b22066a113c34d044e3582128c5491e9900a61f68251089e042c0144251816632442d2422788e21232031c0630549082e2bc8eb682db16440b641b38a7a06ca0d4c0970351069622481a483a7189c0e941f98bde0ec20f9c1110865040e29b810283cb0e8c12841bb84f606ea0d6c49d0c0106ae142833483533b0c0d441a5887e11fa086c2f70219066624e85a681af067c06b416f82462a220a6c0db0cb60c3420b41299a9e343a092c197034104860878fac822b115c45d410f8e3212b438f410797ee22ea06ecca1041601ba06ac5d500dd02fe0bd8df30e05029662d8ef2810f127c2ba406f893e01ba039c64d0abe124a022c13b008901be7ca8e4480cf15cc252863080c3127c2818ef2808b0b84789404382760694790403f80022e0201ac55f0a9900ae16c888880273ff4094865d01ba0354009802b1dce308c255864f03e600d41f5855a8057193c00981e5204e07947fb846f00260374255865d025212ec158802b0cb200fc2018045008628545048a1312b228442178719190a01ca022c403027e041c106814c807f196401581e51fee11bc00980dd0956197409484bb056201bc030846b06e20da401f8199142a28240b78045184a0fcc508404594c62a0c53f8a7b035625ea015c1e51fee004c06e865d057e196401583e31422019c15f89b50ade0ee40228959141209845038a0d06621e8c3938a1500e7333c4f2406783f226d2022c151021d00ae06e865d057e26d4009865903ca3fdc094840300de089a009c0d501ba19740098e871215004e06a865d01ba004c7fc890a8027019c01580131fed00ae0338d15095611b4094802b010e055c06a80dd0cba07cc0d680731aee02940228c1e80cf021c0ab80dd0cba04a40f28ff707de0f7c08a80bf01da048450a8067116504860908125061209d205fc65d022a037432c808703ca3fdc1ef8a1102ae31240b783070cee168c05f82f516390456158865d01ba196404381e514220afc4da8261022a07e2130c151189104562b68157045a04520fcc22d11b5079606a80dd0cba242a0d6c65d01aa03740f982bf054226d2043c1290cba037406a81ad0cb228440f289590cba34dc1828ff707de12ac69b88d904c2041409f865d07be11b432c80dd097617d417a80870aa1079632e80dd0cb204a406a81ad057e26d40238398835b0d5c47740d581aa193c0d681f90692037432e82b1089a0e4c22684ab0cba0d2432c846d0252079401581ad01fa07e406e82b1074a12942b583d706d6309431787190e3e19f4132846b083a038c28c8a0684cb30940ab82651d8a158a1b5c1e508da07e408b84ab02520afc01a815106d6358a1d2c1f901ba197450441e5835a07e432c834901ba197415883a511662824508856b03ca309450a862f0e323b144fb41ad81ba1974459864f03590dae1b58ebc835b106c0fc834901ba1974158844d035a25d4291897d0cca1c6464284a31bb225ba251c0dd0cba079422641ad8cba0d24255812903f2045c06e800f08d6285450481ad1415113632e865901ba) (ReplayFast.packedGroup 6 0x3c6463440f981f207840f58bca82570d9c1b68452822b07840eb40ed967e077c5ac40c383ce07ac59c4089914a27147868948810b02140448c1b092d00ee378803a810717d4084812b0a1a1082029c1a11d32151a018c09518ba00c41608ed70106014c0618cd912c9030e11080ec811f32647c5405380a6023c16080311dae19ca047c8bd00a7020c08a88c100a6117c047812f013a18cc0a180c308563b1424e86e1150e3edc6fe8a84825f020c1778031061202741f78a8707d22fba047c11503122932029c1151182020c047812f013a014c6e8814280a712740298cd5126d050e1f78a68825f020c04e900b07de24da047c1151182020c160812f029224f466a809d1522115c047412f8106313c805893c822b04540c482c1006206d4097809d1dae127c6e8814307de299a097c2c100623b5c09741b581060b040188644822b06240da849f022a38fc37080c111a6070e6e888b0836b020c17780310612127c08a8e3f054a1b8208ac083058200c408a8ed7013a21d466a88bb08ae22fc1328513116d045604182ef00620c2404e900b110e220c43f81148313020c160814980620bdc082c651063903b60418cd91111030e26486e11e1a023e545853514dd020e62e808313de020c160803101863b5c4f881b5011e296c46680ed123a06241c18a5081db0b040188ed713e2162c04e8a55103e208404c8edd11b2041462c821b01da057c2aa8a56811f020c160803101863b5c4f8809d036a023c16080311dae08844f8408f919e232430c858b011e21dc22f8e610dc2321431c82c50635030e04180c3036a2964466896d013a29541f78a5a8187020c06189ee81f7038c1df40c3810606d41608031018603ec0a48ed713e1052624f845f09921b8464286190442326c44540fb8292186424f89f1072603ec4aa814387ba045630c83b7193503ee1608031111621dc39f809919361cb465784c5118e3fcc0a18c77013a22ec46483d31bc5030e04181b513e9020e16080311dae020c33988bc81070b0401880831dae027407d845f018606d452681150bda117c17481c305e2370410541158bda239447082e90b1612741e9851e8107030c041896681f7030c07d809d058200c476b81cb022a06242f6891904370b040188ed7027e027404c8d3511b20ab462c82c500a603b4105842908ae218442f8a8f144e397c5ed8a8c8417082c5368f1f150d082e1ee824e822b17b444288e511c20ba42c582ad093a0f4c08a851e8397030c0da8a4c81f7030c04181b5058200c44c688f30f22224c3c9809908ea3b5c4c583dd039614743968caf1bc603ec4c341cb8bda3f9c04e898700a6115c10540c38186117c27d81ca8417162c174851e839706d416080311dae230c097c2211495030e16080311dae030c097808f0442245a097c08f10e9030e06181b5058204ba0a5c21b18ed04be01881ca81f731dc07a814b04360e52061c12f01860b042f6900d058a070a061c083058200c40978ed7058200c40618fe701f6082c178831a8417088447840fb895e3f9c438873101dd030e30c849f01860b0404e80fb03130bc40e140fb857603ec110898481f718642f6849f08ae39b2061c8bb08ae02742f680fb1dba030c73640fb81f62244706888e82930b040188ed6825f06d404182c100620c6c1788968810704bc04181b5013a0dc422f8232825f020c0da8f931185020e0c48157036a0b04018812f061a17fc04186491499020e24f815702923744041412f8312082c48c809d036a0b040188fe71dae014c097830707aa115c7df8a90841706240da820b013a246c1f7890e841702747f3823308ae289c105870084673d44105cf290dc1070e018831a8313055c0da82c10062070c4608f3910ea027416080311fce3b5c18f88bb058a115c0c488be838706d432d88c110ea055c16080310386072e186831a83873f9c04e88bb08ae22fc1738189893e230c0c488b6836b00c432882c10649052e04e828282932804242895681f70ba41eb402d8c1a052401680fa826311c40e54083890a292a029c49d1f0d00c604a828500a6027466c828718ba00c44d08a450386086446640318062014c160865b06420b1462e82871c9a3364041899d132223d409889a28107014c01882c118ba393404e8cd9050e020c4f782870106052c523408384de020c0a58219115d052e1d8821910e9020e48d89f501fe230c0418a2e80a7025462e8285050e09ec029814b013a23d449f899d08be06d444b8535132d06d64d2889b068226aa091c4df0302082a029c09504de052c13d828718ba08cc460805311e626244b68123013a2602029c707036a04ec170891900a63444342867b023e117c52241b5924629ac0da8a50846700c4160814b0466086444442338432196c19082c518ba22f414388b1027631c443a421b81ea0cec1a740318582052c13d8287050a00c410d809d012a26844c988f5132231744ce849f08be142c26383970dc2321468789a2843700c40a58095050a26841428c5d133a09ec143828511ea086c4c8844b127d086e22f8f510dc203044d289431bae226a018c095006231745228095006209ec1758287013a025401881c3923223040918a2c82df19440b4403186d60b040188c5d04f605bc4f78c5d072e0ec4523416f98ba0a1c48a403184f600c44f88233115d))) (q (ReplayFast.packedGroup 6 0x382407186e10d861a5413980ff007202b44a482a71c4e06f4244808b05261ed2045c093011638e40e585ad1a8a0ddc63c8cf917fa02841628237139e2744693843704b102b60e5802d136a270c7f78039015a254c3e589d30f8e0bfc63c40ad805a14ea03cc02d136a09cc07f81cb08be26f425780ad027e05540718079023902b64a4802d136a09cc07f81cb08be0b4433c8249023e008c4e18f5118e21b8409c8137018203a47b08671007a1ea43d68660811309542f4823a80f319ec37281ec8083270c73e81ca805b00b401c80410f5625243d782f91a61010601c802d022e252409f8cb902de042c55d402d936200b40e589b30896270a01cc00f138900b60078c4f1389003e020802d137a00e40078cd511f1003e01c8041001e00b44de863311f226c47f381d48073072c22f8039001e18cc03c40418072003c31981cb0082117c03cc9c301123d42020c9b511f202bc01689bd095e072c77280f50baa270c2fd8c55026a37fa01cc00f1292072c4e1849f1ba226cc01c802d137a12bc0e581451c3e26d416c89c308ce108c2ea8dff0e3500ee2ea85b28073003c4a487ab02a2025c01689bd01ea00e401d81cb1f26010424e89cb0f7a3cfa020c03900821ebc79f4041839600b44de80f50072054401d845f0c660cd201dc44f001e00b44de81cb11d61d5c3aa8d210226010447d8097120212746f68fbf08ba0ee41e988ff120a15241bd403982a200b44de80f511f202bc056803900f200b44de80f501c612bc0e5845f1f2603f41248ead1f2e19e408d826f0e5a014431c8587075a34844d88467007602d44da8d05131e063c0e240b583963b5c05d40af801e2522056c00f05da252201cc00f02fa05ec3b8803905b20b9416280ae80f3003c03c82c5015a05f40bd877105b20b94057c9b507b21ed2056c0a1005a26f407880f7001e072c17680ae80f3028401689bd01e203dc07a81cb007201e43ab80ad120606b404b890080f301e401689bd01ee03c4050800f039602be3b980ad12a206b404b894e80f3072c22f80a11f16030437081ec807300b44de80f501c6003c0e587550ee23e4c33c82090f6209bc2fa8efa801f00b44de81cb001e02bc4e186190072117c7a886e1190a02d403c8f1d19222fd402b8abf058a3a143df40798396003c4e1803908be04fc088807902d60b1471689b080f3055c0b28078816b072c01c845f1386186409f802d137a12bc0aa82b1010e17542338422801f003c01cc1570071003e09f802d137a12bc0c88cd9001e0af472882f101de2fb400d8c1b0d61003e4d9819119b21ebc3d581cb08be045c30e81df114e0b8c1c1881d016a272400780550cb62b6205ac02d137a102c232833b040a1b846428e850c6e18e44e685e50b0e0d3405a4205839607b67a889c283bf072c22f82df1c5a270a0cac29f115106464e1802d137a119c4da81cb08be12bc20586191ea21b846428ee1032a17542f08087019222943d787ab13620bec0888f7304fe064431281f2832b072c01689bd136a18cc26181950b66075e10b898e832b072c22f8f510dc2321477089b080f325243d787ab18f100e60eb88f8805b01e447c802d007231cc0ca4079808e00e60ef8948805b01e40ef89490396115c24d84c90dc23214687802d136a0b3430e81cb08ae126c26486e1190a26c40888039183a02cc74289ba80f3072c22b849b09921b8464286c303be00b44da894d027e07b447e8079138e04440b380a100e22744059803883db077c023894c83bf00b44da81cb08ae126c26481b3840e1b820cac1cb005a26d44d8807988ae126c26486e1190a1a5416985ed034218ea01cc02d053e2292016c02d136e00e403c843d19b2072c22b849b0c661324044c0890dc101e601c85f504f6379c47c81cb00f202ee7cc89c080f3014c01cc9c3136200e43708c850cbd00e65fb81ca806f11c41fe865b0a9209442e28557006d00b603c80390396126c01684c50dc232146528221114d01e602981cb093600b4262836f0dc1014e66c89488073072c24d802d098a1b8464289c30072336413d8cdb192e37644a640399386072c24d802d098a1b846428039192e32944a540398396376465289c7012e02ec4e581ed1399001609f8c950cb60a14002402d86b227040ef802d0cb6072c24d803906e60a146df82b1064617544e182c5021e310a01cc98f00f200e44398d0115b100e64558ad8805b08144e0865b005a0af471a8948805b270432d8949027e3254057820b005a0a1418a898f007206544e382e30b2900b632d802d000b06cc002402d931e06540298c290059082e09f8c950cb60c841b982c5138618640148039012e27342d589ca840b270410281cb093637444d942058cb6270c15e83211dae0dcc177826f131e0e944d841df938218cc0eb8157029b0e3c15e814c839726fc30a81cb03be26fc4e1846d174208142d78d3d0a620fac16c8619054618e439586c9043e276c6d389dc83bf25240ef8205914a26fc2558c21046a27020efc9bf0a62270c0e586190b5e122c02b82d703be351c69f41df8f7616ac3df41cb839627120ebc0471291072e38489be836b127c15a84a6834303fc13982050e09062624f8f1a81e70f2c16b819b08f211dc07984371ad1052619d83330e1902ae0578d2080c702ac0314143850e0172097cff31b56) (q (ReplayFast.packedGroup 6 0x22c48b80971456127471f86e1189e292c1a48a4903f60bbc2b982ed16dd022e0068089142201e445f880102850226108800300f2025445f407981120c3c524849f0116292c03c8a3d1fce245c1f48e3e8117313c044ca11018a3d5a03cca11189e292c22b8a4907d23d42029ca1f066e28aa01cc21100ad007e00f8a1300722924029828904622682034c0971459014e006880500b900e64028e71007229144028053035200e45228053012e288451683c9079e0cfc5ba4057857e000a029c25d147e0ee41fe83f707da378c5108a2d146e1b8c19886b5077500e61ff8ff6804f0254001401f801a20140a1401b81fa09cc0638f60802b0adc037400d801a1f8c00a821f1005003600a8039012e13c427180310afe000c00d81d9001a03e432882fd01a209d2006c4f10062006c0ec80150072025c271857f0006015c25e8329001a13d400f82bd029e054c0a88c2b048e1f341068fd51d7e0e445c6865117d617245f1802700f21fea00ac057078e02240348053002a00e40d180a1054e181c04b808b10721e1441a82ed067a0f3c7178f8a811700e404b82a700ae12f400684f109c600c400184b50b0630ac07582bd029e054c106408980d2014c00a805700720a9c30383ed09e2138c434883f0f2a00c400184b510de010c4188097057a215c2c183cf179101a600a8039054e181c0348767029a20e2034c053002a015c01c82a70c0e0fb425e8329012e01a475c8bdd029a0c2c40788351d660f3c5ec82e70f0901a601c809700a6005402b83ed09e2138c0a08761079e00c4001865b0b061dac2b98be480a7005401c85db0b0e0a9c30387f71066211c3c3884d05da212c30c86390e5a05347cb8762802b00e42ed8587054e181c3fb8329002a211c3c3884d011219d43b18bdd10890056187805700720a9c30387f7097a0ca404580150eda1e5475c809717ba0b541858eb116d90056045830f00720b5c00a80690bb6161c1538607012e014a034c30f0116015c01c82d7002a11742ed8587054e181c25e833d079e061c28f87510bda3ae43bf405386521d943c48bdd0cea289a00ac4b700ae00e42ed8587054e181c1f684bd0652007c00d84eb002a1d9c3c68eb917ba025c04f881900a60674185885b10a204041d48409066211643968bb117b21b640c6835b00d22bca045c039034602842ed8587054e181c230808b05ae024c3c68f8b0d161cbc31c809f8c32219a049c03905ae176c2c382a70c0e003400f801b002a022404b8789067a13243708c850c721864776408b8072068c05082a70c0e21a43ca809705aa3e2c42b80c1067a0f3c7b440398e7a00e410e87e28113117c16c8f971d5a1cb431c85870a660eb41dc80a107f2133203cc3310fd500e6018800d003600e404f4041822a198a01cc4b10652010402b839f007101060188057097a13c4195801b09c600542c1857d0962378432d8041017204fc1d0820c80c7115c0304053903217b4434404180ae0bf41f0832c8073088c0188003042608543a5401780022d9c2ee8b4c801f0af471582f100c638c2001c9c30396000c00b80471292014c4d8800f138a1eac3d7804d136a0b4415880390baa3b944de8041191900e60e5849f0006005c00789c50f561ebc02989b1009a26d4023894902020ac401c804184e2263c7e28040809b17c423a82bd050e372476983790ca2173477181cd037e076c02640538006003c4e2801700ea014c16140758ca201d201cc2d10d4d005e00b800300720c3c161403991f2003c4e28017136a194401c827b090d00e64e189b3001e27140e589b10896252465c82f9030a037c3464017802e000c15e89b5001e27144a483f50081005e01c8017186e23e400182bd136a0ac40e584b31361005e00182bd136a19340204003800626f403c8017114a1eac7384003800623e404480171149022601c808b0f560222045c41309c613c4006832900ae025c15387cd0afa14243de8b7706621ee2044c14300ba26d414481d6802f005c0238078805b195403a4017800623e44a480390396031401680890116005c4de8bf70dc203046eb89b0802f12fc20584af17ba26cc0a28623002d022e0e5828d011626f477289c30192175424f80dc81170b2c0e58723136102260168039039626d4627865100f20a1c18f82c50f561ebc4a489b1136604b439189bc80f3000c47c402d807200b410e89b4805b0bdc13d81048007003c4e2802d189e00b40018053936a3e94020c21f138100b60168041136500b6001802d00a626d2016c9b3005a000c0e589c3200600e46598948807b1ba47a8402d859226ca001c02d007a26c404589b1005a26d416789c30396117c7a8802d00f205144d889b50dca19ec70480e302aa12bc4de80ff04e6047c370869501820a34044894917f23d840498139000501e601689b1007a01e4045c9c3136a072c7f7819480f300b401e8039136a087c14f83f5115900f64d8802d136a072c22f80ff04e601e45fb8d250dc21b9406086950cf638244e18fef01160b445fc8f61027202b40448003807a000a044c17302ea095201ec21f0f91000e01e80e500461a5407f80030d26080c044825a815b072c01689b513863fbc03c808b012700b401c89b303962fdc4da86e1018203fc31185b51f0a26ea045c1cb005a26d44e18fef00f2117c5fb86e50cf6) (ReplayFast.packedGroup 6 0x36c0074011801a004c4b182bd12ae00c44b3801119aa00b405a8961001e018c44440118026258c476845f001a0bdc15e89570062259c1588f790ada003c32a8035177100364b389550562004c4b1800d11da00444ac835112d209cc01b8f890cfe1bb43558313058a08ac816864d00e900460098963001a00944b3849f11da117c0084025804a00dc04b82131111019e10e8888801b00344ac803700ce08a4444406780ce00364aa8967001a25a4063801312c6127c15882bd1dca255c70c85d5021e3912063c01312c6259c24f896108ae004615e8010801b2554005800c80cf256403380c712d1019e0338966818f025c012406780ce255201bc9550026258c158803112b2015c4b38957093e3fbc476803712ba019c4b480c70dc61bb463086ab1c8a175400989631fde23b423a85f119e209bc307864d00a5031e00989630016031c4b08e71066e22247db895a818f004c5fb896280cf004c4b1849f05623b84635872d0baa32bc7728bf712c100de018895912ce25541c58037004a1b842008968804b004c4b1895d093a255400582b1004a00c44ac805712ce255c7f788ed006e1b8c6308e451c42175403a85f10c9a11d430580ed1fae166c0814037804e004c4b187011111009601b82bd004900de1088958804b255c4b3861b0116004c4b1895d093a0ac42f8807306ba073c0d386e303521754033871f0da6031c4b083fb12b600dc01240c78be21954005853f0bbe04042cb80c7062a06c20d4c08b12ba004c4b184991b92256c47683cf1a71069e30d85730026258c24f800b05621a7c35a8c61052e0a440338481046e1754075849908ce256c80c838c82a7284c4ac890b088e27da015c8c3005622ca06cc0d903d607845e140d997a2078c5de409b8052025c66c82bd001613040a881530272026c67c4095812e002c2578151027233e404a81a719b21734121842509c203620d3c151001604e404a81a38cfe009a0cec0130392283a091ccad185a1082002c1dd000900de0ee8036810b077404240038246000a0cac40f000500c6018800280e70774039403583ba00d2036c1dd00d9064e0e98002822b0454001419183ba06ea0c5c1dd0315063e0ee8ea8830f077414f40f981f2000a099c1dd026506160ee8c2e830307746e6417d83ba329a0bdc1dd185105de0ee8ea682eb07742c0417383ba3b7a0b7c1dd1855026604c800281230244001416b8aee000a0a7c18100050276277809c829b0e1c06b408388ea04241408c4904fa33bc041414b8062000c061c0c316ce07a4599414388ba2432026c04d05c6376423d9006809b13f466e400d801a01320a0c00d1a6104e600685ac815700340554135801a052a097c00d1cbd02fe00680be825b00341e64125801a399208fc00d06ed04760068564822b00341554113801a06aa082c00d091d0406006846281f3003415440f7801a06e207ac00d1a8903be0068f5c81db00341c4405d801a0172075c00d08d103a6006901081cb003468f40df801a335a06ec00d0a81035e0068abe81a3003438b40c9801a391a063c00d0de502f60068cb68177003427c4021801a008205cc6b504c502d614380ad801a002c02e409f802627fc4ab8a031212278c1738c70813b38a46398245055d0256714829919f1024e0188ea90cb600c40768002811b0af401880bc803b17c42fa83048017002c3ef801d011a1f640498809012a1ddc09d85fb1009025604687d901262024166801d008e1d6422f809f007a2012049c08d0fb2007404a80930eed025604687d919d600740bb84ed100a02b40da875904de19347e28fb9024a1e5a049c093008e1f4c3ac8fef1009023604a88090072023204ac0b50eee02e4001809d0fd2007404a83ef0e7102e600e8805016a1ddc16c810f0c32386c1148418816b201400e817b02fa0abc02388090eb2186422f8f510dc232146408c730fa502be04e8002815b0b2c00e90031009027e023875902f205f413782730fa6044481740938bfa05e40be8301022209b2046c623052500763fe817b02ee004c00c84ab08da13cc27284d109a60e6c20a401983ee03ac001400b89e60234049831909ca00c40bb8179001615f42dd81c701ae1e5a005c00d09e6007404680930632002c00c84e509ee0c5c0c98031000605ec0bb817d0a5e2e34290824d0fa5024e0188177000605ec076408d8062000c279817b02ee139404680eb012e160a046c0310006084c39c408b8062000c044c215001d01e60468002801f003c52180530689003e00780759422014e7ab80438422009a007c05300ea00c4021896519b204fc007800d0086259403a880118f2010c4b28075103a280416d80311492000c17c8a4b1b2a1c9c6308f23012e28aa021ca49122e00c400180790086280203aca4900ea259440e891708be022432884fb1495022648b88bf00ea259440e845f1ea21b9433d81b7133e0a1424f803100060e745008129002a292c2ea84430dbd01d603c8a01117e00c400181a71491014e04588bf008e25940448a4b00a601d44f84053808e259403c8a0102760b746c58d3b018228f437087011f6e014a045c801011639c451e408b801a2924023896500f2280430d813b0062000c400840908ae025c51590051b52287c51a8287025d022603c8a011d2e292203cc079117e022450880310006)))) (q (q (ReplayFast.packedGroup 6 0xb202ec0610dc20174031c01d001a081c10880571409018624f801d001a0ac45fb806118aa37442ea8ee5007227f2030c06117ee002c520821d1ce2230a030c01d001a3d44216849f08ea012c187800b0562017409d861b18be1a0c060869f18c216c414a8e4500ea08dc2ea80ea80bb01347e28052809b084402b82171325012e00e82d5001900fe30d813b05962fdc37080c10d3a00b67e181fd052d00760ab8005003a0c3c0a885f10016032417f867f004e00fa00ec157000a011c025891b00722424166801d056200b438d404b803a3e243718c610096025454e404b85623dec016c5d508ce00960a88aea803b2934023891900720ac41a8845f003a1274264838b061e280c166821f043a009403a802911810076023804b003a0444016404b82ae001200ec069145a00e4260830f001601345fa8c1d003a11f402580d70cfe0242026c4af08be011c2608ebb187a00b4460832f144217d41ed8fb700aa11f43728347199900fe257846709823aec21180af013201e46a0811f01ea359c6c381488023119c01882ad0022022c04d803f009a084c460404d8136117c66c800b093e03b445782db01ee17b41d88e3300ba225a01fc031006b084c458401199b200c44848919120e0044007804d12360be432880351c390046018809b042621d2002c00d0022011c0628063007e242c48480311232036c43a8061001e001411288f4807f00fc03780db8136022a037c03f00c6011c0628a0d13ee126c0378097005228245058f2d077a0e0437086e30d8631840898a151966036c60e80a10b7205fc2388a0681b727dc15884451f52175406d41138c3a3b3206dce45142501be4fb8097001e0ac403740b3812e2822037ca0908b6284a01fc063008e031415880b3007e33644fb88b3142a284c03785d5023219341d380a58432265201fc0db0166018c02380c5014a00fc4598a15142627dc07f82b100de19fc2ea8129140e126408941298baa2fdc372867b0d7201541ed8363078a14a4137860d0c9a0466110800e8227003c05ec45b015e282201fc047018a018c06d80a50166002c01880f7140a0be432885f10a0a023426a8443007e146c73d80bc81ef00c407688c305f219440468e1c81db084c01840db8166018c4fe8a41141a0be43288cd9011a173c14740b380c6036c4fe8a0d19b2097405989ec81b7018c02380c50562036c0528cd913ee22cc5fb86e1190a03b45098f7900de175c2ec8def05c622cc2fa81110fba1f842f58bf70dc2321430e86390aa61b5c37b84370dca1ae46ec8e8500ea140450583d50cda281c29684710a920f9455b8d1c81db33640c340db8936018c02380c5056202cc4fb803117ee280c3718e2d18c20b147d6808d000102ce02380c50251029609f82b113ca278c01889f31ef201bc05280010baa003c04681730cb60c5467e816680c702cc06d806301da03dc081c21d115d03de15880f681db036c03181028167036c0318047018a03b4059810393da27f47f78a3e81670ac405980f784e610c464640b3861e0ac44fa89e30592087c10b8c8d00ea264413780b313e503b6187800b0c663f7c085813881b7018c02380c51226011c4838909058e126c1878047056204a4646891b04de09c447a821f00ea2464059c64d08aa01ba031c0b300c6011c06280c705360b241588bf7191a1b941378277043a08447ab86b9112e02bc46088b700de17546df8c3b0c9a22d479388c30d6e0cc40c481191a95031e10e8874818b115c22f89128167018c04ec21d1161018e0888cb3183a3c740508063140a27ec0d68067812e27e2031c11117ea0b1465980470562018c3fa87f9122629040d78a3e80c7044460e80a117ea0b1478e8cb304960ac422b806314722fdc37082170d86268c526809700de28bc2ea85b91876288a031c45717ee025c012c61d0dc2321431b85e70bd618e434e82b119923a140ff858f027a28dc51287ed0fe20a447bc82390ae2136a008c00d0022015c10882bd00c6285417f85f11b6235cc326800f03e20bfc0124063857a011c3198013016101761dc8112805b0ac448c835113e50096718817501660272008cc73001b002c00680250502004402e8888802300444ac82290022256402b802d12d23bd4012801312c6259c00682b108ea0a0401388890e3608d42ea822f00ea305c2a5893e805b015c0168027111100b60128011001a03140168075001317f425f810900163f1423a828101ee19346d08593084232241d58009009d00b6008823512b10096008895900ce00444ac805312ce00444ac801312c623b422f800d0562009402b895700de175401689690c9a00de1d38217127d00b6009896311da117c4b3801112b20ac402b895700de3de427f861b0b523e2437286b90dc631843708c85001a17d424f87790eea3bd4228840d201a18e42eb826f04ee10dc2f5855303ca355c280859d12b500964b3801112b2004c4b188ed1f121b8c630800d0cfe3e944b486191c3600b2008c967001a004c4b18031057a255c00889690bea09ec012804d001e379c4ad9005005b025c4ae4025801a004c4b1802504f617d4476845f057a255c0188967093e222403084c9002a003c37285d51bce196c35c867b12b63104306805507b6150c4b0402592ce00340098963057a255c0188cd5016a2584444845700c2) (q (ReplayFast.packedGroup 6 0x20e326800516d501d6187901b0b7d018e4b3807500c628da016c02d07aa28b2031c59b0016013c1298a211406117403e88c100c60f8429a8a2c80c716d4248864d0b36056403183ae80fb16d4248864d0b360fb47b2815900c709040314075807628b410e8097118100ee1c083bd05aa02a401d81611ede10e47cf406f9ea2060c2168d5280db11742ce40099f4a0022035c4bd044d01a67378018809305e4024406782d6064a031c12d024901867ad811480bb0e147c540578b32015a02dc2b9015d015e1a985390a4d012603e80490041001e68980068077030437086870d923cb42148d2680731934080403582b6034c31e4025898204fc005840b067603bc20380f50b9604c407c4013893e0b64090401180d611d41f3834d04d63c641ba8609068500160098005007209bc01a805b122a11d4008803b12c601844f78a0f004a01d46d08a4700ba22f411480570bed00d600980050022283c01c80610aba152c01a4061800a004c02d826112290176002801300b6245401c826f015900e600280130076258c0088a0f056200e44ff82cb027601747a189ee80bb00140098011141e3d3c02e800f000a004c02d89150502042423a800b04fa39c46778c071892267451d8a1d00a2038c29586cf003901760028013007227fc02d89150076258c0088a0f0562002452382cb18a100263268fc50be212fc23a800b056604241408d0b084200242c98e710756141a02dc01100b600140098211141d016e00980050022045c02e819d141e00ec4b182b100ae016a02ec005002600ec4b18011141e0ac401c89ff19523114165813b0d061a2c13782770d3e3184397899d148a186c14b8005002600e44ff8011141e291430d803b12c60b2c79e81ff0a9618e4523864d1b420e9c23385d51eb228ea01cc013000a004401c8a0e80b731144ff404f8dd612442da404d8c9a166c28b403b800a004c0088a0f00763d3a01fc147027100ee01d8035004e00441fa867e807700ec0098005148e00445078047122a0ac46398a45200227ba01dc011034500d6007802580260014008821f141d004601880890cb6001400982bd13fe00444b182e1004900460028013057a27fc008803119b2023470e89ee804b2dcc008c08b000a004c00889630062009410988bc804b001400982bd13fe04ec1628031148a1a8400ec0971451004601880050026084c04d88bc801b30dc7c14005804a00d4008801d002600ec01f800d000a13042058467008e12bc05881f305f6044414e825e807f00d400e8a13093e0094459803f0d5a1c0471f8bf7140e28244858337141900fe00e80350076285401283e9116500ee00e8035142617c400e8035004a22cc01f800d0022188c24f864b141616d4007822d00ad009601a801d0022284c01d8a15093e015c1588025141a2fdc3718c611f5a15cc0594025806a0074509803b142a186400582b11ce2119c485845f010e1754012403b8022007401a805702fa00ec01f800d0b6a3e941298a0b13ca161c05481c11cd20f0c1078a07132a11c4100837d00d900fe01d83f5002100ee0078011042a015a01ac2bd002100b61e583db05e900460168011006a00ec00e8a151d2e284a01dc035002200b400e82b1007619340078a130cfe00fc5068457017900fe00e803f1cfa242a01fc49f003a002c1588ee50baa391438f8caf098a281c19b8e7103a2132a01dc5f1097e00d40088157005a0074170803b155a2dcc1818a132006242c23a8fc5202a31241408123009d00ee007802d0022007401a82e102ae2dcc1818a132006242c041889c806b022c0498031005a0044045865b02ae00ec1628315006a05c46df403b8062062c0c8835d172d00d60188177030a05ec5cb83150c190046008867f004e0034016801d056200d401888b3008e242c509845f0c3600ec00783dd08b600145f780871412119c37285d51cb6107c575832f01f6281a01dc031003a0034509861b093e011c48588b30016004c158803b140e152401f80b10c9a12642ea80dd14160f2c0538d390dc21b8c3618c610c62159c2e085c70b0e0fc47128a08807f007400680471216117c1588219132a035461d403b803a00c40068a13093e011c45986ad0dc6318401f80a5003a284c0068013056209fc0258a151ef600ec002404b8c9a145c02d85251af2166c13c403f80620074509849f0d5a1b9433d86e10d860f6c48589e501fe06dc709899504de152c01880130162065432681b10b0e166c6f28a0a806b004433f402d803a27dc0188011005a242405a8034802300340088004805b117c08b801d13ee00c4501849f0562055c71f86e10dc60304630802d140a00fc4f1809f1bae120c458862f0ae6019a01fc65100160ac413d8f17021a185c30f862106d20412016cc8514060ac430c8c971f1e3c341768fad001e27ec45886390ace196c1f685c2803b014c00e854b007d007602e802d00960074006804d2006085c47a403f80c200fc026406180ba00b4025801d001a0ac41088057007e242422f8f8909663ab404386e113c61754031827f0e2900fe02e849f005a012c00e800d056206d48018dd1007e09bc48d891308ce368202ec02d0096007400689190072280c75180c10dc208747888069118100b6016801f0c8d00b6025801d001a0ac403086e101821a7402e813b0c36) (ReplayFast.packedGroup 6 0xbb424f81c3000222cc17780011166196c5b940018b52001418780030086009410e88c3118200641c584b10072006c444802b015e0ae40098aa3154a2d9409980008037087402188c1004a011c43a8f890dc2321400188c30c320b5c31c858f201a087402188c1004a16a400d8003118600641c584b100b617ac2f3804710ea3e243718c61007233d417d84c1028a186424f87370e7600147c0862d1562159c280808501b100e630c849f0e6e1cec45882cd1ba20ad408788891c8a3e0402388751f12403437085e70bd6321431c821107a10066012821d0086230424f800311861cdc39d801b0b5222dc00c88b1059a374415a810f1112199420680470ae215a413785f510ea07947c4900d04ee114445a86e5086e179c2f58d570d7201b200cc21d008622dc4608025003617d400c8bf71e223e3445d88751e4e0ef40848d67117100660218003043a230c45b80190366222200cc01b043a010c2fa80031186230430c8025000a002c023811105f633d443a80a11f121b8437186c3190a318470d8071042e22e444b8057016e09fc11f8267047a006201bcf0d0dc201ba016c111027e30b40788167009209a200dc0250006010c00d821d0071006e0128003006e012c01e803b007e038c3218c3d0baa006c0168a4d1232280c30e80ca805b3704016891b1e8e2422016c45f1fde00b4502401b806e012c01d803f01c612bc00d403f804a000c01f8a4d1232032c22f8e0908f2381a01fc025000600fc48d8ee10e5a32bc3808229015e243a01fc45f00fe3e2201dc003004a119c01b804b007a104c01f89f50fa21f544f98907093e3e2422886e313c61ad402880e3007501460a284af004a002c75e8c3d065e27a41e08bf113d60dfc1f2832701bd00ee4f980250096241c7c486e50cf61b84642800313ea117c30c8467006e00f402e811b0b6e01444c88c3f007500f6209800500a600f43e887d513e6279c483861908ba3edc02a84510dc21b944f18c850cf6051472c80e30236017616b8434807b00f4510891904e603fc1e2405393ea2934511891b093e09cc2bd404b806e012c11480af1dd1012e002800b026900de012800300860014005803708ba117c45a813510e900fe01280430006087401b803908ba117c25783390bc23b9443e403d85a617b4716900d028500ee07989ea805b13243708c850d2a00b46f68ee1008e259a01cc8bb08ae00de46188af0d66230201ac0810ac100b62f682d31c5a18ec0d08918804b2e840218f4e803304fc030814f003100760a286db06aa113c07080e48037051400281548007000c00d8ba11489006e001800b003609bc00e80250a9626742ae827700122452012c0050036002c137801d0c9a17c400182571b42183448a81c908ce17547d28a3b13fe3d6415a82c90e322f4c06083011952258a00ec64d0be212ac23684cf01d2184a00dc0030c9a00740048fa51742006a00fc64d0be200e426f8e7b0a2a01a200dc005003627fc18082b5084d007600e8ff91f8a000c10b899c803b000c00f8653003a007c3298003001601f45198035004a27bc4b182d1122a00b402e8471143900b6001800b003e01f43298a33070217c432680350036049c2c389ef12c60b4448a830f005a01747c58a1d0d0e32243648585051500d6329864d000600141fa89ff056a2daa016c003001601f43298a33014200fc012c0030152258a00fc003043a2e8445e401b922a258c78489fe8007010c00d8047003e09bc01a83f50006009422f80c6804b10c401e809c8007006c023801f006a0014187804307ea0a2c3268fa70422000c0d2826f0016230448c89f3005a03fc012825d1a72384c3708a210d86126402785e3146e13a405380af023a0d5c5164025808e246432685f1001607e42cb8e7f0b8212440578dc11c26288403d8079004900d6659801a803f00d400f801b0086012c2184035807600d400f80430c9a0c4401b403b806a010c00d804700763d4437686ab0626014c139804b0205014e00d80470086031a01dc45d08be24342f88c4a806f00145e682b5013900d60218646803f0fd400d4007800e004600880050062368c32a8325050a033c03985448023242c50984570942002c2f8864d00fa282c7968381077a1b8c630801112b20fd44fb8f23004d004607e80a90dea35c431189f6800f12fc00580b5008e004400f895908ea17c4004864d00fa3f144f2819714162654173818d01520ef45d98bb716260c0c07480070c161c2c01a401f8022011c00d4011803e003c02380b508ae0e2c005856b1cc21b8437186c30172014c4ac8a071e0e11cc505801107ce135c697401981f2006404c80be803701d40318037061e0b5400d83030c9a2dca00dc2d50c4616d404182b9015e021c01d89eb12223e2422f86790dc2030400d80af004e022201dc2d5015200ec487808f1f11021e04182b9015e094c2c386230b6a193425f84751f8a065c0434089916e00ec45c4087968e085c10189990332265a03ac063006e020c15a8fa505aa002c004890901fa3e2437080c11f0a3e2c4fd80a300fa22c201bc0630c9a01d47d2800912ae406c476861b08be021c2ea803680eb193425f800512aa0b3c03a862304a616d42c3895f01060ae404488ed08ea3f1449f8197191d022616780ff1f1209cc3708695015e25740cc815f1ca5))) (q (ReplayFast.packedGroup 5 0x4440cd8a0b001a281c238854907ca31942a7812b00d600bc208812e801b00040018019141200340524019842602ba006cba100120004058827f000628545078a13093e066c5058057033e242c02a83db000e256408885f5001a1b9435c86e1190a1b8c260845f0fc21f742d4800b0032283423384af0b7a16cc23e85df017617541a38d7b06c2019c1978e49005a3afa00cc05507b6186422f83310cda0d7c1b28437069617642eb8d590c6900360008ba1141e0024485845f1ef9001e0008ba1141e0024485845f000603f40068a15000e3752006c0010012242c001864d00221b840608f21001a27da008c0011742283c509849f0012242c00186ad1a72281c1e5804f14150026001800100123f1405240098002284c001804712b2028c5d08a0f142a0bb401b400781821b847be4003802600045098013000600040088a150ca6283c0048a0d000e02ca004c0010026000c0088a150ca6283c24f8009000a002c0558e7112b2242c71f86e100fa3e940608a0b03822792008c0130006000430c801107fe0fb41fb8a0f141605b450440118c32002400980030002002c0088a0f093e00644ac809705da28246768a0b00362834738890b1f2638fc4f286e1018205747c5858701420ed41d9801d06aa053200dc013000218640088a0f003225641768003012e28246768a0b097a002c00d89e50bea008c23885491a56019478c834d00be034468480208047000400986190022283c00c89590006002404b8a090036279422b82ed19da282c3f087dd0b52002c503865700ee0f3c35b835f0dc21b940c480e30bb2175c0608c850d7210ec21b85eb0c7201b41b085870b1e008c00e8d570dba028402c866702c604dc073401b88ae1024176849f0c32004c00180010bda3e4c6c7851112160d1c1e785a1140d00660048013000600046398029012e27945058495141100467e480028013004c001800100123f2450740098002004c4fb801112b20b8400c8a150c9a284c801890b08ea00247e289e5060626540c686048033004c000801b0032283200dc001002627dc0088003001639c40a94019802600044fb80111d262562008c01300060004002800b0156025c0238029141a03145048a0b00223cb450a81130dc1004e01880050cb60c9414280cf0a8a07bc0a54003800222cc0018889000a336445780470026230c43a88c107620dcc44b4013827e002c32a8cb905f205a408581411575000e46080011166000c62e88bc8007000445980050006230c32a82f30062001445882b7039e063c5e04003800222cc0188003115e3e4c66788750e4e1cb434f8caf008a22c47f381068007) (q (ReplayFast.packedGroup 3 0xc005400f8002003a006c0050011002e00280310013005c02081e703c207d45984007800a030a001c031000a07bc040856109be060406140018026000c00080051742283c004890b08be001c4ac813f001a0044372867b0016281c02a8015141616d4026848913ca03fc63f811a802b0004004890b0006002c503800d00221bb433780a70199002e0018001001a013c50580a70c9a2c34000800712b200341fa89f71742283c004890b08be12642ea8a13002a000c0278a0b014e0f2c23880110dc21b0c002800b015e28241c0817f02ca007a006c001000e256426080091742283c001800b142a284c058849f0bea) (ReplayFast.packedGroup 1 0x5004e000c007889d00023d5a002c009000a001a004c1ef00190016002803302de137c01a80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22546 : (runProg 6 (evenMask 217) (s22546,get4 s22546 0) p22546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22546 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4454 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z5604 u26 26) u90 90),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,Z2096,(R u124 Z3085 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4746,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u124 Z1449 124),Z5778,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2310 45),Z3460⟩,⟨⟨(R u43 Z531 43),Z4958,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,(R (R Z7058 u16 16) u80 80),Z1617,Z1617⟩,(R u49 Z2528 49),Z3826⟩,⟨⟨Z922,(R Z5290 u126 126),Z922,Z922⟩,⟨(R u45 Z1892 45),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2784 u126 126),Z4212⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4508 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,Z2203,(R u109 Z3145 109)⟩,⟨⟨Z300,Z4795,Z300,Z300⟩,⟨Z1505,(R (R Z6244 u16 16) u80 80),Z1505,Z1505⟩,(R u45 Z2334 45),Z3596⟩,⟨⟨Z593,Z5008,Z593,Z593⟩,⟨(R (R Z1675 u80 80) u88 88),Z7160,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u113 Z2605 113),Z3879⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2017,Z7457,Z2017,Z2017⟩,(R Z2836 u87 87),Z4284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4592,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1301 u90 90),(R (R Z5642 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 Z2228 107),Z3255⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4836 u26 26) u90 90) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u78 Z1559 78),(R Z6697 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 (R u107 Z2421 107) 109),Z3677⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5196,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1780,(R (R Z7307 u16 16) u80 80),Z1780,Z1780⟩,Z2666,Z4004⟩,⟨⟨Z1030,(R (R Z5439 u26 26) u90 90),Z1030,Z1030⟩,⟨Z2053,(R Z7604 u64 64),Z2053,Z2053⟩,(R Z2888 u88 88),Z4344⟩⟩,⟨⟨⟨Z176,(R Z4688 u126 126),Z176,Z176⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,(R u43 Z2251 43),Z3317⟩,⟨⟨Z455,(R Z4881 u126 126),Z455,Z455⟩,⟨(R u23 Z1586 23),Z6793,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2508 113),Z3758⟩,⟨⟨(R Z749 u16 16),(R (R Z5241 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,(R (R Z7359 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2725 113),Z4084⟩,⟨⟨(R u24 Z1097 24),Z5505,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2078,Z7827,Z2078,Z2078⟩,(R u124 Z2986 124),(R (R Z4431 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4466 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1161 23),(R (R Z5609 u26 26) u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u124 Z3096 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4771 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1459 124),Z5834,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 Z2316 109),Z3465⟩,⟨⟨(R u107 Z548 107),(R (R Z4980 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1622 u87 87),(R (R Z7064 u16 16) u80 80),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2551 113),Z3845⟩,⟨⟨(R Z933 u90 90),(R Z5305 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1939,Z7406,Z1939,Z1939⟩,Z2795,Z4224⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z1215 24),(R (R Z5627 u26 26) u90 90),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u43 Z2212 43),(R Z3153 u126 126)⟩,⟨⟨(R u23 Z320 23),Z4802,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1515,(R (R Z6280 u16 16) u80 80),Z1515,Z1515⟩,(R u109 Z2357 109),Z3618⟩,⟨⟨(R Z612 u80 80),Z5014,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7184 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2628,Z3883⟩,⟨⟨(R u24 Z1000 24),Z5362,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2022,Z7474,Z2022,Z2022⟩,Z2840,(R (R Z4317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1306,Z1306⟩,(R u107 Z2233 107),Z3262⟩,⟨⟨(R u24 Z363 24),Z4841,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u23 Z1574 23),Z6737,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R (R Z2458 u16 16) u64 64),Z3684⟩,⟨⟨(R u109 Z659 109),(R (R Z5209 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z7321 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2671 124),Z4032⟩,⟨⟨(R Z1038 u88 88),Z5445,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2057,Z7619,Z2057,Z2057⟩,(R u49 Z2902 49),Z4355⟩⟩,⟨⟨⟨Z184,Z4708,Z184,Z184⟩,⟨Z1410,(R Z5730 u126 126),Z1410,Z1410⟩,(R u107 Z2272 107),Z3328⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4903 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u23 Z1590 23),(R Z6805 u64 64),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2512 113),Z3762⟩,⟨⟨(R Z773 u80 80),(R (R Z5246 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1870,(R (R Z7367 u16 16) u80 80),Z1870,Z1870⟩,Z2742,Z4108⟩,⟨⟨(R u24 Z1108 24),(R (R Z5590 u26 26) u90 90),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2083,(R Z7850 u64 64),Z2083,Z2083⟩,(R u43 Z3015 43),(R (R Z4438 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4480,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z5613 u26 26) u90 90),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3102 124)⟩,⟨⟨(R u70 Z283 70),Z4780,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1487,(R Z5862 u126 126),Z1487,Z1487⟩,(R u109 Z2325 109),Z3559⟩,⟨⟨(R u107 Z557 107),(R (R Z4984 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u24 Z1636 24),Z7089,(R u24 Z1636 24),(R u24 Z1636 24)⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨Z971,(R (R Z5340 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1966 u6 6),Z7414,(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u23 Z2807 23),(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4552,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1219 24),(R (R Z5632 u26 26) u90 90),(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u43 Z2217 43),Z3183⟩,⟨⟨Z333,(R (R Z4827 u26 26) u90 90),Z333,Z333⟩,⟨Z1519,Z6570,Z1519,Z1519⟩,(R u109 (R u78 Z2364 78) 109),Z3637⟩,⟨⟨(R Z616 u80 80),Z5020,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1742,(R (R Z7294 u16 16) u80 80),Z1742,Z1742⟩,Z2651,Z3976⟩,⟨⟨(R u24 Z1007 24),(R (R Z5431 u26 26) u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2044,Z7539,Z2044,Z2044⟩,(R u24 Z2856 24),Z4322⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨Z1365,(R Z5661 u126 126),Z1365,Z1365⟩,(R u107 Z2240 107),(R u124 Z3297 124)⟩,⟨⟨(R u70 Z383 70),Z4855,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1578,Z6746,Z1578,Z1578⟩,(R Z2483 u80 80),Z3712⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5215,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u107 Z1819 107),(R (R Z7327 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2677,Z4056⟩,⟨⟨Z1076,Z5457,Z1076,Z1076⟩,⟨Z2061,Z7772,Z2061,Z2061⟩,(R u113 Z2937 113),(R (R Z4421 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,Z4734,Z188,Z188⟩,⟨Z1418,Z5764,Z1418,Z1418⟩,(R u124 (R u107 Z2276 107) 124),Z3412⟩,⟨⟨(R u78 Z492 78),Z4933,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1601,(R Z6847 u64 64),Z1601,Z1601⟩,(R u113 Z2516 113),Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5264,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R (R Z7374 u16 16) u80 80),Z1882,Z1882⟩,Z2751,Z4194⟩,⟨⟨(R u70 Z1138 70),(R (R Z5594 u26 26) u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2087,(R u124 (R u107 Z3031 107) 124),(R (R Z4443 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z5618 u26 26) u90 90),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,Z2177,(R u45 Z3108 45)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4787,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1493,(R (R Z6234 u16 16) u80 80),Z1493,Z1493⟩,Z2329,Z3578⟩,⟨⟨Z579,(R (R (R Z4989 u26 26) u90 90) u126 126),Z579,Z579⟩,⟨Z1664,Z7120,Z1664,Z1664⟩,(R u49 Z2579 49),Z3873⟩,⟨⟨(R Z985 u87 87),(R (R Z5345 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u70 Z1982 70),Z7447,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2819,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1278 u26 26),(R (R Z5637 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u43 Z2223 43),(R Z3235 u64 64)⟩,⟨⟨(R Z347 u87 87),(R (R Z4831 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1534,Z6664,Z1534,Z1534⟩,(R u45 (R u43 Z2395 43) 45),Z3654⟩,⟨⟨(R u45 Z633 45),Z5047,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1771,(R (R Z7303 u16 16) u80 80),Z1771,Z1771⟩,Z2661,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1018,(R (R Z5435 u26 26) u90 90),Z1018,Z1018⟩,⟨Z2049,Z7584,Z2049,Z2049⟩,Z2874,Z4336⟩⟩,⟨⟨⟨Z161,Z4656,Z161,Z161⟩,⟨Z1383,(R Z5700 u126 126),Z1383,Z1383⟩,(R u43 Z2244 43),(R u124 Z3307 124)⟩,⟨⟨(R u1 Z414 1),Z4864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1582,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1582,Z1582⟩,(R u49 Z2490 49),Z3722⟩,⟨⟨Z736,(R (R Z5237 u26 26) u90 90),Z736,Z736⟩,⟨Z1837,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u113 Z2712 113),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R Z1091 u87 87),Z5480,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2066,Z7797,Z2066,Z2066⟩,Z2963,(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨Z192,Z4740,Z192,Z192⟩,⟨Z1445,Z5770,Z1445,Z1445⟩,(R u45 Z2300 45),Z3432⟩,⟨⟨(R Z509 u90 90),(R (R Z4953 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1608,(R Z6873 u64 64),Z1608,Z1608⟩,(R u113 Z2521 113),Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5273,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z7385 u16 16) u80 80),Z1887,Z1887⟩,Z2773,(R (R Z4203 u26 26) u90 90)⟩,⟨⟨(R u24 (R u23 Z1149 23) 24),(R (R Z5600 u26 26) u90 90),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,Z2092,(R u107 Z3041 107),(R (R Z4447 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4456 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,Z2098,(R u124 Z3091 124)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4747,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1456,(R Z5784 u126 126),Z1456,Z1456⟩,(R u45 Z2311 45),Z3462⟩,⟨⟨(R u107 Z542 107),Z4959,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1619 u87 87),(R (R Z7059 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨(R Z930 u90 90),Z5291,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1918 109),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2785 u126 126),Z4214⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1212 24),(R (R Z5624 u26 26) u90 90),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2204,(R u109 Z3147 109)⟩,⟨⟨(R u23 Z308 23),Z4798,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1507,(R (R Z6258 u16 16) u80 80),Z1507,Z1507⟩,(R u45 Z2335 45),Z3613⟩,⟨⟨Z599,(R Z5010 u126 126),Z599,Z599⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z7162 u64 64),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨(R u24 Z994 24),(R (R Z5351 u26 26) u90 90),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2018,(R Z7460 u64 64),Z2018,Z2018⟩,(R Z2837 u87 87),Z4294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1302 u90 90),(R (R Z5643 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2229 107),Z3258⟩,⟨⟨(R Z352 u87 87),(R (R Z4837 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6731,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,Z2435,Z3680⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5197,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1781,(R (R Z7312 u16 16) u80 80),Z1781,Z1781⟩,Z2667,Z4008⟩,⟨⟨Z1031,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1031,Z1031⟩,⟨Z2054,Z7608,Z2054,Z2054⟩,(R Z2890 u88 88),Z4350⟩⟩,⟨⟨⟨Z178,Z4692,Z178,Z178⟩,⟨Z1407,(R Z5715 u126 126),Z1407,Z1407⟩,(R u107 Z2269 107),Z3324⟩,⟨⟨Z459,Z4894,Z459,Z459⟩,⟨(R u23 Z1587 23),Z6796,(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2509 113),Z3759⟩,⟨⟨Z750,(R (R Z5242 u26 26) u90 90),Z750,Z750⟩,⟨Z1862,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1862,Z1862⟩,(R u113 Z2726 113),Z4088⟩,⟨⟨(R u24 Z1099 24),(R (R Z5587 u26 26) u90 90),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2080,(R Z7829 u64 64),Z2080,Z2080⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4432 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4468 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1164 23),(R (R Z5610 u26 26) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 (R u107 Z2129 107) 109),(R u124 Z3099 124)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4772,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1460 u90 90),(R Z5837 u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u109 Z2317 109),Z3467⟩,⟨⟨(R u107 Z551 107),(R (R Z4981 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1623 u87 87),(R (R Z7065 u16 16) u80 80),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2552 113),Z3847⟩,⟨⟨(R Z934 u90 90),(R Z5308 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1943,(R Z7410 u64 64),Z1943,Z1943⟩,(R u23 Z2796 23),Z4232⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1216 24),(R (R Z5628 u26 26) u90 90),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u43 Z2213 43),(R Z3179 u64 64)⟩,⟨⟨Z328,Z4804,Z328,Z328⟩,⟨Z1516,(R (R Z6282 u16 16) u80 80),Z1516,Z1516⟩,(R u109 (R u78 Z2359 78) 109),Z3619⟩,⟨⟨(R Z613 u80 80),Z5015,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7189,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2647,Z3884⟩,⟨⟨(R u24 Z1001 24),Z5365,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2032,Z7525,Z2032,Z2032⟩,(R u24 Z2844 24),(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4616 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z5649 u26 26) u90 90),Z1360,Z1360⟩,(R u107 Z2234 107),Z3263⟩,⟨⟨(R u24 Z372 24),Z4842,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1575,Z6738,Z1575,Z1575⟩,(R (R Z2459 u16 16) u64 64),Z3688⟩,⟨⟨(R u109 Z660 109),Z5210,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1792 43),(R (R Z7322 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u124 Z2672 124),Z4036⟩,⟨⟨(R Z1040 u88 88),Z5446,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2058,(R Z7629 u64 64),Z2058,Z2058⟩,(R u113 Z2924 113),Z4356⟩⟩,⟨⟨⟨Z185,(R Z4716 u126 126),Z185,Z185⟩,⟨Z1411,(R Z5745 u126 126),Z1411,Z1411⟩,(R u107 Z2273 107),Z3339⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4922,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1591,Z6810,Z1591,Z1591⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨(R Z774 u80 80),Z5248,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1876,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1876,Z1876⟩,Z2748,(R Z4116 u126 126)⟩,⟨⟨(R u24 Z1110 24),(R (R Z5591 u26 26) u90 90),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2084,(R Z7851 u64 64),Z2084,Z2084⟩,(R u43 Z3016 43),(R (R Z4440 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4484,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,Z2155,(R u124 Z3103 124)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4782 u126 126),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1488,(R Z5864 u126 126),Z1488,Z1488⟩,(R u109 Z2326 109),Z3560⟩,⟨⟨(R u107 Z558 107),(R (R Z4985 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7094 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨Z982,(R (R Z5341 u26 26) u90 90),Z982,Z982⟩,⟨(R Z1967 u6 6),Z7415,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2815,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4556,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1220 24),(R (R Z5633 u26 26) u90 90),(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R u43 Z2218 43),Z3211⟩,⟨⟨Z335,(R (R Z4828 u26 26) u90 90),Z335,Z335⟩,⟨Z1521,(R Z6626 u64 64),Z1521,Z1521⟩,(R u45 (R u43 Z2383 43) 45),Z3639⟩,⟨⟨(R Z617 u80 80),Z5031,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1755,(R (R Z7298 u16 16) u80 80),Z1755,Z1755⟩,(R Z2653 u60 60),Z3984⟩,⟨⟨(R u24 Z1008 24),(R (R Z5432 u26 26) u90 90),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2046,(R Z7545 u64 64),Z2046,Z2046⟩,(R Z2861 u64 64),Z4324⟩⟩,⟨⟨⟨Z158,Z4636,Z158,Z158⟩,⟨Z1371,Z5671,Z1371,Z1371⟩,(R u107 Z2241 107),Z3298⟩,⟨⟨Z386,Z4858,Z386,Z386⟩,⟨Z1579,(R (R Z6764 u16 16) u80 80),Z1579,Z1579⟩,(R Z2484 u80 80),Z3713⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5218,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u107 Z1827 107),(R (R Z7328 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2682 49),Z4060⟩,⟨⟨Z1077,Z5460,Z1077,Z1077⟩,⟨Z2063,(R Z7775 u64 64),Z2063,Z2063⟩,Z2942,(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,Z4736,Z189,Z189⟩,⟨Z1419,(R Z5766 u126 126),Z1419,Z1419⟩,(R u107 Z2277 107),Z3417⟩,⟨⟨(R u78 Z496 78),(R Z4935 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1602,Z6856,Z1602,Z1602⟩,(R u113 Z2517 113),Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5266 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1884,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1884,Z1884⟩,Z2754,Z4196⟩,⟨⟨Z1139,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1139,Z1139⟩,Z2089,(R u124 (R u107 Z3033 107) 124),(R (R Z4444 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z5619 u26 26) u90 90),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,Z2178,(R u45 Z3115 45)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4788,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1496,(R (R Z6236 u16 16) u80 80),Z1496,Z1496⟩,(R u45 Z2330 45),Z3579⟩,⟨⟨(R Z587 u16 16),(R (R Z4990 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1672 u80 80) u88 88),Z7129,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,(R u113 Z2602 113),Z3874⟩,⟨⟨Z986,(R (R Z5346 u26 26) u90 90),Z986,Z986⟩,⟨(R u70 Z1985 70),Z7448,(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2821,Z4268⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4576,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1279 u26 26),(R (R Z5638 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u43 Z2224 43),(R Z3236 u64 64)⟩,⟨⟨Z348,(R (R Z4832 u26 26) u90 90),Z348,Z348⟩,⟨Z1547,Z6674,Z1547,Z1547⟩,(R u109 (R u107 Z2409 107) 109),Z3671⟩,⟨⟨(R u45 Z634 45),(R Z5052 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1772,(R (R Z7304 u16 16) u80 80),Z1772,Z1772⟩,(R u124 Z2662 124),(R (R Z3999 u26 26) u90 90)⟩,⟨⟨Z1019,(R (R Z5436 u26 26) u90 90),Z1019,Z1019⟩,⟨Z2050,Z7593,Z2050,Z2050⟩,Z2877,Z4338⟩⟩,⟨⟨⟨Z165,Z4676,Z165,Z165⟩,⟨Z1385,(R Z5707 u126 126),Z1385,Z1385⟩,(R u43 Z2246 43),(R u124 Z3308 124)⟩,⟨⟨(R u65 Z434 65),(R Z4866 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1583 23),Z6779,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2505 49),Z3733⟩,⟨⟨(R Z746 u16 16),(R (R Z5238 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1844,(R (R Z7349 u16 16) u80 80),Z1844,Z1844⟩,(R u113 Z2713 113),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R Z1094 u87 87),Z5484,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2067,(R Z7811 u64 64),Z2067,Z2067⟩,(R (R Z2970 u26 26) u60 60),(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨Z193,Z4741,Z193,Z193⟩,⟨(R u124 Z1446 124),(R Z5772 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2301 45),Z3434⟩,⟨⟨Z512,Z4954,Z512,Z512⟩,⟨Z1610,(R (R Z7053 u16 16) u80 80),Z1610,Z1610⟩,Z2522,Z3810⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5275 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1888,Z1888⟩,(R Z2781 u126 126),(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5601 u26 26) u90 90),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,Z2093,(R u107 Z3042 107),(R (R Z4448 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R Z5607 u26 26) u90 90),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,Z2099,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z232 65),(R Z4749 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u124 Z1457 124),(R Z5794 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 Z2312 45),Z3463⟩,⟨⟨(R u107 Z545 107),Z4962,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1620 u87 87),(R (R Z7060 u16 16) u80 80),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2549 113),Z3831⟩,⟨⟨(R Z931 u90 90),Z5299,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1930 109),Z7401,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2786 u126 126),Z4216⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4516,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1213 24),(R (R Z5625 u26 26) u90 90),(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2206,(R u109 Z3150 109)⟩,⟨⟨Z309,(R (R Z4800 u26 26) u90 90),Z309,Z309⟩,⟨Z1513,(R (R Z6260 u16 16) u80 80),Z1513,Z1513⟩,(R u45 Z2337 45),Z3614⟩,⟨⟨Z605,Z5012,Z605,Z605⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z7173 u16 16) u80 80),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,(R u113 Z2617 113),Z3881⟩,⟨⟨(R u24 Z995 24),Z5352,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2020,Z7464,Z2020,Z2020⟩,(R Z2838 u87 87),Z4296⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5645 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2230 107),Z3260⟩,⟨⟨Z353,Z4839,Z353,Z353⟩,⟨Z1572,(R (R Z6732 u16 16) u80 80),Z1572,Z1572⟩,(R Z2456 u64 64),Z3682⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5206 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1782,(R (R Z7317 u16 16) u80 80),Z1782,Z1782⟩,(R u124 Z2668 124),Z4012⟩,⟨⟨(R Z1036 u88 88),(R (R Z5442 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2055,(R Z7611 u64 64),Z2055,Z2055⟩,(R Z2891 u88 88),Z4352⟩⟩,⟨⟨⟨Z180,Z4696,Z180,Z180⟩,⟨Z1408,Z5716,Z1408,Z1408⟩,(R u107 Z2270 107),Z3325⟩,⟨⟨Z463,(R Z4899 u126 126),Z463,Z463⟩,⟨Z1588,Z6798,Z1588,Z1588⟩,(R u113 Z2510 113),Z3760⟩,⟨⟨Z767,(R (R Z5243 u26 26) u90 90),Z767,Z767⟩,⟨Z1863,(R (R Z7362 u16 16) u80 80),Z1863,Z1863⟩,Z2731,Z4092⟩,⟨⟨Z1104,(R (R Z5588 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2081,(R Z7839 u64 64),Z2081,Z2081⟩,Z2999,(R (R Z4434 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1166 23),(R (R Z5611 u26 26) u90 90),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 (R u107 Z2139 107) 109),(R u124 Z3100 124)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4774,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1466,(R Z5841 u126 126),Z1466,Z1466⟩,(R u109 Z2322 109),Z3493⟩,⟨⟨(R u107 Z554 107),(R (R Z4982 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1624 u87 87),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2553 113),Z3848⟩,⟨⟨(R u23 Z941 23),(R Z5312 u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1964,Z7412,Z1964,Z1964⟩,(R u23 Z2797 23),Z4236⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1217 24),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u43 Z2214 43),(R Z3181 u64 64)⟩,⟨⟨Z330,Z4809,Z330,Z330⟩,⟨Z1517,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1517,Z1517⟩,(R u109 Z2360 109),Z3620⟩,⟨⟨(R Z614 u80 80),Z5017,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7198,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2649 u60 60),Z3885⟩,⟨⟨(R u24 Z1002 24),Z5378,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2035,Z7526,Z2035,Z2035⟩,(R u24 Z2847 24),(R (R Z4319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1361,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1361,Z1361⟩,(R u107 Z2238 107),(R u124 Z3295 124)⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z4847 u126 126),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1576,Z6740,Z1576,Z1576⟩,(R (R Z2460 u16 16) u64 64),Z3707⟩,⟨⟨(R u78 Z703 78),Z5211,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 Z1815 107),(R (R Z7323 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2673,(R Z4044 u126 126)⟩,⟨⟨(R Z1041 u88 88),Z5447,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2059,(R Z7740 u64 64),Z2059,Z2059⟩,(R u113 Z2928 113),(R Z4364 u126 126)⟩⟩,⟨⟨⟨Z186,Z4720,Z186,Z186⟩,⟨Z1412,(R Z5748 u126 126),Z1412,Z1412⟩,(R u124 (R u107 Z2274 107) 124),Z3359⟩,⟨⟨(R u78 Z486 78),(R (R Z4924 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u23 Z1592 23),(R Z6838 u64 64),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2514 113),Z3764⟩,⟨⟨(R Z775 u80 80),(R Z5256 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1878,(R (R Z7370 u16 16) u80 80),Z1878,Z1878⟩,Z2749,Z4120⟩,⟨⟨Z1113,(R (R Z5592 u26 26) u90 90),Z1113,Z1113⟩,Z2085,(R u43 Z3018 43),(R (R Z4441 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4490,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z5616 u26 26) u90 90),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,Z2175,(R u124 Z3104 124)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4783,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1489,(R (R Z6108 u16 16) u80 80),Z1489,Z1489⟩,(R u109 Z2327 109),Z3572⟩,⟨⟨Z559,(R (R Z4986 u26 26) u90 90),Z559,Z559⟩,⟨Z1652,Z7099,Z1652,Z1652⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨(R Z983 u87 87),(R (R Z5342 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1969 u6 6),(R Z7422 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2816,Z4252⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4560,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1221 24),(R (R Z5634 u26 26) u90 90),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u43 Z2221 43),(R Z3232 u64 64)⟩,⟨⟨Z341,(R (R Z4829 u26 26) u90 90),Z341,Z341⟩,⟨Z1523,(R Z6628 u64 64),Z1523,Z1523⟩,(R u45 (R u43 Z2393 43) 45),Z3641⟩,⟨⟨Z618,Z5032,Z618,Z618⟩,⟨Z1756,(R (R Z7300 u16 16) u80 80),Z1756,Z1756⟩,(R Z2654 u60 60),Z3992⟩,⟨⟨Z1009,(R (R Z5433 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2047,Z7552,Z2047,Z2047⟩,Z2871,Z4326⟩⟩,⟨⟨⟨Z159,(R Z4644 u126 126),Z159,Z159⟩,⟨Z1381,(R Z5685 u126 126),Z1381,Z1381⟩,Z2242,Z3299⟩,⟨⟨(R u70 Z392 70),Z4860,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u23 Z1580 23),(R (R Z6766 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R Z2485 u80 80),Z3716⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5235 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u107 Z1828 107),(R (R Z7329 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2688 49),Z4062⟩,⟨⟨(R Z1089 u87 87),Z5463,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2064,Z7783,Z2064,Z2064⟩,Z2946,(R (R Z4423 u26 26) u90 90)⟩⟩,⟨⟨⟨Z190,(R (R Z4738 u26 26) u90 90),Z190,Z190⟩,⟨Z1421,Z5767,Z1421,Z1421⟩,(R u124 (R u107 Z2278 107) 124),Z3418⟩,⟨⟨(R u78 Z498 78),(R (R Z4939 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1604,(R Z6862 u64 64),Z1604,Z1604⟩,(R u113 Z2518 113),Z3773⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5269,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R (R Z7377 u16 16) u80 80),Z1885,Z1885⟩,Z2757,(R (R Z4201 u26 26) u90 90)⟩,⟨⟨(R u70 Z1140 70),(R (R Z5597 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2090,(R u124 (R u107 Z3035 107) 124),(R (R Z4445 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z5620 u26 26) u90 90),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,Z2201,(R u45 Z3121 45)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4789,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1499,(R (R Z6238 u16 16) u80 80),Z1499,Z1499⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨(R Z588 u16 16),(R Z5000 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1673 u88 88),Z7149,(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨(R Z988 u87 87),(R (R Z5347 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u70 Z1987 70),Z7449,(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2834,Z4272⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4584 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1292,(R (R Z5639 u26 26) u90 90),Z1292,Z1292⟩,(R u43 Z2225 43),Z3237⟩,⟨⟨(R Z349 u87 87),(R (R Z4833 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u78 Z1548 78),Z6678,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 (R u107 Z2419 107) 109),Z3672⟩,⟨⟨(R u45 Z637 45),(R Z5056 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1774,(R (R Z7305 u16 16) u80 80),Z1774,Z1774⟩,(R u124 Z2663 124),(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1025,(R (R Z5437 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2051,Z7597,Z2051,Z2051⟩,Z2880,Z4340⟩⟩,⟨⟨⟨Z172,Z4680,Z172,Z172⟩,⟨Z1387,Z5709,Z1387,Z1387⟩,(R u43 Z2247 43),(R u124 Z3309 124)⟩,⟨⟨(R u65 Z440 65),Z4867,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1584,Z6788,Z1584,Z1584⟩,(R u113 Z2506 113),Z3735⟩,⟨⟨(R Z747 u16 16),(R (R Z5239 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (R Z7350 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2714 113),Z4076⟩,⟨⟨Z1095,Z5490,Z1095,Z1095⟩,⟨Z2069,(R Z7814 u64 64),Z2069,Z2069⟩,(R Z2971 u26 26),(R (R Z4429 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4742,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1447,Z5773,Z1447,Z1447⟩,(R u45 Z2306 45),Z3437⟩,⟨⟨(R u43 Z519 43),Z4955,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1611,(R (R Z7054 u16 16) u80 80),Z1611,Z1611⟩,(R u49 Z2523 49),Z3813⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5276,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R (R Z7392 u16 16) u80 80),Z1889,Z1889⟩,(R Z2782 u126 126),Z4206⟩,⟨⟨(R u24 (R u23 Z1151 23) 24),(R (R Z5602 u26 26) u90 90),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,Z2094,(R u107 Z3044 107),(R (R Z4450 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z5608 u26 26) u90 90),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,Z2100,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z233 65),Z4750,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 Z1458 124),(R Z5833 u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2315 109),Z3464⟩,⟨⟨(R u107 Z547 107),(R (R Z4979 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1621,(R (R Z7062 u16 16) u80 80),Z1621,Z1621⟩,(R u113 Z2550 113),Z3842⟩,⟨⟨Z932,(R Z5301 u126 126),Z932,Z932⟩,⟨(R u109 Z1931 109),Z7405,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2787,Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4520,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1214 24),(R (R Z5626 u26 26) u90 90),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u43 Z2210 43),(R u109 Z3151 109)⟩,⟨⟨(R u23 Z310 23),Z4801,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1514,(R (R Z6278 u16 16) u80 80),Z1514,Z1514⟩,(R u109 Z2356 109),Z3615⟩,⟨⟨Z607,Z5013,Z607,Z607⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7175 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2626,Z3882⟩,⟨⟨(R u24 Z996 24),(R Z5361 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2021,(R Z7467 u64 64),Z2021,Z2021⟩,(R Z2839 u87 87),Z4312⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4604,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1305 u90 90),(R (R Z5646 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2232 107),Z3261⟩,⟨⟨(R u24 Z359 24),Z4840,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1573,Z6734,Z1573,Z1573⟩,(R Z2457 u16 16),Z3683⟩,⟨⟨(R u109 Z657 109),Z5207,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1784,Z1784⟩,(R u124 Z2669 124),Z4020⟩,⟨⟨(R Z1037 u88 88),Z5443,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2056,Z7615,Z2056,Z2056⟩,(R Z2892 u88 88),Z4354⟩⟩,⟨⟨⟨Z182,(R Z4704 u126 126),Z182,Z182⟩,⟨Z1409,Z5728,Z1409,Z1409⟩,(R u124 (R u107 Z2271 107) 124),Z3326⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4900,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u23 Z1589 23),Z6801,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2511 113),Z3761⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5245 u26 26) u90 90) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1867,(R (R Z7366 u16 16) u80 80),Z1867,Z1867⟩,Z2734,Z4104⟩,⟨⟨(R u24 Z1106 24),(R (R Z5589 u26 26) u90 90),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2082,(R Z7841 u64 64),Z2082,Z2082⟩,(R u43 Z3011 43),(R (R Z4436 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4476,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z5612 u26 26) u90 90),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 Z3101 124)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4776,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1477,(R Z5858 u126 126),Z1477,Z1477⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨(R u107 Z556 107),(R (R Z4983 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1625,Z7087,Z1625,Z1625⟩,(R u113 Z2554 113),Z3849⟩,⟨⟨Z970,(R (R Z5314 u26 26) u90 90),Z970,Z970⟩,⟨(R Z1965 u6 6),Z7413,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u23 Z2802 23),Z4240⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4548 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1218 24),(R (R Z5631 u26 26) u90 90),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u43 Z2216 43),(R Z3182 u64 64)⟩,⟨⟨Z331,(R (R Z4826 u26 26) u90 90),Z331,Z331⟩,⟨Z1518,Z6428,Z1518,Z1518⟩,(R u109 (R u78 Z2362 78) 109),Z3633⟩,⟨⟨Z615,(R Z5019 u126 126),Z615,Z615⟩,⟨Z1731,Z7223,Z1731,Z1731⟩,(R Z2650 u60 60),Z3886⟩,⟨⟨(R u24 Z1006 24),Z5393,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2043,(R Z7530 u64 64),Z2043,Z2043⟩,(R u24 Z2853 24),(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4624,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,Z5653,Z1362,Z1362⟩,(R u107 Z2239 107),(R u124 Z3296 124)⟩,⟨⟨(R u70 Z380 70),Z4848,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u23 Z1577 23),Z6741,(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2482,Z3708⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5214,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u107 Z1818 107),(R (R Z7325 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2674 124),Z4048⟩,⟨⟨(R u23 Z1044 23),Z5456,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2060,(R Z7762 u64 64),Z2060,Z2060⟩,(R u113 Z2934 113),Z4368⟩⟩,⟨⟨⟨Z187,(R Z4732 u126 126),Z187,Z187⟩,⟨Z1413,(R Z5752 u126 126),Z1413,Z1413⟩,(R u107 Z2275 107),Z3399⟩,⟨⟨Z489,Z4927,Z489,Z489⟩,⟨Z1599,Z6843,Z1599,Z1599⟩,(R u113 Z2515 113),Z3765⟩,⟨⟨Z776,Z5258,Z776,Z776⟩,⟨Z1879,(R (R Z7373 u16 16) u80 80),Z1879,Z1879⟩,Z2750,Z4192⟩,⟨⟨(R u70 Z1131 70),(R (R Z5593 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2086,(R u124 (R u107 Z3028 107) 124),(R (R Z4442 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z5617 u26 26) u90 90),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,Z2176,Z3105⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z4786 u26 26) u90 90),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1490,Z6148,Z1490,Z1490⟩,(R u109 Z2328 109),Z3575⟩,⟨⟨Z565,(R (R Z4987 u26 26) u90 90),Z565,Z565⟩,⟨Z1655,Z7101,Z1655,Z1655⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨(R Z984 u87 87),(R (R Z5344 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u70 Z1976 70),Z7440,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2818,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1254,Z1254⟩,(R u43 Z2222 43),(R Z3234 u64 64)⟩,⟨⟨Z344,(R (R Z4830 u26 26) u90 90),Z344,Z344⟩,⟨Z1528,Z6654,Z1528,Z1528⟩,(R u45 (R u43 Z2394 43) 45),Z3653⟩,⟨⟨(R u45 Z631 45),(R Z5034 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R (R Z7301 u16 16) u80 80),Z1768,Z1768⟩,(R u124 Z2659 124),(R (R Z3997 u26 26) u90 90)⟩,⟨⟨Z1017,(R (R Z5434 u26 26) u90 90),Z1017,Z1017⟩,⟨Z2048,(R Z7556 u64 64),Z2048,Z2048⟩,Z2872,Z4334⟩⟩,⟨⟨⟨Z160,Z4648,Z160,Z160⟩,⟨Z1382,(R Z5691 u126 126),Z1382,Z1382⟩,(R u43 Z2243 43),Z3300⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4861,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u23 Z1581 23),(R (R Z6773 u16 16) u80 80),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R Z2486 u80 80),Z3719⟩,⟨⟨Z724,(R (R Z5236 u26 26) u90 90),Z724,Z724⟩,⟨Z1833,(R (R Z7330 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2708 113),Z4064⟩,⟨⟨(R Z1090 u87 87),Z5477,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2065,(R Z7793 u64 64),Z2065,Z2065⟩,Z2952,(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z191,Z4739,Z191,Z191⟩,⟨Z1430,Z5768,Z1430,Z1430⟩,(R u45 Z2299 45),Z3420⟩,⟨⟨(R u78 Z503 78),(R Z4950 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1605,Z6863,Z1605,Z1605⟩,(R u113 Z2519 113),Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R (R Z7379 u16 16) u80 80),Z1886,Z1886⟩,Z2764,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5598 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2091,(R u107 Z3037 107),(R (R Z4446 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4506 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z5621 u26 26) u90 90),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,Z2202,(R u109 Z3143 109)⟩,⟨⟨(R u70 Z296 70),Z4791,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1501,(R (R Z6242 u16 16) u80 80),Z1501,Z1501⟩,(R u45 Z2332 45),Z3591⟩,⟨⟨(R Z590 u16 16),Z5002,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1674 u80 80),Z7159,(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u113 Z2604 113),Z3878⟩,⟨⟨Z989,(R (R Z5348 u26 26) u90 90),Z989,Z989⟩,⟨Z1990,(R Z7452 u64 64),Z1990,Z1990⟩,(R Z2835 u87 87),Z4280⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1293,Z1293⟩,(R u107 Z2226 107),Z3246⟩,⟨⟨(R Z350 u87 87),(R (R Z4834 u26 26) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u78 Z1553 78),Z6690,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 (R u107 Z2420 107) 109),Z3675⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5195 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1779,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1779,Z1779⟩,(R u124 Z2665 124),Z4002⟩,⟨⟨Z1029,(R (R Z5438 u26 26) u90 90),Z1029,Z1029⟩,⟨Z2052,Z7601,Z2052,Z2052⟩,Z2887,Z4342⟩⟩,⟨⟨⟨Z174,(R Z4686 u126 126),Z174,Z174⟩,⟨Z1394,Z5710,Z1394,Z1394⟩,(R u43 Z2249 43),(R Z3314 u126 126)⟩,⟨⟨(R u65 Z446 65),Z4872,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1585,(R Z6792 u64 64),Z1585,Z1585⟩,(R u113 Z2507 113),Z3756⟩,⟨⟨(R Z748 u16 16),(R (R Z5240 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1858,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R u113 Z2720 113),Z4080⟩,⟨⟨(R u24 Z1096 24),Z5502,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2077,(R Z7816 u64 64),Z2077,Z2077⟩,(R u124 Z2975 124),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4743,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u124 Z1448 124),(R Z5777 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2309 45),Z3439⟩,⟨⟨(R u43 Z522 43),Z4957,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1614,(R (R Z7055 u16 16) u80 80),Z1614,Z1614⟩,(R u49 Z2527 49),Z3823⟩,⟨⟨(R Z907 u26 26),Z5288,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1890,(R (R Z7393 u16 16) u80 80),Z1890,Z1890⟩,Z2783,Z4208⟩,⟨⟨(R u24 (R u23 Z1152 23) 24),(R (R Z5603 u26 26) u90 90),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,Z2095,(R u107 Z3045 107),(R (R Z4452 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22546 ok22546)
