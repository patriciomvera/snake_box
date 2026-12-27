import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s17867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952938975296) (lf 57349) (lf 57349)) (node (lf 1098981675118133396) (lf 8707709957593427836942) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 16443547845) (lf 3162467)) (node (node (lf 9597722763) (lf 1008922871206674496) (lf 9597722763) (lf 9597722763)) (node (lf 15503777927) (lf 1153049058962374692) (lf 15503777927) (lf 15503777927)) (lf 16175194347) (lf 123158389948512)) (node (node (lf 253979) (lf 950352989795991572) (lf 253979) (lf 253979)) (lf 696403) (lf 17114783987) (lf 139649520484376)) (node (node (lf 11611234443) (lf 140748226887688) (lf 11611234443) (lf 11611234443)) (lf 6510321741) (lf 3318163) (lf 8265060166213724373022))) (node (node (node (lf 7158066364012550996100) (lf 1135023665873649748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548461) (lf 140748629737510) (lf 1548461) (lf 1548461)) (lf 108807456308923179341512744) (lf 3309941)) (node (node (lf 918828891447050372) (lf 8855392028460266979400) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8560262138234951729288) (lf 8560136020396645777450) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584194665) (lf 123158389325888)) (node (node (lf 990895282853200012) (lf 950363986388828202) (lf 990895282853200012) (lf 990895282853200012)) (lf 974871) (lf 1024123) (lf 1080976068271767576)) (node (node (lf 8707709976289488486540) (lf 6936741458422261956616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 778319) (lf 3522847) (lf 112161729380392))) (node (node (node (lf 13221601413) (lf 1008916274136809526) (lf 13221601413) (lf 13221601413)) (node (lf 17047216286) (lf 855781796473192498) (lf 17047216286) (lf 17047216286)) (lf 16846282987) (lf 13086670872)) (node (node (lf 122889) (lf 9298167931624653324364) (lf 122889) (lf 122889)) (node (lf 59928551661581) (lf 1153025970828460092) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731804336) (lf 1008919579315667022)) (node (node (lf 8191210140077751713934) (lf 950367286131720252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5973385289) (lf 9445872513900345131196) (lf 927828389891735582)) (node (node (lf 16040583339) (lf 1153051256106614792) (lf 16040583339) (lf 16040583339)) (lf 876647) (lf 3277107) (lf 116553870213160))) (node (node (node (lf 11208417415) (lf 918844280247222336) (lf 11208417415) (lf 11208417415)) (node (lf 97926681115943859833552900) (lf 6936723459416915230756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104396091597) (lf 900809546275553310)) (node (node (lf 1220741) (lf 9372081019704308629600) (lf 1220741) (lf 1220741)) (lf 1071978770998018190) (lf 139104664576213) (lf 927828389891653656)) (node (node (lf 1026915284114751620) (lf 720654014831771656) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1827037) (lf 9445881521099197104318) (lf 1080950779504148510)) (node (node (lf 16174686381) (lf 1153018271025725452) (lf 16174686381) (lf 16174686381)) (lf 7315726437) (lf 3260741) (lf 1080987063388209192)))) (node (node (node (node (lf 1106053) (lf 954873083708735560) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503480342) (lf 8707709960891962720276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7047274535) (lf 3228009)) (node (node (lf 11476787339) (lf 1144037459110920256) (lf 11476787339) (lf 11476787339)) (node (lf 57729259970569) (lf 8560090982201348735014) (lf 57729259970569) (lf 57729259970569)) (lf 17114734831) (lf 113262784528438)) (node (node (lf 10671579275) (lf 116010289201200) (lf 10671579275) (lf 10671579275)) (lf 1728659) (lf 17249001705) (lf 112155286831128)) (node (node (lf 97318390292621) (lf 6936714436824497684488) (lf 97318390292621) (lf 97318390292621)) (lf 8389369933) (lf 3178765) (lf 9371873817837565493278))) (node (node (node (lf 1409392645) (lf 1144037462198173792) (lf 1409392645) (lf 1409392645)) (node (lf 1564735) (lf 855777398426681386) (lf 1564735) (lf 1564735)) (lf 16175145189) (lf 3219847)) (node (node (lf 10671480971) (lf 9371954905720602493000) (lf 10671480971) (lf 10671480971)) (node (lf 5302231115) (lf 1153019372953288752) (lf 5302231115) (lf 5302231115)) (lf 141303419363565) (lf 927851487487967304)) (node (node (lf 10551960965571011592206) (lf 1071972721200316458) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 2023641) (lf 16980599019) (lf 1080977167783411736)) (node (node (lf 12819243179) (lf 1153018270757289992) (lf 12819243179) (lf 12819243179)) (lf 1827023) (lf 3309861) (lf 131952938975272))) (node (node (node (lf 7231862348606289805445) (lf 954875276826345526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 175926223028272) (lf 140749435043890) (lf 175926223028272) (lf 175926223028272)) (lf 9224444023324234301610) (lf 112163272884248)) (node (node (lf 401421) (lf 8265096221399022469198) (lf 401421) (lf 401421)) (node (lf 1062970472097464516) (lf 8707908141265799938108) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16846332147) (lf 1008922877850550356)) (node (node (lf 319523) (lf 140751649865788) (lf 319523) (lf 319523)) (lf 5973286937) (lf 9445872510601273245884) (lf 94568603631646)) (node (node (lf 16040386703) (lf 6124958620587021942796) (lf 16040386703) (lf 16040386703)) (lf 1876163) (lf 3522871) (lf 139646432968744))) (node (node (node (lf 4899151881) (lf 1080973869248479296) (lf 4899151881) (lf 4899151881)) (node (lf 117111478853765) (lf 1153012775078117412) (lf 117111478853765) (lf 117111478853765)) (lf 130307497500845) (lf 1080971123556745246)) (node (node (lf 3691192343) (lf 950352988990685192) (lf 3691192343) (lf 3691192343)) (lf 6510207049) (lf 2072821) (lf 109955994943512)) (node (node (lf 26940786663461) (lf 7010402333927667777544) (lf 26940786663461) (lf 26940786663461)) (lf 1810587) (lf 141304359002353) (lf 918821190502973470)) (node (node (lf 133052920774802) (lf 8707718963693170966540) (lf 133052920774802) (lf 133052920774802)) (lf 7852630117) (lf 3293515) (lf 1144046255204073512)))) (node (node (node (node (lf 1597573) (lf 954875282731991116) (lf 1597573) (lf 1597573)) (node (lf 4094058523) (lf 792723705108496420) (lf 4094058523) (lf 4094058523)) (lf 16577798375) (lf 3244397)) (node (node (lf 1207006482449645572) (lf 8265060189303468556360) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 128106595147913) (lf 8560145025396877279270) (lf 128106595147913) (lf 128106595147913)) (lf 17114718415) (lf 131952334995510)) (node (node (lf 10805747853) (lf 950352990869733412) (lf 10805747853) (lf 10805747853)) (lf 119311307415701) (lf 2105589) (lf 927851479636181016)) (node (node (lf 130303739125901) (lf 1153011673687425032) (lf 130303739125901) (lf 130303739125901)) (lf 1843421) (lf 3277077) (lf 8855446048566051340318))) (node (node (node (lf 4630683653) (lf 112155286831158) (lf 4630683653) (lf 4630683653)) (node (lf 35738356211743) (lf 140748898172970) (lf 35738356211743) (lf 35738356211743)) (lf 7449976939) (lf 3359103)) (node (node (lf 113810124955783) (lf 7822347340931912024140) (lf 113810124955783) (lf 113810124955783)) (node (lf 13758980235) (lf 1153025970023153712) (lf 13758980235) (lf 13758980235)) (lf 141303419363505) (lf 927853686511222860)) (node (node (lf 88521357615247) (lf 950362887279837232) (lf 88521357615247) (lf 88521357615247)) (lf 1728663) (lf 2072701) (lf 1144030862041055256)) (node (node (lf 11879637135) (lf 8707709954294892953608) (lf 11879637135) (lf 11879637135)) (lf 1585320401457348696) (lf 3227943) (lf 112155286749224))) (node (node (node (lf 4765048839) (lf 1080980466318344246) (lf 4765048839) (lf 4765048839)) (node (lf 614467) (lf 1071960076145508412) (lf 614467) (lf 614467)) (lf 13429734148749317144652) (lf 131952334995480)) (node (node (lf 12013723795) (lf 8855446078252865290324) (lf 12013723795) (lf 12013723795)) (node (lf 8707854107422429315212) (lf 1153051259596275772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157) (lf 1080987068958376032)) (node (node (lf 1368227) (lf 140753462091886) (lf 1368227) (lf 1368227)) (lf 15101272265) (lf 14093884494345342271550) (lf 954857689606422558)) (node (node (lf 1071961176731369614) (lf 7010402336126691033100) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1892547) (lf 3408193) (lf 927853678659469352))) (node (node (node (lf 109960357789828) (lf 954875276826345536) (lf 109960357789828) (lf 109960357789828)) (node (lf 8412670170696942895236) (lf 1153018272636338212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8855504637150434525356) (lf 10939269160)) (node (node (lf 86871553228934) (lf 950352989259120652) (lf 86871553228934) (lf 86871553228934)) (lf 6510190665) (lf 16980549845) (lf 11543248920)) (node (node (lf 57727649128487) (lf 765699906710355976) (lf 57727649128487) (lf 57727649128487)) (lf 2056403) (lf 141304358904033) (lf 1144001175226941470)) (node (node (lf 16443138213) (lf 801728704132038670) (lf 16443138213) (lf 16443138213)) (lf 6778560549) (lf 3391835) (lf 131952938975286)))) (node (node (node (node (lf 1597575) (lf 1008919577772163150) (lf 1597575) (lf 1597575)) (node (lf 11585104751533024952346) (lf 792724804620124198) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 16577781927) (lf 3285391)) (node (node (lf 11610988677) (lf 8265069196502723313736) (lf 11610988677) (lf 11610988677)) (node (lf 128107668906121) (lf 6936768498711723900970) (lf 128107668906121) (lf 128107668906121)) (lf 7584211053) (lf 109962102112320)) (node (node (lf 14832279693) (lf 950356289807319082) (lf 14832279693) (lf 14832279693)) (lf 9003002017000365523092) (lf 2105561) (lf 1144024264971190296)) (node (node (lf 130304007577741) (lf 7010510420318724866056) (lf 130304007577741) (lf 130304007577741)) (lf 16980353229) (lf 3522841) (lf 9372080983420424912926))) (node (node (node (lf 11074084997) (lf 131948912050230) (lf 11074084997) (lf 11074084997)) (node (lf 8523341879) (lf 1044931881311469616) (lf 8523341879) (lf 8523341879)) (lf 16040960235) (lf 3506559)) (node (node (lf 1006739465) (lf 8855392030659290234956) (lf 1006739465) (lf 1006739465)) (node (lf 59928551710789) (lf 8781713125362212110384) (lf 59928551710789) (lf 59928551710789)) (lf 1153054011731837160) (lf 1135019269370642508)) (node (node (lf 8191075032088930599054) (lf 1062965522348212272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1630359) (lf 14020088513050138345532) (lf 94568603516958)) (node (node (lf 16040468623) (lf 1153029265873731592) (lf 16040468623) (lf 16040468623)) (lf 9445746397716005191840) (lf 3195179) (lf 138546787041320))) (node (node (node (lf 13355786375) (lf 1144037459110920246) (lf 13355786375) (lf 13355786375)) (node (lf 1613893) (lf 140753327358060) (lf 1613893) (lf 1613893)) (lf 139104127639725) (lf 94568940027934)) (node (node (lf 46730922074117) (lf 9372026969911710318676) (lf 46730922074117) (lf 46730922074117)) (node (lf 131405532717199) (lf 1153029269497610302) (lf 131405532717199) (lf 131405532717199)) (lf 1675407238955302996) (lf 1144052856904466556)) (node (node (lf 1315106069458231330) (lf 6493884492663606050824) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 761883) (lf 141304358887615) (lf 1144008873956327454)) (node (node (lf 4362477609) (lf 846764700271607820) (lf 4362477609) (lf 4362477609)) (lf 1925283) (lf 3547567) (lf 1008919572671741992))) (node (node (node (lf 13422895236) (lf 1144026463994478656) (lf 13422895236) (lf 13422895236)) (node (lf 15503794375) (lf 1153024869706203172) (lf 15503794375) (lf 15503794375)) (lf 1957999) (lf 123158389325864)) (node (node (lf 1261056275853262856) (lf 950352989393338382) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 925773) (lf 8523800631) (lf 116559775957016)) (node (node (lf 57727112224777) (lf 855771899257929736) (lf 57727112224777) (lf 57727112224777)) (lf 2056347) (lf 1157564759124345056) (lf 9298059819944828796958)) (node (node (lf 2007205) (lf 1098966279539032078) (lf 2007205) (lf 2007205)) (lf 15638241445) (lf 3440993) (lf 112161729380416))))) (node (node (node (node (node (lf 90117) (lf 138550008840256) (lf 90117) (lf 90117)) (node (lf 11437260579116744491030) (lf 1153024868229808142) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16443547813) (lf 3260771)) (node (node (lf 10403029131) (lf 1080980466318344256) (lf 10403029131) (lf 10403029131)) (node (lf 1646665) (lf 6936768496512700645414) (lf 1646665) (lf 1646665)) (lf 140203907735783) (lf 131952938975299)) (node (node (lf 1302683) (lf 950356288330924052) (lf 1302683) (lf 1302683)) (lf 1745107) (lf 17114783975) (lf 109955995058200)) (node (node (lf 15772000427) (lf 6125057697579801018376) (lf 15772000427) (lf 15772000427)) (lf 8389402717) (lf 3326211) (lf 9298077834343338311710))) (node (node (node (lf 872488965) (lf 1144030865128407124) (lf 872488965) (lf 872488965)) (node (lf 16980091053) (lf 792727003643379754) (lf 16980091053) (lf 16980091053)) (lf 16175145191) (lf 3252619)) (node (node (lf 1171471) (lf 9298113886230101524552) (lf 1171471) (lf 1171471)) (node (lf 1044953874296258696) (lf 8707709972986590625834) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194609) (lf 131952334995520)) (node (node (lf 990895282450497676) (lf 950367284923760682) (lf 990895282450497676) (lf 990895282450497676)) (lf 103367511432038938879508502) (lf 1040507) (lf 1135019264605519896)) (node (node (lf 8707709974640019669132) (lf 7231889363602151653384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1040479) (lf 3178789) (lf 113261241024552))) (node (node (node (lf 11074183301) (lf 1135017065582231606) (lf 11074183301) (lf 11074183301)) (node (lf 1441187619047702576) (lf 1044932980823097394) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943819) (lf 13086752792)) (node (node (lf 401423) (lf 9371954907919625748556) (lf 401423) (lf 401423)) (node (lf 130305886871749) (lf 8560172059089269456956) (lf 130305886871749) (lf 130305886871749)) (lf 1153054011597586608) (lf 1080977173353726030)) (node (node (lf 15100813471) (lf 1062965523153518652) (lf 15100813471) (lf 15100813471)) (lf 5973385241) (lf 9445872513900345000124) (lf 1080950779504033822)) (node (node (lf 16040419471) (lf 1153055654153191432) (lf 16040419471) (lf 16040419471)) (lf 106994141370981130044981282) (lf 3359031) (lf 123151745286184))) (node (node (node (lf 13356032135) (lf 927851479636181056) (lf 13356032135) (lf 13356032135)) (node (lf 117111747322053) (lf 7010510435711887654948) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091565) (lf 927848736225869854)) (node (node (lf 1745045) (lf 9372081028500401651824) (lf 1745045) (lf 1745045)) (lf 8781650092016033906830) (lf 16443662549) (lf 1080950779503951896)) (node (node (lf 10847144904496058220550) (lf 6272532570977943535624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1810643) (lf 9445881518900173848766) (lf 1134993975837900830)) (node (node (lf 16107577516) (lf 8707709956493916209164) (lf 16107577516) (lf 16107577516)) (lf 7852597349) (lf 3293509) (lf 1135030259721961512)))) (node (node (node (node (lf 1138821) (lf 1008916279237279816) (lf 1138821) (lf 1138821)) (node (lf 4228358195) (lf 1153024868632461332) (lf 4228358195) (lf 4228358195)) (lf 7449927719) (lf 3342697)) (node (node (lf 13624270987) (lf 1135039055815114816) (lf 13624270987) (lf 13624270987)) (node (lf 7047028745) (lf 8560136018197622521894) (lf 7047028745) (lf 7047028745)) (lf 16175194319) (lf 116561319460918)) (node (node (lf 10805797005) (lf 122607358967856) (lf 10805797005) (lf 10805797005)) (lf 64327135043605) (lf 2105591) (lf 113254932676632)) (node (node (lf 130304007577771) (lf 7010501413119470108680) (lf 130304007577771) (lf 130304007577771)) (lf 15101305045) (lf 3244301) (lf 8855392005370522796062))) (node (node (node (lf 2483134469) (lf 1135039059036438640) (lf 2483134469) (lf 2483134469)) (node (lf 4362592311) (lf 1044928582776586282) (lf 4362592311) (lf 4362592311)) (lf 132506789388489) (lf 3375485)) (node (node (lf 113810124955787) (lf 9298239987019668127816) (lf 113810124955787) (lf 113810124955787)) (node (lf 99740291179273090748661770) (lf 8560136023695180660784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192107185) (lf 954873077803057187)) (node (node (lf 10551960982613777399830) (lf 1098994318964588586) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1777815) (lf 17114816755) (lf 1135020364117164056)) (node (node (lf 11879669903) (lf 8560090965708674318344) (lf 11879669903) (lf 11879669903)) (lf 2089183) (lf 3326245) (lf 138550008840232))) (node (node (node (lf 1006706695) (lf 1008918473160097846) (lf 1006706695) (lf 1006706695)) (node (lf 175926223011888) (lf 855787294031331388) (lf 175926223011888) (lf 175926223011888)) (lf 1941613) (lf 113262784528408)) (node (node (lf 401417) (lf 8855446074954330406990) (lf 401417) (lf 401417)) (node (lf 990904631520952460) (lf 8781695117560772362300) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662515) (lf 1080980471888609364)) (node (node (lf 352291) (lf 140752455172156) (lf 352291) (lf 352291)) (lf 15101272277) (lf 2089087) (lf 94568603713566)) (node (node (lf 16040583311) (lf 6272532573176966791180) (lf 16040583311) (lf 16040583311)) (lf 1876131) (lf 3391803) (lf 918844280247222312))) (node (node (node (lf 4899282953) (lf 1135017065582231616) (lf 4899282953) (lf 4899282953)) (node (lf 8412670172896167502018) (lf 6936741473815424745508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127393965) (lf 1135014319085289502)) (node (node (lf 3691241495) (lf 1004399483054063624) (lf 3691241495) (lf 3691241495)) (lf 7584096335) (lf 2007269) (lf 113254932480024)) (node (node (lf 22542605918217) (lf 1152999579059339272) (lf 22542605918217) (lf 22542605918217)) (lf 1827019) (lf 141304359002337) (lf 927828389891932190)) (node (node (lf 1466533) (lf 8781505939988143390732) (lf 1466533) (lf 1466533)) (lf 7315693637) (lf 3391829) (lf 11543248950)))) (node (node (node (node (lf 1138823) (lf 1080976072298594380) (lf 1138823) (lf 1138823)) (node (lf 8254890035) (lf 1044925284241702948) (lf 8254890035) (lf 8254890035)) (lf 15638257863) (lf 3309933)) (node (node (lf 11610988683) (lf 8855355999663247949896) (lf 11610988683) (lf 11610988683)) (node (lf 128107668906181) (lf 8707908129171172032550) (lf 128107668906181) (lf 128107668906181)) (lf 9372026984762366017742) (lf 131954482479158)) (node (node (lf 12684894357) (lf 1004399484933111844) (lf 12684894357) (lf 12684894357)) (lf 9003002018649834406084) (lf 2007273) (lf 954873077803057176)) (node (node (lf 103915728511141) (lf 6494001586253917896712) (lf 103915728511141) (lf 103915728511141)) (lf 14832804045) (lf 3293461) (lf 9298167906335885885470))) (node (node (node (lf 4630814725) (lf 113254932676662) (lf 4630814725) (lf 4630814725)) (node (lf 69823350956087) (lf 801737501433020464) (lf 69823350956087) (lf 69823350956087)) (lf 7315742795) (lf 3383707)) (node (node (lf 13892706439) (lf 8265069198701746569292) (lf 13892706439) (lf 13892706439)) (node (lf 13893197963) (lf 8707908134668730171440) (lf 13893197963) (lf 13893197963)) (lf 141303419347177) (lf 1008918477656555596)) (node (node (lf 88521357582479) (lf 1004406082808283184) (lf 88521357582479) (lf 88521357582479)) (lf 1827015) (lf 68727329366077) (lf 1080987063388209176)) (node (node (lf 16040468647) (lf 1153024867827154952) (lf 16040468647) (lf 16040468647)) (lf 141302345441441) (lf 3309863) (lf 113254932594728))) (node (node (node (lf 9597689991) (lf 1135023662652096566) (lf 9597689991) (lf 9597689991)) (node (lf 1614019) (lf 1098981673909780540) (lf 1614019) (lf 1614019)) (lf 13429788191944845590604) (lf 131954482479128)) (node (node (lf 7748434236364146507923) (lf 9298167936022699835476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062970472097415308) (lf 1153052359107919932) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727329300565) (lf 1135030264486920288)) (node (node (lf 1400995) (lf 5239505895649074839560) (lf 1400995) (lf 1400995)) (lf 1843417) (lf 141304358985975) (lf 1008900885134966814)) (node (node (lf 1071961176731336846) (lf 1152999579327774732) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1892515) (lf 3440961) (lf 1008918473160097832))) (node (node (node (lf 109960357789828) (lf 1008918473160097856) (lf 109960357789828) (lf 109960357789828)) (node (lf 8412670172895966150788) (lf 8560090981101837107236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007368015970476) (lf 109964249595944)) (node (node (lf 1261021641035644936) (lf 950357387305697292) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7583932489) (lf 2023543) (lf 109962706092056)) (node (node (lf 57727112241161) (lf 792721504474628104) (lf 57727112241161) (lf 57727112241161)) (lf 1728667) (lf 17249050865) (lf 7600959365160463040542)) (node (node (lf 1548453) (lf 846764700405825550) (lf 1548453) (lf 1548453)) (lf 15906709733) (lf 3318163) (lf 138550008840246)))) (node (node (node (node (lf 1335435) (lf 1144027566593523790) (lf 1335435) (lf 1335435)) (node (lf 11585104751532353863706) (lf 801732003874881574) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 15503777959) (lf 3342703)) (node (node (lf 13758472325) (lf 9298086864632337252424) (lf 13758472325) (lf 13758472325)) (node (lf 1044953874296258756) (lf 1153018273038991402) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584211049) (lf 112163272884288)) (node (node (lf 846764701211852940) (lf 950357389318963242) (lf 846764701211852940) (lf 846764701211852940)) (lf 974937) (lf 1908953) (lf 927853678659469336)) (node (node (lf 130303739076749) (lf 8560036922513145774088) (lf 130303739076749) (lf 130303739076749)) (lf 1810637) (lf 3359007) (lf 11543167016))) (node (node (node (lf 13221568645) (lf 138546787123254) (lf 13221568645) (lf 13221568645)) (node (lf 8523341855) (lf 1062946279820984368) (lf 8523341855) (lf 8523341855)) (lf 16846266603) (lf 3539327)) (node (node (lf 3288457229) (lf 9298113888429124780108) (lf 3288457229) (lf 3288457229)) (node (lf 7315497029) (lf 1153052358302613552) (lf 7315497029) (lf 7315497029)) (lf 9445818464107210014896) (lf 1144026468625399884)) (node (node (lf 8191210140627843104918) (lf 140751649767472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2023575) (lf 141304224768237) (lf 86865042800670)) (node (node (lf 12819194023) (lf 8707908112678497615880) (lf 12819194023) (lf 12819194023)) (lf 1153045214564941984) (lf 3244331) (lf 139646432886824))) (node (node (node (lf 10134610055) (lf 1135039055815114806) (lf 10134610055) (lf 10134610055)) (node (lf 46734412161093) (lf 140753461575790) (lf 46734412161093) (lf 46734412161093)) (lf 130307900154029) (lf 107213927727134)) (node (node (lf 1243039678052057092) (lf 9372081013107238862932) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1071978770998051014) (lf 1153055657777070142) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980549875) (lf 94568603435032)) (node (node (lf 10773348921001831055364) (lf 6936606350433440595976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 679963) (lf 140204310388927) (lf 86865714003998)) (node (node (lf 62126769446953) (lf 855771899526365196) (lf 62126769446953) (lf 62126769446953)) (lf 1990851) (lf 3178821) (lf 1080977167783411752))) (node (node (node (lf 1006739467) (lf 954876376337989696) (lf 1006739467) (lf 1006739467)) (node (lf 13490512007) (lf 8560145024297365651492) (lf 13490512007) (lf 13490512007)) (lf 69826572574799) (lf 138551552344104)) (node (node (lf 1261056275853246472) (lf 950357387439915022) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 794697) (lf 2023667) (lf 123156845821976)) (node (node (lf 57727649128457) (lf 882793497022201864) (lf 57727649128457) (lf 57727649128457)) (lf 9224371956932425629850) (lf 3252619) (lf 9371846796239801221150)) (node (node (lf 2007189) (lf 140748226936846) (lf 2007189) (lf 2007189)) (lf 16443613413) (lf 3490145) (lf 113261241024576))))) (node (node (node (node (node (lf 90119) (lf 139649520484416) (lf 90119) (lf 90119)) (node (lf 11437512784544503578662) (lf 1153025967741452302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369543845) (lf 3178857)) (node (node (lf 11476770955) (lf 1080987063388209216) (lf 11476770955) (lf 11476770955)) (node (lf 7047028805) (lf 8560081975002093977638) (lf 7047028805) (lf 7047028805)) (lf 16175194343) (lf 109962102112310)) (node (node (lf 1269907) (lf 950362885400789012) (lf 1269907) (lf 1269907)) (lf 1728707) (lf 17249001717) (lf 131948911968280)) (node (node (lf 1053936882281627786) (lf 6493992579054663139336) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6241820749) (lf 3350935) (lf 9371864810638310735902))) (node (node (node (lf 2483101701) (lf 1080987067414872160) (lf 2483101701) (lf 2483101701)) (node (lf 2072765) (lf 801734202898137130) (lf 2072765) (lf 2072765)) (lf 132506789404873) (lf 3449251)) (node (node (lf 2080497675) (lf 8855446071655795523656) (lf 2080497675) (lf 2080497675)) (node (lf 1044953874296242312) (lf 1153024870108856362) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584161841) (lf 131954482479168)) (node (node (lf 990895282853150860) (lf 1044951123436044330) (lf 990895282853150860) (lf 990895282853150860)) (lf 1777875) (lf 17114833147) (lf 1144026463994478616)) (node (node (lf 8707709976289488437388) (lf 6936768480020026228744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778271) (lf 3195173) (lf 116559775957032))) (node (node (node (lf 13221666949) (lf 1144024264971190326) (lf 13221666949) (lf 13221666949)) (node (lf 175926223028284) (lf 1062947379332612146) (lf 175926223028284) (lf 175926223028284)) (lf 16040943787) (lf 109962102112280)) (node (node (lf 3288440841) (lf 9372026965513663807564) (lf 3288440841) (lf 3288440841)) (node (lf 130306960629957) (lf 8707746011679214305340) (lf 130306960629957) (lf 130306960629957)) (lf 7852679219) (lf 1135020368882270286)) (node (node (lf 15033704606) (lf 1062972120223285308) (lf 15033704606) (lf 15033704606)) (lf 6510288969) (lf 9445872513899808129212) (lf 1134993975837786142)) (node (node (lf 12819161231) (lf 720654015100207116) (lf 12819161231) (lf 12819161231)) (lf 1892581) (lf 3424567) (lf 131948912050216))) (node (node (node (lf 1122313) (lf 954873077803057216) (lf 1122313) (lf 1122313)) (node (lf 125907840344261) (lf 8560036937906308562980) (lf 125907840344261) (lf 125907840344261)) (lf 132507057627309) (lf 954870333990141982)) (node (node (lf 14295408773) (lf 1004392885984198664) (lf 14295408773) (lf 14295408773)) (lf 6510207053) (lf 16980549861) (lf 11543052312)) (node (node (lf 15503515783) (lf 6493893499862860808200) (lf 15503515783) (lf 15503515783)) (lf 1810635) (lf 9408965512754617893054) (lf 1144001175226859550)) (node (node (lf 1466419) (lf 1153024868095590412) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 3342661) (lf 1144037459110920232)))) (node (node (node (node (lf 1204357) (lf 1080973873275338824) (lf 1204357) (lf 1204357)) (node (lf 4228358187) (lf 747687708834709540) (lf 4228358187) (lf 4228358187)) (lf 6912794663) (lf 3178861)) (node (node (lf 13624500363) (lf 1144046255204073536) (lf 13624500363) (lf 13624500363)) (node (lf 128106595147973) (lf 8707709970787567370278) (lf 128106595147973) (lf 128106595147973)) (lf 17114718443) (lf 123156241842230)) (node (node (lf 12684894363) (lf 122608298491966) (lf 12684894363) (lf 12684894363)) (lf 102762974726248130400632900) (lf 2023657) (lf 123151745286168)) (node (node (lf 95119232770189) (lf 8560027915313891016712) (lf 95119232770189) (lf 95119232770189)) (lf 15101305037) (lf 3293453) (lf 9298113863140357341214))) (node (node (node (lf 4630618117) (lf 1144046258291196016) (lf 4630618117) (lf 4630618117)) (node (lf 4362592287) (lf 1062942981286101034) (lf 4362592287) (lf 4362592287)) (lf 16175145161) (lf 3391869)) (node (node (lf 13892706443) (lf 9372026963314640552008) (lf 13892706443) (lf 13892706443)) (node (lf 13893214411) (lf 8707709976285125509168) (lf 13893214411) (lf 13893214411)) (lf 141303419363561) (lf 954873077803057219)) (node (node (lf 10551960982613777399822) (lf 140751649718314) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1728711) (lf 17114816747) (lf 1144027563506122776)) (node (node (lf 16040468651) (lf 7231970428395444469768) (lf 16040468651) (lf 16040468651)) (lf 1826975) (lf 3162407) (lf 139649520484392))) (node (node (node (lf 2617319431) (lf 1135019264605519926) (lf 2617319431) (lf 2617319431)) (node (lf 565315) (lf 882808891795603516) (lf 565315) (lf 565315)) (lf 68727060930637) (lf 116561319460888)) (node (node (lf 3422724115) (lf 9298167932724164952142) (lf 3422724115) (lf 3422724115)) (node (lf 1062962225558880396) (lf 1153049060572987452) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16846315699) (lf 1135023667417153620)) (node (node (lf 417827) (lf 1062965523690389572) (lf 417827) (lf 417827)) (lf 14564368585) (lf 14093884496544902398014) (lf 918828892587393054)) (node (node (lf 1071961176731369638) (lf 6493893502061884063756) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1925351) (lf 3350935) (lf 1008916274136809512))) (node (node (node (lf 40134926082057) (lf 1144024264971190336) (lf 40134926082057) (lf 40134926082057)) (node (lf 7822338331541218279556) (lf 6936768495413189017636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298240007368016167116) (lf 1144021518340046878)) (node (node (lf 10671546515) (lf 950362884595482632) (lf 10671546515) (lf 10671546515)) (lf 794703) (lf 2007253) (lf 123151745089560)) (node (node (lf 57727112241189) (lf 738678308946083848) (lf 57727112241189) (lf 57727112241189)) (lf 1826971) (lf 17249067249) (lf 1080950779504230430)) (node (node (lf 1466517) (lf 765699907113009166) (lf 1466517) (lf 1466517)) (lf 7315693605) (lf 3424599) (lf 116559775957046)))) (node (node (node (node (lf 1204359) (lf 1144026467081896012) (lf 1204359) (lf 1204359)) (node (lf 4228276267) (lf 140748495519780) (lf 4228276267) (lf 4228276267)) (lf 15638257831) (lf 3342701)) (node (node (lf 13758472331) (lf 9371864833728054919240) (lf 13758472331) (lf 13758472331)) (node (lf 119310502109321) (lf 8781695105466144456742) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 138551552344118)) (node (node (lf 12684894349) (lf 950352991003951142) (lf 12684894349) (lf 12684894349)) (lf 8117540287063797563540) (lf 2007257) (lf 1008916274136809496)) (node (node (lf 97318390243469) (lf 6567788562548890320904) (lf 97318390243469) (lf 97318390243469)) (lf 16980353237) (lf 3375385) (lf 9298239963929923944478))) (node (node (node (lf 9463472261) (lf 116553870213174) (lf 9463472261) (lf 9463472261)) (node (lf 69823350956063) (lf 846773497706807344) (lf 69823350956063) (lf 69823350956063)) (lf 7315742763) (lf 3408255)) (node (node (lf 13892837519) (lf 8855365009061525962828) (lf 13892837519) (lf 13892837519)) (node (lf 8634004080183119200394) (lf 8781695110963702595632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057856689) (lf 1008918479804039244)) (node (node (lf 105014166282391) (lf 950363986791481392) (lf 105014166282391) (lf 105014166282391)) (lf 1826967) (lf 14020088513050675347548) (lf 1135039055815114776)) (node (node (lf 12819243151) (lf 7231979435594699227144) (lf 12819243151) (lf 12819243151)) (lf 1153045214564942040) (lf 3326247) (lf 123151745204264))) (node (node (node (lf 10134560903) (lf 1080987063388209206) (lf 10134560903) (lf 10134560903)) (node (lf 1630403) (lf 140750106132540) (lf 1630403) (lf 1630403)) (lf 139104396091627) (lf 138551552344088)) (node (node (lf 1220629) (lf 9371954912317672259668) (lf 1220629) (lf 1220629)) (node (lf 1695823) (lf 1153055657642852412) (lf 1695823) (lf 1695823)) (lf 1675403390463279188) (lf 1144037463741677664)) (node (node (lf 1466531) (lf 720652915320127496) (lf 1466531) (lf 1466531)) (lf 1777865) (lf 141304358985967) (lf 1080958479173025822)) (node (node (lf 1071961176328683662) (lf 765699906978791436) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1990891) (lf 3506497) (lf 1080976068271767592))) (node (node (node (lf 109960357789828) (lf 1080976068271767616) (lf 109960357789828) (lf 109960357789828)) (node (lf 98531217785703672605851654) (lf 8560136017098110894116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9298226494919463764140) (lf 112161125400616)) (node (node (lf 10330573011789929414664) (lf 950362884863918092) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 630857) (lf 8523800691) (lf 112161729380376)) (node (node (lf 26940786647049) (lf 801728703729385480) (lf 26940786647049) (lf 26940786647049)) (lf 2056395) (lf 17249050849) (lf 8265042151815214858270)) (node (node (lf 1548437) (lf 882793497424855054) (lf 1548437) (lf 1548437)) (lf 16443580645) (lf 3375457) (lf 139649520484406)))) (node (node (node (node (lf 1597579) (lf 1008922876307046484) (lf 1597579) (lf 1597579)) (node (lf 1548349) (lf 846768000148668454) (lf 1548349) (lf 1548349)) (lf 9076870068535266164902) (lf 3178869)) (node (node (lf 112711552835717) (lf 9371873840927309676616) (lf 112711552835717) (lf 112711552835717)) (node (lf 972888033719779464) (lf 8560090984400371990570) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856913457) (lf 113262784528448)) (node (node (lf 990879889287708812) (lf 950362886877184042) (lf 990879889287708812) (lf 990879889287708812)) (lf 729111) (lf 1153056760913527000) (lf 954875276826345496)) (node (node (lf 6936768500368374268044) (lf 8781397851398063046664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2072797) (lf 3408159) (lf 11543248936))) (node (node (node (lf 10000375941) (lf 139646432968758) (lf 10000375941) (lf 10000375941)) (node (lf 69823216672799) (lf 140749300826160) (lf 69823216672799) (lf 69823216672799)) (lf 15906726091) (lf 107212987154456)) (node (node (lf 122893) (lf 9371900864724097204300) (lf 122893) (lf 122893)) (node (lf 5167947789) (lf 1153024870645727282) (lf 5167947789) (lf 5167947789)) (lf 1085498367919587504) (lf 954876383787122766)) (node (node (lf 8191210140627843104910) (lf 140752455073840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9076798002143725928598) (lf 141304224768189) (lf 86865713889310)) (node (node (lf 11476983951) (lf 8781695088973470040072) (lf 11476983951) (lf 11476983951)) (lf 843877) (lf 3309867) (lf 112155286831144))) (node (node (node (lf 11208351879) (lf 1144046255204073526) (lf 11208351879) (lf 11208351879)) (node (lf 97926681079912863791333380) (lf 6494001601647080685604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091621) (lf 89620801306654)) (node (node (lf 1220755) (lf 9298240000213807661152) (lf 1220755) (lf 1220755)) (node (lf 999912930287337614) (lf 8781713156148537688168) (lf 999912930287337614) (lf 999912930287337614)) (lf 16443662549) (lf 900806791724777496)) (node (node (lf 1315106069256880132) (lf 7010393326728413020168) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1007643) (lf 9445881521099734106334) (lf 900806791724974110)) (node (node (lf 7583703081) (lf 140748226920460) (lf 7583703081) (lf 7583703081)) (lf 1990819) (lf 3195205) (lf 1135020364117164072))) (node (node (node (lf 2885787659) (lf 1008919572671742016) (lf 2885787659) (lf 2885787659)) (node (lf 15503843527) (lf 8707908128071660404772) (lf 15503843527) (lf 15503843527)) (lf 13503521126143666995278) (lf 113262785298510)) (node (node (lf 1269787) (lf 950362884998135822) (lf 1269787) (lf 1269787)) (lf 925769) (lf 2089207) (lf 131952938975256)) (node (node (lf 1400875) (lf 1044923083607834632) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 3285391) (lf 7600977379558972555294)) (node (node (lf 16443220133) (lf 6936768483318561112078) (lf 16443220133) (lf 16443220133)) (lf 15906676933) (lf 3514795) (lf 116559775957056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844286689706056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 846764700808478740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7449944167) (lf 3211625)) (node (node (lf 13624254603) (lf 1135030259721961536) (lf 13624254603) (lf 13624254603)) (node (lf 4899512329) (lf 1153018272770555942) (lf 4899512329) (lf 4899512329)) (lf 140203907735759) (lf 112163272884278)) (node (node (lf 1269899) (lf 1062965520469164052) (lf 1269899) (lf 1269899)) (lf 1990867) (lf 2023669) (lf 109955995140120)) (node (node (lf 97318390292645) (lf 6567779555349635563528) (lf 97318390292645) (lf 97318390292645)) (lf 8389369941) (lf 3547567) (lf 8265069173412979130398))) (node (node (node (lf 4630585349) (lf 1135030262943416416) (lf 4630585349) (lf 4630585349)) (node (lf 16980091053) (lf 846770199171924010) (lf 16980091053) (lf 16980091053)) (lf 15638257865) (lf 3187075)) (node (node (lf 5301854223) (lf 9298167929425630068808) (lf 5301854223) (lf 5301854223)) (node (lf 1663051) (lf 1153025969620500522) (lf 1663051) (lf 1663051)) (lf 132507192107241) (lf 918844288233209928)) (node (node (lf 1302559) (lf 1062965521945559082) (lf 1302559) (lf 1302559)) (lf 1777863) (lf 16980599027) (lf 1008919572671741976)) (node (node (lf 11879669927) (lf 8560081958509419560968) (lf 11879669927) (lf 11879669927)) (lf 1843423) (lf 3227941) (lf 123156845821992))) (node (node (node (lf 13221798021) (lf 927853678659469366) (lf 13221798021) (lf 13221798021)) (node (lf 1441187619047702576) (lf 1071954578587369522) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772246187) (lf 109964249595928)) (node (node (lf 106505) (lf 9372081008709192351820) (lf 106505) (lf 106505)) (node (lf 130305886822541) (lf 1153029269363392572) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691) (lf 1144027568137027662)) (node (node (lf 303139) (lf 1098994320172548156) (lf 303139) (lf 303139)) (lf 6510288921) (lf 9335178535360133824700) (lf 1144001175226744862)) (node (node (lf 16040583335) (lf 6051171644292049518604) (lf 16040583335) (lf 16040583335)) (lf 1925349) (lf 3506487) (lf 138546787123240))) (node (node (node (lf 2751668233) (lf 1008916274136809536) (lf 2751668233) (lf 2751668233)) (node (lf 112713432342661) (lf 8781397866791225835556) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590573) (lf 1008913529518686238)) (node (node (lf 2080579607) (lf 1004393985495842824) (lf 2080579607) (lf 2080579607)) (lf 647245) (lf 16980549845) (lf 3624206360)) (node (node (lf 126455045701766) (lf 6936615357632695353352) (lf 126455045701766) (lf 126455045701766)) (lf 2056413) (lf 17249067261) (lf 900806791725056030)) (node (node (lf 11289920813158002606098) (lf 8560145011103226118156) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7047258149) (lf 3342663) (lf 1135039055815114792)))) (node (node (node (node (lf 1335429) (lf 1144024268058640456) (lf 1335429) (lf 1335429)) (node (lf 4094058539) (lf 765702107344224292) (lf 4094058539) (lf 4094058539)) (lf 16040927463) (lf 3195245)) (node (node (lf 7453250302387237781643) (lf 1144052852273938496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 110514274869385) (lf 1153024869840420902) (lf 110514274869385) (lf 110514274869385)) (lf 17114718439) (lf 123158389325878)) (node (node (lf 10403094669) (lf 1004393987374891044) (lf 10403094669) (lf 10403094669)) (lf 102762089264516544363790356) (lf 17248985321) (lf 131948912050200)) (node (node (lf 130303739125925) (lf 8781388844198808289288) (lf 130303739125925) (lf 130303739125925)) (lf 16980386013) (lf 3326221) (lf 9371900839435329765406))) (node (node (node (lf 2483200005) (lf 109955995140150) (lf 2483200005) (lf 2483200005)) (node (lf 8523358271) (lf 1071950180540858410) (lf 8523358271) (lf 8523358271)) (lf 1080992019110461640) (lf 3416479)) (node (node (lf 10671480967) (lf 9372081006510169096264) (lf 10671480967) (lf 10671480967)) (node (lf 15772262603) (lf 1153024870511509552) (lf 15772262603) (lf 15772262603)) (lf 132507192074417) (lf 1135017068199903304)) (node (node (lf 10551960982613777367054) (lf 950357389721616432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 2023635) (lf 1144052860663513322) (lf 1080980466318344216)) (node (node (lf 12819243175) (lf 8560136001704948105224) (lf 12819243175) (lf 12819243175)) (lf 1843297) (lf 3211559) (lf 4295409704))) (node (node (node (lf 2617368583) (lf 1008919572671742006) (lf 2617368583) (lf 2617368583)) (node (lf 581699) (lf 1044938478381236284) (lf 581699) (lf 581699)) (lf 13429788193594314408036) (lf 123158389325848)) (node (node (lf 10134659219) (lf 9371954909019137376334) (lf 10134659219) (lf 10134659219)) (node (lf 1062970472097464460) (lf 8781713131959281877052) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9224480056519836713138) (lf 1144030866671910996)) (node (node (lf 1351843) (lf 1099008065611399276) (lf 1351843) (lf 1351843)) (lf 1777877) (lf 14093884496544365527102) (lf 927836091842150430)) (node (node (lf 1071953479747289230) (lf 6936615359831718608908) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1990887) (lf 3375425) (lf 1135017065582231592))) (node (node (node (lf 9195012228) (lf 927853678659469376) (lf 9195012228) (lf 9195012228)) (node (lf 8412634141899923931268) (lf 8560081973902582349860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167084) (lf 10939187240)) (node (node (lf 10671546503) (lf 1004406080123928584) (lf 10671546503) (lf 10671546503)) (lf 925775) (lf 16980549861) (lf 11543167000)) (node (node (lf 26940786663433) (lf 747685508200841224) (lf 26940786663433) (lf 26940786663433)) (lf 1728715) (lf 17249067233) (lf 1134993975837982750)) (node (node (lf 12013838485) (lf 792721504877281294) (lf 12013838485) (lf 12013838485)) (lf 7852564549) (lf 3359067) (lf 123156845822006)))) (node (node (node (node (lf 1335431) (lf 954876382243618894) (lf 1335431) (lf 1335431)) (node (lf 11585104751533025017882) (lf 765703206855852070) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 16040911015) (lf 3162479)) (node (node (lf 112711552835723) (lf 7822347338732888768584) (lf 112711552835723) (lf 112711552835723)) (node (lf 128106595131529) (lf 1153049059096592422) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946281) (lf 139651063988278)) (node (node (lf 14832377997) (lf 1004399485067329574) (lf 14832377997) (lf 14832377997)) (lf 9003002018649834406036) (lf 2105577) (lf 1135017065582231576)) (node (node (lf 130304007577765) (lf 6936723444023752441864) (lf 130304007577765) (lf 130304007577765)) (lf 1810645) (lf 3424537) (lf 9372026940224896368670))) (node (node (node (lf 10000343173) (lf 123151745286198) (lf 10000343173) (lf 10000343173)) (node (lf 4228309023) (lf 855780696961564720) (lf 4228309023) (lf 4228309023)) (lf 7449960491) (lf 3441023)) (node (node (lf 927828394254614662) (lf 8265096220299510841420) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1679437) (lf 1153049059767681072) (lf 1679437) (lf 1679437)) (lf 141303419347121) (lf 1080976073842098252)) (node (node (lf 105014166282383) (lf 950367285326413872) (lf 105014166282383) (lf 105014166282383)) (lf 2023623) (lf 14020088513050675216444) (lf 1144046255204073496)) (node (node (lf 16040583345) (lf 8560145008904202862600) (lf 16040583345) (lf 16040583345)) (lf 1013431976714764448) (lf 3162411) (lf 131948911968296))) (node (node (node (lf 11208302727) (lf 1135030259721961526) (lf 11208302727) (lf 11208302727)) (node (lf 1663171) (lf 140750240350270) (lf 1663171) (lf 1663171)) (lf 132507057873069) (lf 139651063988248)) (node (node (lf 46730922074131) (lf 9298239993616737894484) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449731087) (lf 8560172060188781084734) (lf 7449731087) (lf 7449731087)) (lf 13724936101522781798484) (lf 1144046259834699888)) (node (node (lf 1315073083908046852) (lf 6272523563778688778248) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1007709) (lf 141304358985919) (lf 1135001674701570078)) (node (node (lf 1450033) (lf 792721504743063564) (lf 1450033) (lf 1450033)) (lf 1925315) (lf 3522881) (lf 1135019264605519912))) (node (node (node (lf 13422895238) (lf 1135019264605519936) (lf 13422895238) (lf 13422895238)) (node (lf 13893181639) (lf 8707709969688055742500) (lf 13893181639) (lf 13893181639)) (lf 9298240007367613317292) (lf 123156241842216)) (node (node (lf 1261056275853262868) (lf 950340894765252622) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 794701) (lf 8523800679) (lf 113261241024536)) (node (node (lf 57727649128485) (lf 846764700003172360) (lf 57727649128485) (lf 57727649128485)) (lf 1663131) (lf 17248952545) (lf 8855337962174994251806)) (node (node (lf 1351829) (lf 1062937482520002574) (lf 1351829) (lf 1351829)) (lf 15638241477) (lf 3408225) (lf 109962706092096)))) (node (node (node (node (lf 1597587) (lf 1080980470345105492) (lf 1597587) (lf 1597587)) (node (lf 8389140541) (lf 1044926383753330726) (lf 8389140541) (lf 8389140541)) (lf 1908841) (lf 3277173)) (node (node (lf 13758734477) (lf 8265096218100487585864) (lf 13758734477) (lf 13758734477)) (node (lf 1044945627757707400) (lf 1153019372550635562) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584210993) (lf 123156241842240)) (node (node (lf 990895282853200020) (lf 1004406082405629994) (lf 990895282853200020) (lf 990895282853200020)) (lf 778263) (lf 8523849851) (lf 1008918473160097816)) (node (node (lf 8707709976289488486564) (lf 1153012773199069192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 794719) (lf 3490079) (lf 109962706092072))) (node (node (node (lf 11074117765) (lf 927851479636181046) (lf 11074117765) (lf 11074117765)) (node (lf 17114325151) (lf 846774597218435122) (lf 17114325151) (lf 17114325151)) (lf 15906726059) (lf 13086556184)) (node (node (lf 3288457225) (lf 8855446073854818779212) (lf 3288457225) (lf 3288457225)) (node (lf 7315496973) (lf 1153025970157371442) (lf 7315496973) (lf 7315496973)) (lf 1153054011731837104) (lf 1008919577168183374)) (node (node (lf 8191210140627843072142) (lf 1098994319501459506) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6510288981) (lf 141304224719085) (lf 900806791724859422)) (node (node (lf 12819193999) (lf 1153049057083326472) (lf 12819193999) (lf 12819193999)) (lf 876645) (lf 3326251) (lf 113254932676648))) (node (node (node (lf 13355835527) (lf 1144052852273938486) (lf 13355835527) (lf 13355835527)) (node (lf 97926681115941660810297348) (lf 6567788577942053109796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507057823917) (lf 107212987351070)) (node (node (lf 14295408787) (lf 9372026976508780085344) (lf 14295408787) (lf 14295408787)) (node (lf 1071978770998050958) (lf 1153052362060709992) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2007283) (lf 918821190502694936)) (node (node (lf 11611185285) (lf 1152998479547695112) (lf 11611185285) (lf 11611185285)) (lf 104576584825608356753915930) (lf 9445881521099733975230) (lf 918821190502891550)) (node (node (lf 7583834161) (lf 6936768482219049484300) (lf 7583834161) (lf 7583834161)) (lf 8929278100447367282850) (lf 3227973) (lf 1080980466318344232))) (node (node (node (lf 2885804043) (lf 1144027563506122816) (lf 2885804043) (lf 2885804043)) (node (lf 13893165191) (lf 8781695104366632828964) (lf 13893165191) (lf 13893165191)) (lf 140203907735787) (lf 123156846370912)) (node (node (lf 2080595979) (lf 950367283044712462) (lf 2080595979) (lf 2080595979)) (lf 925793) (lf 2023655) (lf 138550008840216)) (node (node (lf 1342130965958639626) (lf 1062937482117349384) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 6510321749) (lf 3293443) (lf 7822338308443889827870)) (node (node (lf 16443023509) (lf 1153018271159943182) (lf 16443023509) (lf 16443023509)) (lf 15906676901) (lf 3539297) (lf 123156845822016))))))
set_option maxRecDepth 524288 in
private def p17867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc09585a18bb21682103c2070b8b18942e2479b8bf21ce6312859681fb13fc27d83de80f31e7407e873900f21e6a3d0c391170901e603c87ad0a462de42dccaed16d103f607e879d02861e9c2dc879a8dcb037c01045b980f21eb41198b8d048a092410e81df0f521b943d585730b711b9603c87ad0a3e0e0c5b58b6f170516e62dc839d0a9211843d040fd8f3a01e43d68b550e7208d45af80fd0f4e0e9c5a085770f561ea428f81df0492173c31981010f4903f637280fd0f350df62e785d50c6617f42cd85fb02560d641d840fd80f21eb411a83a3171e2da41be863901fa17f42cf8086971f01e43d683a306ba0d5c0438b4917052d7e3ce80790f5a2d5439c82350482295a5aac79d00f21eb45c78b5517221e9c2bb87a917261e6c11981e316bd2e4e03c87ad075a2d043d5851f0aee1ea411481df0492173c319863116d61e6a5c7c103075a01e43d6832b06a62b8c3728b8f0f4d2d8e1198b6316d52cf659e863097231e7403c87ad02061b943cd82330a460df25c6c0790f5a173c2ea86330bfa18c42fd8b6b06ae2e0a5aac3ad171a2d543d34b8d82061e7403c87ad0dca2e345c7c2290a461e6c1bec34700f21eb40748b6b0c6218cc2e785950bea091407b8b83043a03541be811e971b295c119879a80f301e43ce4b8b890e0b6a5a4cb490b352e26296852b07bd2dc62cf8b71048d2e1e1818393062d2e1618183168627098c1894b83873e0ec41a386e496f303ac5a74af186060c4a558c39d127708942a147a38bfa17ea3cfcaf101ed090e0738b4e80f32de4121873909fa01e409ac3ab047e12242b1407989fa090c39c8b8307561ea40f18a3d12761e7c09a833d0f4601e209ac135156208ac3cd47a384ee0bbc3d1479f86aa01e6372879f00d226a403bc077001201e25c1c3ab170608fc2b142438dca039c12185250f56087c1168b47969e2d842cd442988522d1a121cb790dca090c3d580e709fa0eac2af855d04522e0c5a7859b0c662dfe2e78b7e8487039c27e83ab0b72159c2af855d04522d3c2cd86330b9e2e0c5c28543043a090a311c40f07e6188a5c2c38f07321e843d34b8383be12243d44b81863a0ec25bfc21f048d2de62b6856f0f520bfc3d345b98b721b92316c48d091e0f7a2dcc5b90f5a18b43d38b4d8ade0d4c1d58391076918b6316837f07062de2316c347073e0ec42fb862f0c5a2d343ce84d10a6d2df626f84eb07bd2dee244855c8a6f148410f85368b7316e45a64b4b87462d2a5a4c6330be91e961d18b488b73134427687a50b721e725a5c3b10bea18cc5a4c59b0c622d222dcc387074608bc10f85b9169618b4190831b0c5e16742fb8b7b07622d3c3d381430e712dee1c385b90c5a18bc2fb8b5b15ca1e9a5aec3a316b92de63d284e70f5517262ec85c896ef2b945bac24516e717ec5b8c5fd0ba92dbe2fa8b6d8c6618c25b5c3a309f208cc2a64b69874613e411e854c96cf0d1c1d84b658a9a2d8e3188b618c66173c1224b5f83be28da5aec3830b722d2c316831b0c5e17dc1d84b5b874e0e441a983b696b30e9c5a04b57874e2d561c883b896a709dc1514b518c5e18b25a7c3a5045a04040954b4d89d21eaa57fcaff15c92d2e1d1851f0b721534316862f0c692d2609583210a992d061a98b40968f13f41d5842307be14b423f855c8f430bdc3d04b4589b613941ef4b438bfa167a5a0c38f0aea0ee259fc59b167b18cc2e745b98a3e14da23bc3a708ed056e019815a8837106c20c833c80c7054420d806288e30fcc23845ad807a00820c2c43f010a06440c243bf886e2ce21dec04f028e0efc0b183bd0782056459b8b38877f051c2d685af0c4e18a42d185b902b20efc59c4b3b80b60cf2586c32706522c3259cc07f02fd2cde16985a28bc717cc2f14b358b62168a0aec14702b9114e21a8452966709ec010425f849a0c2c12f4b31869a0cf2597cb03085d188e253842e80c7018c0b346098c4618222bdc5bb0af62c4a596c6230c2109ce12982c704e5188612683ef06160982162c2c505860dea2ccc0f90b0f161c2cc458186ea0b3a26bc4d701b6160431045418a820d9c2a44b2b80be0cf230fc25304e518562f086190c3d15f62f0857d0c3e13522c2c5850c2916c631385ac8af715ec2d84b2988da2c9e21d843d06f517062be85c08b130b4c2c445b784a6011c202826e8b27094c023840504e116062c0859285a7189c2db42cd85a60d941664b259602048a591c0910c2616362f9858c96430d3458fc397062d2c762c58b1b8c46177a58cc07d01212c5e0a78047080a05822d3c6230b4d2c562db86270c1911de1c5834b076d11ce23983c708ed2c4e0a5804f02c52c46319859a961f01342048162961b0e9c1d9855d06ea0b6a585c3a706060d2c19e498d82e205a44c64b09874e0d4c2bb83b895f30e9c57c4b07820604e2582c3a915ed2c0e149828d06790a96221849282130424010429f854a0c9c14f4443888611041bd4b01820a041c0104aff8bee17ae31785ea95fb0424047431f86420c7c2a64afb875209dc57cc2ad05b92bde13b82e095eb0e9c1c683b495e703e4578c59b0c661652577c54d15db167c2fe8638889f10d42274aeb880e10dc23e4ae988b2119c1ef4ae7893612645644ae5873e0cfc1bf83b095c7040c09d408781d604aa041c083010e0dea570c14702b5) (ReplayFast.packedGroup 6 0x3b42b14bfb8206047a5fcc3750ac1186e077861a97ef113429085388f3f03ac3cf839297eb169c2c54bf3819e03c25f8c463033d2fbe073879f17512fb6022861e97bb104c208833c8397072c16e4341867e0d0c1a087148397072c16d43f587ea2f725f5c14b02b52fa607480f6840f13e4103863697cf27144b080c513dd2f962c2845085930e6423082c88e9b1bc43a64be386aa10b414d4be196a216725efc00b00e1001e2f28006811302240104bdd87e615022edc5e70bb52f6e02b845c97b300ec30f4bd784ae0dea5eac7a315c92d265a48ae497a7103c5c44b43867605022e3cb890ab9021e2e385c5168618dc0434bd186fe0c76080823b0a460c725e7c2ad179b06e416d4bcb814e04a25e4c0670b312f1e0ae8bc58bca16aa5e1c3fd04dd182e075860a9783002405b4bbf8f462eaa5decaf902452eee19b82a2977309dc16d4bb789f6133a5d8c04104d92eb61bb82ce974305045c9c0a9015e00825b2c39d16c32d9c1128ba09673159c2928b0f89fa1572584c4050c3d123e11b810107251236247848d16892c1e19b82e295f3010413740b18162167a577c39102412b8e1c88b08931b0e441a887ac900b00ec038460b8202182a401c63701d20c8a400c03b006a0b323ffc08301411fee2ca87f996222db4043cb61010d18961c786248a930d2c2a44601869618023fbc43107c210842e6c4510b9a181a3f5c3910c4d1d2e01b8070825f08f40978b688de308ec221c10117510b6622182d9056918ce13b82dc8c5f0d342a44629844a151a097c639168604ba313c3530aee165a312c3530aea165a2f5cb6f17550c3e18785eb0bee2eaa30dc0ed0041186628f854c876b08fc1da46178656167a307c2ad05b5182e291823715dd0d7e1f38ae08427084c1af42a7854e112c167460380b20cf2300c38b0b2d0df61cf837c8bf70e7c2fd44298ada10a20adc3f102b517ce0a48b388be305bc4c643a582e62c3a096c3a50259079e0a681e682c705240b1417f829605fa12ec24d04b90986126826082b3051c0ac430d86020c322a6c3a30a9904a61d28128825f0e94097454f8746153a0abc14702ad177631485dc8b4b18a42d245cd8c52183a191c6250645160e317858286bf18cc1af42758b9a09d22f7c5cd0c3517b62e6860a8bcb17342f242ab8be60aaa2c8c6190b21179e31385e68bd3189c30b43c38c060f0a2f3c60107850d7e2f7835e8b0717c41af43238bda0c8a155c5e9055509d62f38274800f160c00346218a4604045b2439381d604ae1d2812a86270d341c983128aa30e8c2a845fd806218821dfc14b077d167e1d68b0684d7094c135427184a609c2267c307099d034e18480d282c3053c0b0416782a2059a1ddc3a707750ee61d383b886330c0c18c431586060c5215ac257056909b6129826c84df094c13742dd87520b7216fc3a905bd0b6e1d482da85c30ea417042e387520b8a2b2c3ab0ac915761d5855c8ac30eac2b041e982aa07a209fc3ad027d158e1d68ae282730eb409c413d875a04f22afc3ab0abd0ede1d58562876b14945c9418582a60612036c06d07220e9c1a983b70aee0ed21dbc391076e0d4c2cbc3a707690ede40083b705fa1fda1dbc575100601e440081dd03c60d4c2cb83b71759165e2ba88030ade201440086f102861d2c3f580e707461eac11e863905f20bbc2fe87f90ff6167c13b8af9014604ba0a0c3ad02810ec61a78317872e0c0c071831680db1ffc03686f1073e0d1c401838307621fac07485f90c4a165c07c8b8d80ce01e218bc4ed062d16661a3859915c901b60368b8c8ffb0ab4167406d869e1ff4378807917621fdc03683470fd62b945dac0e90b3316642ff4bb3885a14725d8c355171b1bc403c83470a921fac3fe80e915ca17e431285971715117601a806e88ab117422a85448a930e5c18180e31719115622a850088bb11742778548975f172c2ce4b2d85220cf21dbc3a7071a0eda2efcb2d0bbd2eb63fc8473089a28ea5d5c39f07612ea61d280e702552e9e39c80f8967b2cf41244ba58b9e091a5d1c5290a4e0f7a5d0c3790a8d2e7e2cb86250ba609125bdc5690a4a2dea318c633074618c42a64b7b87562dea5cec6330c621e9a5a5c5730a4a0eac27e8b7a8f4f148c3d3431d96960c7418d8aee82770eb411f813a95ef0eb405a8af6861f0c041874b83874a2e0a3d2c34f0f492e6e0ed82488aff001c2f9857e8f3b0e943ce4b9987e60f7a5cbc0e701ed2e2e03380f8810f0e9411e8086933b09dc5c5498f937a263c0b6899c81f713a42a140f381f60c740794b958e72174a3d2c3030f490c4e181831297270eac2b384fd0abd1e9627387a4972315cc25f4b8f8b9e09225a3c22d01ce2d1a5b2c23b15df0e8c57746e587462d92072c0e50dc92d561cf83830a3e2d52577caef02552e362788316970b087c1224b8382562cfe59f824897032cf41234b2186062c822e5c62f0b95170e31985c296f31234280c5010a060f7a2cdc2310b362de258fc303163d2d861ae8b688bb30e9c1a883b48b37166c10f8b608baf17642eb4b67873a089408f4b5f80d203e22dcc3a5047a16e25aac54d16de0ec25a0c3530f5b0e9c1db47ab8a3e2da23d4c06901e91e9e1d184f9047215322dcc51f0b72021a3d2c395062d17ee2e785d50c6617f42cd85fb170204aa3cecb6701ce)) (q (ReplayFast.packedGroup 6 0x2f5e1d6810317ad3226190855095db08d428f854f15da2ea2643c4870a4a30ca4d3c3530722165a2b5c10302790e3e292838f0ad6150a104c4f9041112ee0f084810975088e11189a6990b050c2b14c51851209725c2c22b17092cde1a9856f07712c1e1cd846b044e151a186c33f06190b0e1618c50937b054459b4389871226f2237c46f0595139e58383b68627139c1894c83824e0ebc0a242f182022db4588852305e118c61d888d6868b0d1419f88968aa318c42e742e996222db42a7855106ba0ba2168c25704a60b425ffc51f0a710d662ca8739162217e45ff8359175110ae1a38c64884b10ac2124c61807e3182212c42507bd320623581a297af0c145eb45e185f60bfc43445918b221782186c37f061931fe0ef87f098fb0ab416f4c3b815a30ea63dc5dd0c0d31e61568bb882b70ab40ad45b38b660b2a515c20f145531de11b883494430ff430f4a15942a05a45104c75804a0fb45704b978bf6091a3cdcbef172e0d643cd4c73977e1752578c0e51641260e4c1861e87f70ff41fd8af088df0ff42374c71846e1e72637c37702412cee02f8b3a8f3b0e0c3ce461d80a600822f3c5e70c39021601a808498db11344164c6b84262122634c1df048d2dc61f8815c8107020c15a412b96e204aa1ddc3bb090e0d941b382db066e1572125c1d9049514de1c3853694ff077c0538a7e96e72dcc6324c678736027c0904c6587062eaa094c0e702511156292845493ff27844d480b913fd318e0ec87e098c306340424c5f87fa09aa59fc101045a2cfc0964447888e0ad23d0c34b0f412cce12a8b3284eb058c13a85b498bb0ff41f9829a98b7077c4554c578ba60922586c48b09790eee2b8848707762c342cb4455844a0e7422a4b7b86ce315a2b4c52508ab15a422a8b7a8b670ddc091457f8afe16ca62cc10706f5315e1bc81229887106c0b3499b87b60f5c12b899a9613011c5844bbd930609aa18cc39706322c846218bbc98ab043c1bd4c53829e054c0ce421b8202148410d4c5187fa10f42364c4f887e11b2626c05300dd30b620181951859312e0c4808498931004623c0410c3d2f2e0738bca96d30e5c0fc8b68988b06642394c4387f60ff418c40f7847a03da042c0850141310625481cc96d32c845b44c3f84fe0b8a61ec48b05c130ee059802088af115c1ef4a858206158c09e8081150930e6110806c986f0ff45f64b698b6e0c623cdc79b17fd18860738620968f087c5a3479f86a22d4a07bc0e901ee1e7c2ca835d16da2da261ac101045a2e0a18ac39106960c525fbc0990442038408d4be3820e024c0904b6784aa0c1419e416582ca059a5b0c1070566023a29ec39d06f214f40904765845a1d92598c2a3053a197e1fb861e8b83014c01a8072878717041e141db83b601e232ec65d0cbe00822d6c22516ce03742d68120952b038c08f4a8581de033c0104765845608bc3b242ab87122fda097c0eb025d05960a8816482b30f9c0ac425184a20aaa13ac24f04e9267628f8b6a81570acc055415b875626720a3c14702b529fe5b8812c94cf0c0c59842d986f6022c16c4a6584a60e5c18ac0e3062926f610f8bf6934f13a42a0498f868e0d0c36446a78d4e263c0b9817914cd266e297837a89e30e7407184f116c11c862a18379023d1a9e4de8a9502d629fa2f8c721134e17c4532817513350bc611d854d05d30c8409542c997c60b2417482e505e21aa2174c6b105d21a9a164c25304ae0b22537c5250756095c182839d02060dea4d3c721134e29bc0b58a8497c7094c12a8be2986715b45874441881e11041ef4b6f96de1e9a618c5230a9909ce02083fd04e51206242848107bd0e960a483a4954f00fc5534c2f87f230b601f816098570fe4610c03902c107d609081f50239078e25a81e2966f060c0c081651842059a486c41702cd0f466118b3707560eb4120890c82cb0f440b280209853015c0374c27882a059a612c05700a6073a59bc3ab075a309459b82390ee308dc3b84b37984a0eac1d6875b047620f248bc3bf166e0572489c415121f015c0b348eb886a05fa473cb15077d2396472891711d605ac48948e591ce05a40b788e491cf239c0ba890e95d710c4228460b85ae2baa109c4f90c1508461088212984b08bc1d583ad045608b43b24c23874e0eb40a24c2180320f7a608c73d04761f223a3c22d045e1d1a026c04d1821307e03f817e983b09040e94c1b886e05fa60cc49d080e108260bc04f18213056027816298270eac1d682409823102c0b14c0f88b60f7a606c081016d302e17682ff0fb508160b184210bda16d2101c2050642080a03ac35500e930260128ae0980f00ac5704395869e0e542738af0815702ac57e4a89852e0fdc01d827093570fcc1fd851c93270e6c04f8122930b00ec1fb829704dd260e1fe84010a811c86390817702e205ec4c147218e4205e40b689928e431c844c24995935605e40b6899493572a240b589aa82b305b40ac4c0582da05c45364aa787fe058252ec20f154d1c860b98a5c8ac30bdc17f87208a0715841db85031711300e21e82b498030d34151413f81a60082092c03d00820c52084c0ed027e04f407781088237046c1b4812496f32e242af8b790ac12ffe1a38baa97fb17b42d54a23946628d41078a2296932d241c94baf966a058a10bcbaf042d2f165e2825c81db) (q (ReplayFast.packedGroup 6 0x2c442d085f50c760ec40538127089a1b5457286ce889b148c23d854e824f090c58885f50762029c0938ae50d9a0aae16486ca824f1b4c36882230d01029e1168127062a080c00e801905561b642ba80b7014e090450242ab86a60e9c12185a10c76049c291821305562f4a1c7c2530d9e0e5436c42ab89e60e3c34b420384060aac27e83a18022007c00e801901e22d9c5a3865d18e6199a155c20309fa0eac00f801901e22f4c5b3834f055608ac2a4866b0da61d5c36642ab8a921a52101c2030c961a3c10182a9826a084617f824a826b13f409a4203889a192c1018c730206087c1a18b850ba2174c5a887390a6e2fa418580d504221a0209ac56d02690846129822113262b1c35a856d05561b42101c22b01d2192c18a844d06860c041d08a6f02061b4c2cc837f15ca2ddc2fa85f90bfe08742e187390bae15c45f4824901aa264c35c82a90422080c0b7867a8c970d4c2b783b8889b198c64e844d0c9629bc3664663889a159c2b786cd0c971b24639868a889b0d3c5324315862a1b1c360856f074e0d4c27e83b917a5112e2688536862b0c5433182130d110c563608315193e1b1218ac69d062a2e9431543158d3a087c18a86bd070e2ffc36083530c96094c00880190722112c36185770bb22bd435480710d6201a412d89b888971b041c8844b089a19f4358809f05a10c5612983150d83192c34e86c1068e2dd4363882b0d8a31942fa8ba596da2674344482b8d822dd4363882b0d7a2b942fa8b6d0f4e1a225bac6c10c961a745ba86c518e61a225bacb7514de198a5bac64b0d3a0404116879d0a921b12118c2310ead2d9e1d3835316cd115e22f845696af17bc2df43e387c60a2412f4b49830e3082090c39b0241255605d8954943f25c44ba820f12ed04765d88b75023920ae12983948c33319418d8618904f2f5431c482181d6077c61a456b8ad603e23f9c6250dff1fcc37f475782022d222b8c6ff0eae209c1d8882115ca17e439c8b7300f10eee2b883ba810f03ac04382088fe71d5c41387f315ca287a3f9c5f90e721fcc03c875716e6209a3abc82b00da050c3ab4b3585e22e92571cb35009920ae5ab8ae310552d5e17e8806931b0d4c5ab480d869e2c7a403c98d100e2b8c4064807931a0be44038b41871a2d02604c51f043e08bc5c0cb810a9d2cd659a8c0898a3087c5b147a986921ea25fcc02718a12f4e00c801f01e22d9a5cac4fd076e2f4c2af475780f21bfc3ab822d0d26287e1d88820941b28340bb8a1e96ff05d45064b75808a09b25b9c347169f03a45c542a586f6149415245e987ee2be223ec5e908f92ce601a8c4c84bf00c412f4b2180aa01ba102c16d0812013c1024af387ee2ac6020826f1642187a238c4b508e1217601d8bc290b70cdc28e4855850601c226bc30b0062135a31ac1d904910c7e31a859d0a460c7c5a742e9846a0ba45c74851863603e241cc34d00ed1d2e3a58071006a04723f8c61b06791ede11a82f116fd1d8610f8b73048d03ce5ca80f289cf2fe42734705871a0b2a348c4790a9d12362468b38871f08bc2a6424b876221441c785ff0bae092a2a4c4e90a4a159c558438f871e2b9442a424b8496216c41c86910ace1522348c24b10b613a441c8ab10a4a152642e822f049207643db438f8496216c274854902860e3c3b0454984962d6442d438f8496216c112838f10ba20e4117854910a21c1434987b68ad71ce462b424b9072087c2b58691045a1d840a1870510aa0e0c1a38bab0bfe175c12587b68d2315ac41c821f0d22050c42a870507060d1c5ba8baa8d231a443b0469381ce2bca348c705168e20e22b5c8390ad621541c88b3710ba08bc10f8691048232b452546918ad621541c886910d26040c3f88bf70442047c5f180dd0c362e4c2cf456b876221441c38839043e14c43488693075e0cfc5d585f50bfe2c442eb870504861d8463f82290ad603b46548b9298ff20e41238c7f04422954525823f0af132b611087f0995704043ce4ca997ee1fc2628c3e518a10016205843700090f062d882d316260f042f9429186660c9c19c832d17ba0a4421744b987e611b2214c42909710b8e11f80b50aca0dd41bc82e306720502095c22d0255329e0158ca5886a01f4048817f8b1205fa4ebc9d7017225ca58ecb1d0121020e041837a882310445ee8b0315cf0d3c1384acb95ce2b2c2508ace95e7019c1a18af308852f1e5e3825c994700dc6264ca187da301a5dfc44d103d2a160708a848447118c2b982228bcf0c6c5df44d58bce135264fc3530aea0ee264ec35307730e440a183b8885310a42958c3298e70e0c1a38c7317092d0e2358222813b2d0c2b24097812e0274010457b8af617ca1dbc4fd076d13661f784d8983f10d460f461585760a1c12e44d98616097c30a84d88afb0c2c2be825e89af131406684d699370cac64b4a279452292c1058215144d311e1fb8c469453082c1078a289933105464bc06302ce018419e4bdf80262f7a64ac0bd13ad002e009800b00dd098624c8aea81b7098406d41e7898a079a2dac5b50b7e00160b1800502fd2d7e1a48b5e9927040c0a0459181c20264091412b820204aa130c59104c12a1e0b58175150d32464d98289158d323e00e80110141323600d800f01412ade24f849b156d2a160888a8499170f84204828b094210822d7c5dd0b5d) (ReplayFast.packedGroup 6 0x49e0ef812690e3077c631485b890e30ca1fdc30307f62ca2424c2dd00391bc611586f0908f08d459a482b85ee0bb4423481183562a923fbcb6f15c91f561fb842e8f3711a4607478d87fa0a7a3bfca07149a0c2c5294757836e2aba316c491003a18b238ecb89161d1bc65cf8be88db3278406189d28daf1ce45a746d386ca0dd42a144d5845e087c26a46cf86ce0dd416546cd8a46148446d454f89fa159207dc54f116e03ec45e852310e208bc38e88490d970d1c5b586c901d218dc39c80cb01f103ee43886cb043a087c45d85250ace0e7407d454f90e2153c45d821f0d95153e64f877f0a9e21c2365c6cd116e1b2c45e854f0efe04d417f88b88d9b153c3bf86cb117a08fc0a188490456292c11088108d97148c5b188488a9f31ac45e88490e3a208445c86cb116e153c63988ba8d9715b44d3454f990e0bb445844d58a3e0e0c1a38b5d18ca2d542fa85f709ea13dc5b68b510a9e2ffc1f4843109a91b2659e8b6a8d8f076403382470dca174c190831b174d1b163d1842a8d8726cc53c817915991b06193832908391af612a825705b6007235dc32710b51206245801d09011ae650a8a3c842f148c080823b042e1bc2358c423168919b617f82f70fa90c5618a8a270cda083451246a988d60b3230cc2470b9e17545b687a30c3117ee080822d0bf609122d6c35509fa15b45d940b18206186c05885ac8d4b125c575469d87d600b412e469b892e1fda34bc6970186032c4b0469792e603044f7469587ce05e4570468787ee2c0c573833c8cf70fe42174673803a2de4249466d944e28fa10acac1042a2af2335c15102a6073210ac2151549107e20f89968bcf0fec23644d7820231c2237c1ad1549107e20f8a8a887f11bc239441f82f22982144c523045e091437285e70ba907fe483894f061625320fec153060e0c1421f8b9883e70c0c19683251442317c01d82a28327083c497404f807201ba026c04f009a07cc488415d98f61082027c28902ba0134488804f123a111c493853303f224aa0aec9010326013448881eb12360dc40fc892b06c6151c37f804f009a057448841939202013c0268911060609cc49181eb03f2246c26b892a82bb0c0c26b8923013e2c220accc4d1852073a027c04d1222056401c88f1009e246462680bb11f10566336804f809a24440ae8193123a0654478815911d2013c0f7891b041619ac490404f809a2444027815d809a24441b9836302ba07fc0fe8c2d02450576495815d051301340fb891082bb0134488837306c605744928c2f03e6048a0aec901009a244458b8923061605644748303065a0c9420f8289054220220acc04d122207e449581f7120205646108b1707fe07cc0f58923124e247448d853309ad0566026891103ee013e1b98363032a064c091404d809a19cc492815d120200dc6518c2911f224540b68409009e2ebc0ac415d82ba19ea12fc03b144105760178673124a0f9c0ae85a30b62097c4918687122a19cc492840902da1a5460a88f88d2b0134345c03b18991a1e343804c8d130f9c0b684090841097e0178673124a0f9c0ae85a90bc6013433e825e809b013447480cb1231013649688e9004a1a240ab85a30b62013406088f8809b06e40d88929009a2452344c8e902f2145c492468780ae00ec037467d850601da33dc92d0a2224aa33cc37306c6048a339c517125919b648c88f1018a23a2335c0b9018a23e40da89188c3b00d4182830901021872334c39b059d1996572878c8cc70bec17f88928cbb0be417f88908ab70cdc2ad82da8c830a142b844b5896a311226cc03109b118fe19d8c9a8ae300cc2b844d787de135a30ac3eb0c29097e1f7825e8b930654617444783362a9a046c08d088d16b61ce85ac8b870d1c3cd458981c62da22c3c1010706087c5cb457d87360e5c30f457187e22f140a34553808209cc1638c01178513ce1f7857c89cf158439982f90e3d113652d849914b10b8e24882e2813b08fc24880b509ce0b8c2a9809c87430d54150438f80d225ea093c47b1701029e31f806900ce19ca00ec0a7003a049c3504315949628a452042ab82022f2a101c20f1491049e18a82e7003a0c5434d82e505de1a9200ec01d0c820aac1018127003a0d4c1d38bd309fa084c32b42eb8b1223aa155c01d014e193a101c0a7003a193c1a983ad060a0e4408183b9193e15bc4cd4127803a18f2053c2ed0629007610180a7024e0aac10f852116c6004400f801d00320e8432e84f30c410b961a9857715e90b2623d81df18110aae5a3866c824f0f6c10183d7014e14c4297831517ae0e441cd81270daa0b9435d4127862a080c1ed83d7014e14c42978bd70722087c290812716c61a3a093c3db07ae14c42978bd7073631cc1728686814f0c5410183d707b6029c093866b0a5e2f5c1c8839b0da60b9435c4127824e08bc053831504a60e54155866505d6199c57285f516da1134164866885d70bbc33482230fe50aae093822f062a327c175863b0bfe1e9c226868f04a60e5457282aa85d7049c2e485870bae094c1ca8c9f131e08bc175868f01d2092407c820902de19e2175c253072a08bc18a82c9071e18e43d18ae505d61b2a1c7c7a7089a092a093c0a7040619b436c838f193e1b5457285ff0bae049c16486d6824f080c093822b0d2d049e0ef8248814f0c54101822d0486)))) (q (q (ReplayFast.packedGroup 6 0x2abc0038205004d001e53c8aaf000e2b340bb802700060adc0cd400794f22abc001802701420af45578007151e05a415b82c7158e15c41418622800f129c20783f30872054431181c9000d028655780270142081622382bc8143009c5578003056e29e40508acd02ee066e06489e502c70b1c3208ac6814329e45578ad3004e120c00182b701422a3c0b480c913ca0b1c0b18ac7154a15c414182be82c7064403c40a19226120a03fc039189901ee21a8be50b69009e2418aaf0006200462683e2800f2bec0e386728007081403d800700060664013803508a1000e013800303362abc01a807e8007009c5578035000601fe050808107c5000e0138a79155e00d40c88093154a01fc56684a502ee000c21c8471050611d4563825304e60ff42be82d9151e054402b841702c62bc41ef84e108d90b660bb800082c725244a5805705b20f8a000c3e708121a2430286070b6216940b1800115c10b660a884171602115c57884c905b111c60bb885d158e0a1423a4003959a0f9c557817715a6130402582831832181430382d30b4a306c0018ae080ff06445528985158e11c456984a700fe012c141898508ea2b1a238c471050611d403fc16900fd11d617b857088e300d415f816900e6015c54742bf97d6168c16983bf0b82280a013c44714f2009c56683e70d8626cc24181991292252c6478c8d057e0a7c02083fd0aa615f43ff827908762e8c23a42bf85160ebc025878d0cba12ac5638ad3080e108430385dd05ee2fe2013c483033225244a584b508e20e74593810b14a9001e03d8205000e00d401382bf032a114600580a0857f2b4453c82bf08a22b340b68bdb151d114653c83ed130a2b1c01982bb08a20a0c5e34451930a2b1c15d803518962a9421a804b0b8212542578a0308a2239c56942bf80f20784336402780f6001c5688205155e009c15f85e9159a05c45478057009d17a62518035130a30ac563818d07d60aec552843508a218341698c1f097f313450142bf857e130c33642bf95a22614563866d057612fc176848b0fa1009e557800714f2009c0bb8169159a01fe4898a8e804f2b445578a79000e08140138283094601fc563898509860afc17b8812857f2b4453c8aaf004e0a0c0cf82bf07c7030c50142bf80fe2b1c4c28acd05ee1a6c493407f857615c2013cad114f2009c261804b85ee198a013c985158e0aec17d8570800f01ec4d982bf090606542e48acd0bd205cc6168b17151e2b5456381a703d607dc126802703622a9455e8a0b1406052c03f80cd07c6012c00345e9832a01e2241caaf019626ca15fc9b3040a01ec15f80cb155d0afe15f8ad08583143419e42bf94f226cc4a582bf158e010416086c302d617a4149828d151e2cc420a863f0a1a299a160c04107da26cc63a85ab0b0a0bdc17f8c4b123a114215fca7907da26cc14382bb090615c42f1816b0c262a3c13081b315a501ee4f2807b158e0afc1fe887111e20b0449048f194f201ec5638871130a2b344f2803b040a24841f389e500561d5c478858b0b4e2b840b68c29151d23c617b8090857f01ec56388f1050627945688871130a0afc56684a107c224445848921080a2d2455280e3005301f421a8a0b08a200a45914911959a2b4425089e514f224445478925034a130c4094925817a2492488c16d0d122ff4650407b80f62abc15ec0c913c901ee15e887100f62b44386c3ff0583065c610407b91e20a0c4f282bf0582178c30983eb1222098403e807b15a61c3455242bd93ca24844f288f10eae29e41f88283057a244248bc917140524460168910924f070c56940b9817224960d88a0292470a1412e492181922aba48ec4351549244658e825c91e301dc43848918372280a3abc07d00f61d5a438c9b31023031c4f2478d87fa2be225cc46d09721e323abc81114051c360e18a028ddb21c444281dd0f850816478875704090bce43982e710f9081644888f105e61bb44918ac11222280c10280c3155d1bb644488370e1a1e9c31b8739076222041a18b4f0f8508160f08205036a2b04491806c840b0784501806d12462b040d78a8f040a1bb403b89b300ce2482102c495050610b4566820514f22c5c0fc81f703d62b1c56a8a0b157a13142794911826e2952448c8f1026a0bca376c0770dda24744d942f391e20bcc3abc14314a90bce48888f111260bcc46f8523110a2d8c12542f38eae0bcc4484757912624944918ac10eae2bda179c2f30cb9249617c8872924708bc11588589223244445f82e71195244617c8910924301a43e6491d80d61c5248dc0e703be04aa48cc0bd13c924560d98a8e8eaf077c3ab491185de22ca448c2fd11210e261c48be10485241e2e88b51071123c64d388f0920308bc3c248f991f208ec116888c91f31db41178796916322c412d880691e3051452a47638f4e1d8a352c16f14d1161e1168586810f08f404344298ada10a2279c03109e5164611085908d3b0f84352460b8936182a31fc3310c7d1a560b98c8a8c2b009434a42c185821a72241c0270c2911fe241847f090e00741ef4411878a1042214c6bd085108161f38204863f08ec18f4693845a1a4a34dc4070d3523ae5f389d7017e2552474cb33054522f605d896a9177184c228484783be211a45cc28f00e522de109885691632efc37f46c984661b22449c4fd05c5) (ReplayFast.packedGroup 6 0x88410e81df07ea04ac3ac43f583be147c11787b7170211ec3a742a7823a15bc11083e30aee1bf45a08221105a050c1d8822107221d5440f8301070e0a9a08ec56f04420f8c10e811d16b6050c1fa81df0e021edc36d43f585f20e3e0ef838f02561e121c7c38f18d2173c588874c871f08d4480411d8ade08841f18577043a04740a183f4823b088437e822107620ffc081811d0506201a08ec531044211cc1c8811d071d0ffe10e83f591f20ffc122438f9026201c1fa853111620e3a1ffc5cf105a0bc43aa4127824e1b821fac06912fd0fc6196860e87df088437f412b81ce04aa153c10104760e8c28f821d022a2ea4178859d0c56160c1538bfe87db0e8c27c880313390f9606180c912a50f8e11087f28783031c4e643a58722050c642832b0f590da61c881430c2e1eb219bc0c70182272a09fc0931602044409f4191864e0cdc4d5408583220212175c07708ba0d5402c829a85b30e6c2d9425584aa095c4244033806624c213ec2db0ab609f42e342d785ee1ef215fc2f91185009e0138a6d134a05e45554161829205844d242bd96ae182a137c3e10d2a10d42e6426198ea2ff434a424d80aa180a102c50d0a362c84596807683c70d9c2c041c986d22eb20d3c2fd0cb9066e0cd8ac3051626b20cdc285050e26ba0c3c41f030e05b40b98988830f29d44d7816b151505fe29383f50881058606089fc80fb101403e415d875a1fc20a5c61b0b3d050630d81408293032c0618966828f13340f440b9813e30ba016c0b7005a2caa050c32f06e2157203ec047076209c201cc589161100ce06488f4805b016c05b402b826e0512014c94712820c2c482400585a60012013c027131205ec53a402782ee05d44d74023850609ba003c11702160dea001c0070046000c38689b3088e2042001c027000e008c2558003056e25244a58a79005200ac4d981b3151e05b456683f30522188c1418299052e1434563833d02c200cc1f8825d154a17942c7802d01422792016c035164100ae53c816b122900a653c8023004e001c00182b7005226cc0b08aa5005a279401580a10b16169c570814707ce2b1c56682970c4500b60d98a8f14f206640dc8a0303c62b34204817f0b5e2c4a014c027000e03044484023804e001c00182b715a2008c56683e1005a279401c807d13660b342508405169207dc0148aa480fb008c5668003000e009c568802d102100e60118acd004e001c53c803902da245201cc003000e009c5688023159a00b40a489e4805b0f8415b81ad154a052c21a803914f206546168b1715aa2b1c12681b3151e1024016403983662a3c0b681b3151e10240d68aa5086a15ec448402395a2009c0038003095e103c01c8a8f017227940c3867b02ba001c01381ad154a01f400182b7004609820c3c003000e009c01c8a8f0172279456882b714f205846538aa482c3001c0d6802682bb26cc14b82cc82930adc65085a90b1a028423740b9881e12bc56885c914f206b4552843502ba05ac4d981b9140617cc2dd80b9006605220aec5c914f206b4552840f095e06e450183c10b4631d40a389b301732b1c14b87d48073009c0d98006804f001c0018ad3004e00e438689b302c22b3405c8a8f02e6204420389b3056e0b1c5638c9109360f940ae8bf88173001c01380390e1a26cc22380b913c90586003802700720ffc0cb8ad300060adc0b08b1700862b1c505824d030e2a940a58437034e2a3c20581f903d62b5455e83ef0335069e01c80070b9224944f241878072001c2e481c882ff0f9c15b82c7158e00cc49141638fb6024617f87d8807329e40138003056e024456683e702fe2a9401c8a8f02da058c4f280a117ea301a0b1c2b702c500e6013818713662b4c21b800700060adc5ed8038830f000c15b86150b5216342f180a117f22b1c16389e4812329e4048802703c6001a01cc9e50eae00e20bfc007004e06ac5018185123105262d38b708123009c569800700060adc0cc818b13ca2a943ab8437007305fc050402d83ee07ac1028a0a804f2b4c568800700060adc0168acd0d3a183430882d31636009c04889b30072052455283bf097d05265a48403080a2b5456385fd03ee282a048c02715a6000c15b869d0c2616343088b1b0c1a16c45fc8ac701220e945474091800e000c15b81a7162e2a940ca89e500fa008c048402795a6000c15b869d0c1a0b4c2d8800714f2009c55283bf140606c4547816d000902860158b18804f000c15b869d0c22169c53c86151366182430685b1092e009c547816d0d12305c0a3828314062b1c0298804805b2b44569800700060adc05085c907f227940a489b316922a9403e8c1b0b7a1634048802d158e0a5c03b4149800e17244f28ad300060adc01182bd07f210c40d38187151e058458b81490816010c5638a0b049a0fac0fc81eb15aa081655e819b8bfa13142ed40a195a22b4c0038003056e29e405089b3033627940158205057b3294552426185d60242102c003000e2b4c56880a11366066c0e4c9e5035602f4501419b94f20fb415b819b154a07241f685c105060a5c56382610066177c12e41c994060efc58a8260833729e41f68431056e06ac0d38a03151e102c24c826105ae11f430640a194f20fb4569800703362a94050802507da06c448b419b87da009c050ca8f02d62b8a013c1a7000f)) (q (ReplayFast.packedGroup 6 0x191c12d89b900d6029a00ec01f00320c4c1c880f1062600741c883530752095c1eb83db060a18943d682550a5e001a078c4fd166e2d9c0a180f086fb0a144db431380d20df436882f706261ada1bec2ff00d20df415382f90d690df635081df00d21a3c07483d7079230d411586670492173c1898b6d08da1e9c53786d4854f027c1534349876203ea189c25304ae0e6c04f82ca85a3147c36442a787360b420d0c1db034109d60868aee844f089c03442558346043400e83d70792095435e86250916070c0dc846d0343068403441a384a6095c382415b848215e408e8a5681b3027c0344079803a122c35e406d834601a60ed806d01b21c04036806905ee0bec17682ff0dea1bcc37b815b0df901b60368313045609d418982a700da01a41a486590cb631cc37f839d0ad201e21a4c0e900d20d1c1ac837d01f2032c12442a784ea01b41898069076a0a9a189c27500da01a41a383130dfe31942fa8b1104861d2415480688627152413ac0d90fea0364034827505ee205213ac06d00d209d4153cc730dfd09d606c806901d20bec407831306922e342cc40f7872e076c54a40d981ee036207fc1db054d03de034833f06fe2eac07f85fe80f30bfc3aa406980da0f0c07b806900f209d407b87eb03be1bf21e1c3c300f109d63db87f280f303dc034807902861fcc28f821f16c61d2203ccb5b01ed01a603c870101ee1fcc10f8b4700f203dc1c8810d0eb211cc403828300d2100c4bb407981ee15bc03c412783be04aa03cc0f7024e10343a480f704ea01b41d8834906861fcc5c285d30e722d3c03c440d84ea01b41e1c0f7168e1fca13ac0f700da192c36d87f30b361bba123c143166d09160ed811a825f0f0c10340f781ee01b411587ee81ef01b433f812f0d0203dc22a86ff043e1bec3f780e9048a17442e98b510e722d7c40583b10b5a112c1a440f7904a1fbc03681df01ee091c2e987390df601e45a7834301b103de036812f043e03da097c8290fde1e9c31d80ff8bae01b4117863500f101465a78051081a09d207bc5490dfd03661d8834881af147c1a18301010e0fb407b85b9025e014420680d701b203fc2bf8c148257087c095447382861d621abc2f10b290d260368357103a1fcc08683910df2087c23987510286040c403811f0692035437887ec88e70d5c40e87f3168e1be21abc06d06ae08ac3f643578df20d1c23985cf0baa2db43d182f705fe0bec5d580fb103e20241768357102e056c63c8691104511ce2398751048a087c37f8475076a208a23ac6f90a460cd43f6447388e6208c10987ec88e71fb42a486ff09ae1be221ac4a5086911c61478295067911be04f8c8088a326fc0b58a968883126c24c8a7d152605ac4dd443f956e2aec2528ade886f10dc5598499156910de250849b157110d624f84a315b90abe15782ce88630d9463741a78096069c45282f5117d079e04981e6883f0bdc4264217868605ea062c9ff042e02fc06289d2882f033c19e440b91c222dc3c943f59552083c54d43f187020dfc07d43ef8ff62d3a153c0e3023508f652e8abe82f71e9c36b863682eb0a9c0ba896d02f6284a103c23d040e2a1c352423d840e26440b4899e840f26a45438a7081d703ac11e82070f5505d6153817702ea25f21f1c2290f390f0e28b85f0871f142c28b833d00c626545398a5f02e6261a1c3c2ed0fb900060b68000866b08cc36542e3866a18fa100c1db04010896163878c844302d400e8b9283b708940ed421d8bd61e9a0edc3ef043a076c08682e3071d087628f82e3021a087461c8221070d0b8e110806d03b60b8c0368383043a0a221dcc2ed10dd0e3e1108828870f2d8c3f7431f87621e8c33242e38fea31cc38041db87de0e1c61c81db021a088437d8221021a0e3a0edc135070e30e4171810d0442209411081db021a1fbc10e822b048e173c588848f063d0e3e5a3875285c708841c3810d104a088427e8387021a0b8c1778818870f088437f8c39071e08841dc821d070e1b6a1dcc383068e2eac2fa8b11048631cc3a4438f826a088437f8c3904420bfc1258c730df90e1e1c185fa863f0434110875284330c041c38582842f22f44af413b82da267a093c3b90286040c195813a821b04344d3411d8eca049a08ac7a70495043661c856f16b60f8c2bb83b1023a08740a1810d070e2364398891b0f1d04360868143022a0f8c2bb8225044204741c8821d042e0fc410c875918da148429c862b1622090c38042198e4a0e3c4624217843a1d64080822d103629fc416411d844a04720f3c18116c1047608e85770816087411086db108e1bf208ec35307221eb410e811d00ca15dc1f182210762079c2058391022a04341fa41e7845e147c5b180e70202188410b82f1063e211c576831b09ea13dc0a685950c56172c341881f01ea14dc10c80cd09a6079c21b83c287eb08bc2a583f507e21d546348907071d0fd61fa8754881704741c8814308060a0c11088068807040c20180190e95100e081874b17be002400b805302950ffe447876f042620ea153c973147205e4508423b946e276c0628978824f049c3b8883c824f08ec093411d823a30e2093c2390eb50476110839107c614c42bb821d0ade04741538b5b022a050c086812707e30e9c15687fd087e10e41f88b26824f0ffc38081df045e147c3db812687ff) (q (ReplayFast.packedGroup 6 0xb5c3e14227888a10e403c41ff864200720f8c0d90039064e0ed80e308b503e60ed80f883230dcc126827482470c24003407b844e0642019c1db006501361f0840900f500ce019830316120dcc237403383ee00cc0ed837306c601344988195024501360ff803303e213142528c2d03260132019c1ff03b60a0c0a784d305a60134019861d088e0c2c482894111fa250c01883eb04b90c2e02681f1041e030c47d403383fe07c4169804d0192075c479820f00650b4e0ed837306c6129409141ff85a607fc26284a503b607ac0268947041e24fa12ecc1f0b762c6c15d825c85a7065426241ff898a0a0c0ff89371206076c4988447127214cc26c41ff898a129402681db029e0dc41968363064a07fc4a084470a8e25341f485330616113c30682d3183e23fc30e829c8617077c0ee87c683ff13140ff81db029e0cb4192829d0c3a030c47e41ff898a1294026814f088e0f240ff830b0a66134c30e88f7183e16fc2c282bb086d12962558c6087931314255814f06de0c0c223818d09a61874266863307911126049802087930dc41b7830706060cb41b1832505360f2422484ad0b2e1292269c32d064a0a72266c4cd03b2077444144cd8f82077c3ef403383b600ca262c1db0cf112ae1b9848783b611be0fb845a88af0bdc3f1442f873a1c82214c1a3160a069a1f6c66d00a20be43e9439584fe02cc16e435d849a01ba190c3b500d506461ce857301e215042a284e509b614a421783d6811b0234601807881f30e742928567072a150a075c85b06ea15b4243842905b6064407540f381e60922032c2490b9e2db42e9873900ca0c84618406580ca03e418d8c3086b7039c11a82491706173c2e9835d16da1ce4428854c84fb089c237424f82a212aa034c0ad00d105360aa84cb04a904fe04c813e81d709f422b408786860d6c075824f029a021a1adc5b906b60fb225bc4b7022903de081814301ed12fe0b68998896f12dc03644bb81b20c8c166449b9366270c29989c087170e2c31343e587ca271406489ee87cb030c64a43c18782126c1f28964878303041e044b581c20374010401f81ba038400f44af92de25cc0b4896c8957020402e802087cb032c1f244a7860a1592252c0fb05ee0b9c464449b818602f44ac43c181960f02209c4130895114e17b82f900a110de1f58452886b10d421b430d83820502123c41d04a9023e0c0808e821b2bfc186409d813a0e441cd84e6813b043404e8050821b126c371810d048e1cda251c1db0245027624d86e30206043439b809d05da1ca204ac103012a0482250c1db14a9126e387824b0936166c39a449b821a152439b410d821a1b8c235c21304950436086856100a201ac00e803d02861944049847a84af0374110410d8206095c028810d028611aa12bc257067e12661bf821d0495123e081848d83b611aa12bc3b10e5d079e27d84ff070a095c2a3400383b6000a034c1e700d1025e04b8068827f04fc034444b889601a2241cb4300d111f62c8806888d7319c03444698d5201a2206c40d00d10f5e1eb806888cf2c1c034446597ee01a222fc9bd00d1116e4c9806884af095c034445988b601a21d1c45900d1065e0cb806882bf057c034418d831a01a20cac19500d106660cc806881330264034418f831e01a20c5c18b00d106260c480688307060c0344181830201a2049c09300d107860f080688647119403441a5834a01a2180c46900d108262338068833b117c0344115833a01a206bc46b00d1021e073851f06861fe404386c901ae1654104405180a2237c2a4811485ab039458f41158e6623743f0888504962e142e98739169e0d0c1d888d080a31ccc44280510f22090c2d0863b022908260b780f880a31ccc1d1888509060b54125823309f203a423e87a70c6e1ce42e28b5f0412229431788d106020d0c028832289071ccc24180d501c623441a1824b17d22e742ca448380d2040c0ed8993034511f6291888511ba087c372447b81ba11d6110814a88df11bc034447383b6047a002c5b10009118e08c8c548023004461d40978022025a09fc011027d05fe008817e84fb004413e44578022140a0aec01102b9052e008814a828300440a0445580221c72225c0110f3510be00886b08163004405840fd802203f2212c011174110360088456880700445ca43df8022186a1edc01115e10f5e00884ba8793004421243c3802211521dac011150904260088108872b0044246438580222e8a194c01116f9039600880e486270044280430580222e22153c011164909d60088b0084af0044574425580220f7a010c0110041026e141842e812b025404d82538022186c2b141a38446068c17382ed117d088e17782f905fe22ca0d1c8cb05ee22d20cfc3291775044e0ed8aa081e3118c03440a797e201a204fc11302220226629806880f3067c034407197c601a2035c391021a050c5fd401f8022054c044401d8206050c13a401180f2004200cc22300d1004600e86530022006464f801e8033004400e86530032007e17f864e80330f5c1ed839102862f5c59b852e80230074321865303be01a431e80110caa006417c86488033027c0d185870c9d004600e80690022192423582a68023007412983950c9a0e7431e8385003215d42ec80108033193c18e85490cad004600e8253072a1934008801900e2) (ReplayFast.packedGroup 6 0x1aac45184d50e25012e3f58449000601ec0258bd1091e1cfa03dc1d901f1012e3f583c8800703e400187eb089201ec0ec801900961fdc034404b81f2000c3f583b108920c7435686ab09aa228a001c0f900f6000c1788143045e0c742a583b10096316c2ba84e90906090429b81010c422b6456d831b09ea13cc5f7404b863a2d1c07c40038892000c06c804a800703e403d854b00fa15e462d821f000501f6224804b00f6075c23480d700fa069218ec0f900f6076437442f180f603e43f5814303be1dda11ac06706b5084638183b10f4e209c389407b81f2148c178823502861124364868500f60842178c0f9046a050c22482f10a4608bc30c87170d8e1f3a178c0f90a46087c3648842846b08d429180f90d921d7211ac0f9046a0bc45c740f981f20ec443240f989f2112407c886d067e0dfc10e882e81f313e42b481350ece13e422480f910da0bfc18e886907060dfc1c0886b10ca21842308c8309e103e607c886b0ece04042b7848909f211241db83e30e0d15be27c85698bc2112207cc69901f113e65a6886d0ad213e441745698ad21d9c3838b4d0c4221b2224c8410e2a03a44338449114e2e142e987390762227c1a08b8b0f99112622485491151112642088670a461b245b181df043e014400c88a6868b026422442c984260d143ba8b4d0ef61fac1648776868b0bb4109c3451132084c3b9856982862d6a1a2c83f0ad20ec444b837f068a08742a4889c8ad3226c431871118e620fa109c7110ad222645a6889d042620fa2b4c86304862c442fa8ae50762225a0d9c4b3036514c601784bf02ee14c2100c5110401149e04982868773078419180d903490e2609b81cc850f060408a41b38a4e0a1c0d9428982060502054c0930152060457e412785e60bdc1dc406980d21ee4337807b024e08443da412780d218943dc406985121ed4034812703e21cea093c6e70f5e15a4093824a80d30a243da86e70f5e15a4125866f0f620bbc3d9806907121cea034c0690286007405a8099029515a614487eb0f690a263d782890e7608b465586e68553101406c8ab085131ebc10f838305520a243dd4561829e054c13e455d86ee128a1bcc36706f207d20edc1c90919066e0ed819a85b3076c16c446f83b611ba08dc1db023510be0ed842e8617076c185418783b6061a2adc1db1305089e0ed82268937076c24d408d83b602320b0c1db02c112de0ed84b688b7076c22d41e783b6079a04ac1db012901c60ed8070814f076c053454d83b6288a044c1db011110c60ed84308a8f076c369402783b6009a0bfc1db02fd05260ed81488a8b076c3bf402983b600a210ac1db04290c560ed83148a87076c50f412183b604822a0c1db159506960ed81a48a73076c5bd453783b62ef218cc1db063104560ed8114854f076c153453183b62982294c1db1515149e0ed8ac68a1b076c526450383b62942280c1db14d501b60ed806c80f3076c03c44ff83b6281a27dc1db147d13de0ed891e89cf076c49844e583b624ca270c1db11d9136e0ed88ee89b3076c4d744d383b62aaa25fc1db150512ae0ed8a6c894b076c4ad449783b62762220c1db143910860ed8996880f076c51a43e783b625da1dfc1db13bd0ef60ed89a4870f076c4e7435f83b62a62197c1db13410a060ed8966840b076c4f941b383b626ca0abc1db155d04261588c5881db1d1c608407f81da0544127810880e70554100406188821a9a027c281067a018420e403f870e1f8a017c1db180a2aac0b48a74800b076c0028acf005e2ab40618a01019626c4029804f038601e2017c1db000a2b3c01f81db005e125a01fc1b9140100be0ed803f1362001456781ad154600bc546819514ee05ac0dc83bd140100fe0ed802f151a076c0ca8a77006a001456781ad1546250c4a281b914020ef40b68205159100be0ed800503662b3a002c1db000a00bc4f183bf018e01fc4d8402f83b600140ca8aad094a076c002803f005e31344d8402f83b600140ca80cb1559009602e8c26800b076c1df8a7708f200144d88053004a0cbc651815714122b24565802f07ce101c1af85ab0bda1084141828500e600ec562432f83b60efc00289b116720692012c1db14ee0094556807902d20cba012c1db14ee055c564816d0049055e0ed8943128a06ac0368035040900960d88a8c800b076c0658aad077e29dc0d88a8d000a06ac551400582d6009400285a302ad0efe0ed83bf155a12960618a00877f076c2528189154628041df85bf0bde182c564851715a112960ed8a01092f02f44f1440b8b6e2c240cf8a66865f06f45464247865e091a1ffc1db149d0c7e2b6857307fe15dc2b68573081615b42b9831f0f32217c11883b111b50c7e2b984970ec60c7c31c44978ae62f441d8821310a50af615e83be88df0f2c1ec846d0615113e2b58c890491046e03880e502350df61be89b505162b5a1bec28706f900b6040802c82c7058c60582ef00a1111626e880c886f0aec07d4247865a0c1c123430d83860c32204c3f7165d0fa618985648617053c0a9807882e70c2c0b9412593d6279c24b89e8823f004461f80208237046c08f812504e90ede2b683b687931f3417b87ca864b27ec05e89dc86430c4c2ae430b86162a440b589b6861705e425f42d783f614720b9ca7b14c605cc4c542d3950229a40b9899084bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c1a18797049605ec3a1413b85a611440bc813a8247094445d410f846218c2085c10b12ba02f44b4410b8182031c4e840db86da128a03bc077073a0a541e880db007618bc30f855b09de18a41b8850b06b9036e12f862f10b900c601880da80570a1414589a2800f060c08a8227000e309422e4007822a0f641e683d500f2112c20683a3078e001c08781190056048c184810b075a2ca2091c15b022a0f641e683d500f2112c04c8527081a10f4113812282b700ac03c843d0876045400383d9022202642938227074e118c184847502c500ae003811502221a5a003c115000e045c34b800700560f341ec83d500f210341c8844b016a068a015c115000e045c1c883cd07b20f5403c840d074610ec113815b005607142a7402b800e01e41c883cd07b20f54206844b025e0fb2003c115013201e421d843d044e066c01583a700d6001c1848163031d00ae1ec83cd07aa01e4225840d044e10a403c843d087604540cd80990a4e0f640154123823e068a085c015061230341d48b288057042c0158145075a0f7c09184248337045404c852707b20f341ea80790896103421e822708e60414081811f0346045404c82270336058e12781630399066e113818f83a2058e5a6824082c30df407c41598742000a0a4c37f061d044e11582370e79034e10f8744811b12d41534085869e2cec0724073831e0b3202ec0c1018e0e1a026c385073218a2000c1e1053e058401a804101020004223814f080a12f402685b716120d3415188e9067209ec08280df01a60f6c2658480809b00d42238005092a0adc0c6804d0196134c25f826f06bd013621084d9009a0cba000c1e102c200d400084bd038601e201ac0350196031c1df4035877a03242524029848a00a401b8c4d07c900b60c084b4805300b4014402f81c20882014c8eb048a00bc0fb8028805f23ac1bc824503ee04540e1823b005e13f408e402f8aca0472016c24501c203744758089044100a60df8114804f153c2bc400b85f20bbc3e8400188ce042c08881170002308c005802707e612cc06c85751651009e25981990606139c13984cd0a1e00a2005c467000212cc61181170222066400584e701b20fb40d38027053200ba005c00109661bb406c866d03b20d6a000c0010016061427b400b8002002c016803501b20664223808506be044c280817707d900d6016800b0332009c14f82c707d900b60058467022e0444085819900d60ecc02e822502c2067c3cf80350059017622e807704f600d418e8c5d058e0232005c00b0952119c0cc822503360584163855303e60c9c19c827704f6061460682a10711002e233800b00ed00d6196830304e60a6a005c00b0222117413d80550536317416381f308e21414558400b907209cc17540018002002c1aa8076801700040058076805f00d4223835d005e13f42bc402f8a7e01cc10481e680170664223805d005e119c08b8111021605240ac800b04ee317414d82c703e60236558853f1651002e06c8199088e0174017814902b200040be8467022e042c0d1845d001609ec18e8c5d03e602345944159874e0ea40b141498952000401a819902fa0562000c05d02fa119c08b810b0332111c11280010592052414f82a316a6020416381f307fa0ccc13d8c0d011a2c9c09b8c4108d9000623382250332111c02e817d09ca139c26984ab097e0d5408b810b164e08941418161053e2d4c04082c7011a12e424a800080bb066402e84e509ce2f6c11282c905420ce415142c986aa0892150c467044a045c0858b2702a2310c13d82a1067a0ff407e405d97b6054423381170222042c11280cb02920a7c27084db0102017404c80d90aa609cc1fe8b2700420ce413c82c906310896112829e88cf0664203846701960f9a233c0350332101c0618c4d040906ce1958c98804f111c28b8026805f00bc2988528833703e40d9819a853f0a7c0cd8002811b01e4046853b06f502c61ce810308fa01c4058446181b214f4233444981b2035c0d243e3834a313c08a43c9832e0b321e1c39102860074035803d00e211ea1ddc27700050d461a88002876f1764001435b88a621cc17f88748683070c0dc811482830544004801300ba050218ec35105350c2e0f08b0c85e3138c12a42c9829a034a129c30b058e0222108c35515cd00ce18180330b25046e1cb811a81f30a7c00140eb81a2033c100407d855a012e5dc80038006012c09a804b00fa000c33080eb07861de2075c07d0dba012c00180f905920eec2248c730eb9012e07c8003169a1124025824b013a31cc2a488aa80fb012c07c80eb045a0844455807d0892084e655809c8423152400140eb80062d2c03e82110892000c17680eb0425084607c822d08921abc655864480fb2d34001c003009622b403e87eb089101f607c80030e3201f44578c73108901f6001804b003222b203dc25301320912025c04b169a03e4001807b1042211203dc00305fe11243bd81030286123417c889480970bfc22440038096000c03d8b59089101ee17f807b04220d1c1d88499114101ee00c804b80062d6c224804b0762228c1bf833f05e1012e07c821f0096152c2bc80030941012e3f5844900960ec403d87eb08920dfc1a0807d05e30874421407d81f21fac224822f06821d8203dc07b01f1012e07c87eb07621124025807b8d5a) (ReplayFast.packedGroup 6 0x10e424283290a3a1aec05f80fc8297129405e82808237255c05e89628023066c0014005804a026406c800d02de00143e982ed0fa2046c00a814b00221a5a0a5c0250fa60bb43e882ff02e200ba08dc3bb0132036408d4005801a0364012816f01320bdc17387d90776001408dc18f023601bc0434005804a003417b82e70fb2114c06c8005013201c428b814b02e3014c125416f8cee0bdc33a4169831e09920a5c19f002a28e4485869701f225cc127805b0aa628642058a3b02f22842038c071000a28f2066c2f505f621ca065c40f013501c60c981d7131a0bf417f82ef05f201c435988731166032c2268479019a024c04c81b902961e0424882e9118503360dc832481970bf417c82ff131a0bbc03888b3077606642188bcd064901c625080d90736123c4ee8431064a01c416580c7035626045188053046e083405b81cb14ad030e08783bb179d02fe1fe8264817301e416381148063067c1268002800b003401480d9000a02fc05c81df005e00c417a8004817f0bec002c00d0052036400280bf005e009406182ed05ee1f44113830a81871f4c173822706161f6205fc00d0052036401280be800b003401480d9004a001401780bf83be0972002c00d0052119c0c280d9000a029c012825d043e02ee22b87d681730bd43de40318fd61f4a012c39106a21eb2002c1eb0052111c012818d148a00141078a2c804b00a4012818d0196030c2a18b39017e27c2012c02500520ffc27d83e103f207dc27f80cd055213fc2868545057600c2012c1f90052111c1fc80b903ee16245588025000a14342a28436804b00a40c681f9088e032c0618543167227e44fb800d0052030c1fc81f703f202e4558844716ca14cc3eb82bb167227d2006c175001a05bc012800d02d202ec50b844103d6083c50d400d801a00bc0ee8174801b02ec012800d12e205c41f381eb041e25d2006c0bb004a00340e284b3095a068459c81ce838b009435c80bb094228c40f5820282eb003428b8a3c82e312bc0b4c16902d605bc5084169804a2dfc50c40bb840a009435c8517001901d61268854804b003401289130d2d0096012800d801a01d40ba8169141a02ec5ed81a48177003403a8169141a05d405d816d97b604520b4c17102d2284a05dc185005101d603a81eb0052063418a81c7038901d600681eb00ea02ec0b88a1b041e081450b40bb948600a40c68a2a80eb11040b883fe801b28e40068a1902da28440f5800d147228640b68a11040a1532006c00d03d602ea006c17500ae2424485890f079e02ec0f4800d01a201d420d40bb9466101c05d820b037628da102c18d005107162238177886a0a5205dc315038a0a4c05d8205017f083c4f640bb85260c542a680bb017e150a05dc913017628ac1ff40bb82ee244c0e380bb052e083c15e8502852f283c5178447093a0a5625e802e81770a5405d89d4852b083c05d849685270c542a68a25038a27c405f897500ae244c4868a43057a291a147c63b0bae2e6a06dc36101b50a36113802e85170d942ae428584ca01dc0014283872e038c251410f855a043a13dc24d11720cf213cc02f044e056a13bc45b048a09c6081814484df0eec1708259891600ba125c3bb187908d6191802e84270364011419383c200ba0bdc44f04920c6c2a8415b8776099207bc2f5044d02760ec823480d70eec170405185fe00be017806b00a203dc04e83470496056c11581390fd1056e125809d00d601440178523066905260c783bb000504e6074806703b215aa07bc02f013a092c074806b00a231cc2a483b10fce2f2446b40878006197c131406b813a021c0a18b59169a01ac06a80f7049600bc09c834317d2165439c8b6d0ba61e9c5c288e2827300bc46c86cd18a2235a07bc0f7010d00be04381030d46056c19883090292050c035802f027105260bd80870206116c06a805102b60c0c441814904b20dbc1b180d90595056e04386a30786056c0bdc45310e9056e1cd8087020611f4246845b0326050c441809d00a22b942fa85f916da1ce40ad80a9856202a20adc0d50d4612d412586a3010e1e9c074888d0f5213f40c7819f02b9043e1dd82dc810f056c087888b010e01440bd824b09ae0272087c08700a2056c0bd8213021e092a109c17b045a021c028821302f506461b6819081a7034c39e426182a60c320bcc17904c109b61fa815682930cfc0a4404d81ae0132084c39b021103c60788b9084d70a0c1354269850609c2133c28304d9000e151800284cb0a6c0014263853a000a12fc2690005094613180028483099c001423b8526000a11bc28f000508c61468002844f10b4001422584ca000a104c4270005079e14c800283a30a5c00141c3852a000a0d3c34d0005067e13d8002833709e4001418f86aa000a0bdc17b010e01420bdc76d02b61e541258c730139058e21583471769021e5a6818f0fd205ec0cd8163013a092c0c780870e85066e0c7815b0fcd063e0bd81d9013a019c0b1834302b6063c3ca87970a3e23e4227418f82f60274349816282f71f143b6888d02c602741a183ef0495058e0b183b108d623620b1c3b10f15056e0b1857502f623e40b1815b028a13a4230809d01ce01441a3835917160fb20bdc56702c7058c312805082c713a41ce893b0a4a027447c815b075e051421780d50b85056e2a4809d0762)) (q (ReplayFast.packedGroup 6 0xee404d405f806602e40de804f00ae21540e8404f81b20f02023c043023200cc003861f00460c0c1048227008e054407e802f0a2e0b8c01c8408808f26140008033025d010e0008033007604f4097401f823200cc003801f0c4a010c0208045034a011c12080bf08d9011e01f8047071609aa021c3530066001c08c801f01fa2d341d38043004609a405c82e515ea0c0c0c0809b0a1e10440d983df0f42307459d8bf28087189401980070232007c10480bf04aa00fc30f83e308ee1374016403f86a6145c57a402d82221e8200fc15300f2145c30040158626107408f4001802a010c0198007023202ac0a6866b039a060400a8177030a013c123801f02fa074c01f80f1064600b4000818f069e09aa000c033000e03f405180db04022cec0f280350076000407680d3020204b42ce85cb04360c7a027c0fd048e0eac08f854f0d82013c29c403f82ee074c3358119076200fc004805300be09a41088002807f1a2c01f807f01ae09ac0a480b680ff00bc236805b85fa090201fc57d01190056019800702320534335801501b2311c03f82090242111412a40358afa0a9a00ac01f015605340e6818103a619ac08c8033000e00d401f8231015e0e5c12f8015004203f402d830316162cec1b68104815f08c408c8033034a02bc0228c370c1e02dc02d80fd041207f41e88686815f046401a80db098a0a2c16d80b701fa2cea01fc033034a046401f826b064601ee17e802e807f0464055814d03a607340c0801f062e00d6193823b007e0c4401a8244807f09ac134860f178100d61a58144803f02ac0a681cd0302074c33581190066001c1d680b5003e02bc08183a508b601ec0998035007e08ec03f80ef04d500fe22d811902ee0614251839704d6063a01ac45b0232034430f8041007600d4251839d007e087c12e40d186060e5c58f84a3030a0d1409f80d102ed053605583b1028300cc03c81810232001c0a681410082036430f414d806601e40a9811900762a242be82690c3e05dc12381c301b21124191814d074e053e07e824d011905360bb803b0232010c07e857903220eac2ab82c4828300cc0d28115030a06fc1e040d181a22f740a640ab806604f40558141006606ec0b64141806604f405581bb00f2046405c8023034e04540038121156205040a3c41500210506181815104aa131c6098c96827b010401d8109822a06f41e040ab815604240198115037a30a40854109823201fc084812182220012084c0d902322ac430f807f034e0544019800705e210546148010815702ac11481190066001c2938103004e05040848167045210642b28069045608e43e441098206116c1d6815106ce0dc429c8109008201fc62484c907be069c20d8254823f0c4c253411987fa0fdc0bb4113836e05d2014c18b0051042655884a281ff03fc1388282820b0e5c0a281f481df040c14140df828a048203cc07904e60452055c11300d1011e0d283fd008e1e9413540a786ee041408f409f804e051203fc0410425011e011804107c5010e260843f005d00e649e849f12a1005600a80df054d00ce01c807f071a101402380e5008609a41db81f707a200cc0a7850b0a2e00c406c82a6812b082412a407f81b201fc04a802880ff01fc04ac1450206121a03fc0d9032e076a021c1f903ee2e1a016c0e3186d007e05a801e805712c416d4027804e00ac0a980ef005900ae0158143008607fa015c07f0055020e06c846c80570384071803d003e009c07780ab07be05541e5814f096e01bc44985790ac22fb4015403d803e009c07781cf076a02ac25a401f807a078404a801f003a068a00fc01f00ff04441da804382aa0c5201ec01f012a009c1988103075a010c088803d076a046403f814f07b20f7404181cd013e029c244852e813f0f6400d82b507a60a942374043803e0454021802701de00a4099806f0781007e01380ef003e02540a981ff013e07840d1409f82a60ed4013833b06720cc419583c1006e06040ae4095804e03bc0678331075a02540aa84b5028e042204ac095004e03bc0e780a9096902560548103012a04f40b0809f004e03bc25a41618206025409e81430222009c07780cf06760ce4198832b03c202a40b080e100de05740a9802b8a2e00aa0b0c045075a05740b2814f02a615840ea806d0af215541624095804e04cc04a81530629009e6498ca3004d037617782ff109d014617782ff0e4d009e2b18c9301c203740e38026805703e40b0829f041a082c0158a9c804f037407081dd0ac6324c0138051038905ce1b8853b04062ca2028cc93042a0dc46428c93075a06c4110815500a2145c28c838f030e082c0b9405180a219da013c0dd01c207746428c93041e009c10ac14f0441009e0d580b50372009c13e81a2841f03740708563038a324a102c2270291080e2bc852b06e21b3c0f1804507fa112c1348211082200420f4c2fd01f107760708c9304ae073e0aa8153042a073c106820b153d073e0aa8153047a08520e5c02f08a60bfc35941c783c2071604f822081cb0d441a58268809f01141e2841d009e066c0728268832b06240ca827c817f15dc05f41a186a20eec043418d90fe1e9c41941798aea120a04bc097050d023e184836f06e6023c0104175838201e20b8cc77072620d20b7c10f055a0e5442a40bf83c20d4c11384c30982) (q (ReplayFast.packedGroup 6 0x1561f980d90736015c13b867d006e07440f3806f0596006c02a836b0581021606c803303ee0b6203cc51700f210e41f980d9010a0224189840f060a157c2258513099e07040f58114810b0fcc0db808480f308d41f9802f010e0f6403c80010d9e2c3a043c23507e60e6c017808706ea14b403c80010595021e1f984590641021628b81cf0805008604b8020810700dc01c806e80bb01740a5407f8206123c03f845a81030e9c1d580408023064c06c801080e700cc039407f826e009a017c0d7005e0654234801f00da01f60d68000805f035c06c800680230044017407b892a032a015c02b005d01e624a808280ef03dc0174075840a00ba035c4950395018e1eb802e80c311fc017405f826a00ba02dc40d005d015e24a8290803300640174051986600ba027c627005d01362b6802e809312542494047833a00ba020c4950af100f610f81568073005c07e824c806b057c024402d8f8604343e04023859a104c131401f80660f2200dc36306de0b2a003c0070599004625d8323000f00cc0d240038736036422c82ae800300cc00081d703c2001c01c81b50356005400f807b06a2089406183a501b23134036845900460044001819f016e006c08f811d0081008e00f8001002a078403d838d0a2e0eda00fc015000200e40d580070066007c011826707fa100423b802d00d9007e00a83a7000200e40d581b5000e07840198351003e0e441d28597189a00f400180870606011c05b8081006a01b2023c509167500d61818107011600d201ec32d033e02dc0408107011601b41bd8b270a76179c510403586f614ec1fd401f80720eec16d8377002a0d441b287ad0b2e02cc003806f0006068414180150222143c3d04015800200e400f800703c200bc01982fd05f20bfc00a83fd07ee08940d187d3016601bc03040158002078401782fd05f20bfc01c8007007a00540d181cb0c3e21cc05680b50776029c0d38105050a0664460821f0a81005601e800103c200bc17e82ef05fe00e40d581b5003e001c019825101b209f403682c308b201f43ec86bf048e00d400a8579189a04ea01ac57d00660ce4199819f046e09d401a813b02e60dea01ec03d0a2e01c201ec001007206d40d581e10a2e051401e80b50262116c0d14039808e00e400081e1005e0bf417c82ef05fe01ac43e878711661f6412888c90d260142023c0470072001c00081e1005e075c59082fd05de0bfc035887d19260144114823f00ca233a023c04d008e0fdc01c800700020784017803305fa0be417782ff00d622cc2be80d9059e0724036828b01be06a4013404d808e00e400f800103c200bc019819905fa0bbc17f806b0fb2013402780c7138e05ac4e4404f8a2e25aa026c0bd0182145c4af40478072007c00081e10066011c0c5802f05fa0be417782ff00d61f64459887d030e09f410f88cc808f00e400f800103c200bc0198061008e0bbc0484047800e0b8416f806b18fa0c9c13f82b304ce008c1e5840105a900e600f800103c200bc0eb82fd00d600e40ea822906d20102021c76b0f7e21bc385887f106609441f7834310f50106017800b85de00cc005876b0e16110c2d0863b169a0632005c2ef05f2010400587410dd609f409587dc8083010438d86e104fa1cac3db8b4d0e59010603382490b9e2c441218b4d0f12148c0bd4039800206a41d28001031206a40c5818302a6078401782fd00d60bbc17c80390ed61efc437870b044a09440e481e300ce039c43d845b07d20d0c06a887f06ae03d201cc00103c200bc17e806b05de075c01c800b0e821bac09581790fb900e600081890352062c0c1815303c200bc17e806b05de0be40eb80390efa1b8411281c903c6019c22d83e901aa1e2411780f280730bf4116810b03a2049405e8b3e803f007c00081b103c200bc17e806b035e001c614802f05fa05440318167002600e4020835107ee000a020c039005e0bf40728003169a0a2401289a7023a143c08580d902222bca01cc02f05fe0bbc0d1887d01ba0364115810a803f00040f0802f05fa001c614818f028d001e00f8007008a010400081e1005e0a2c17e82f905de0bfc118824105b622ca00fc00103c2001c017839105fa08ec28b8596800f00040f0802f00b600040f0802f05fa00040f0802f000e007c1dd800a803f00ec0c78002800f011402082fd05f2090412f80fb000e0eec14582da800f0bfc17782f910de22cc00e877d0d261c6a000c0330002007c003803b027a17c2003c3d1003e05dc08c8033000e010c01c81f304a6091a01cc033000e007c0bb804d0072011c08c80fd0a16094c260846e808f011c0268119042209ea023cb210099010e00f8177009a00e408c82110066001c0a88057009e0f3c0218c43008e045405c846d098203ac1a240478422010c02b8c4302a2011a027c90f009b007c0bb8001006617c408480630aa5011e0c2845f019e00d2021c03306120c0c22f80788073035c03b401f808604640198007008e094c00f8303060e09a404a401f8066000408c8043008e017c01c82070a1e2394003825301fa02e40c0801f04d22034042804e803f0464021804704a600cc00380390002007c02f82070a1e08241138251009a15e40a0811e8073046402180470066001c12980fd04220744544830300fe09542118075005e145c01c407f879e) (ReplayFast.packedGroup 5 0xd0c11981390fc5003e000800b001203a41a383f1175617e439c8b8b0002001c05d40098012002c639800f043e013400384a100be0512007c009001e001c10f852116c61f92007c00b01d2001c03381d902c60b4400788d5068608ac2b5400980d20024007c193009a007a004c009000e005c007868d00de004a004c069001207640058067000e004c42c80150a3e05ea009c00105f601d44154009800201a433e800900de00ec001801310560056003822f10b1004e0ec800b000e009a004c0070012004c0298029028a0052014c1d90016001c1448229004f092403285d50d8a2162011c001083d008608b847c803f076401e401d851a03e200dc04d09fa147416b84df09d614e40308050802b064c006401180020e0c1c088768017000400380110e3e0b9c17a87270016000a008c00105ee0bec176828d031e1c6c0ad800b800e096400a40078722013a001c18f04f1000600882fd0002036400f8033059a0c040118351004e03e2000c01f00060e9c06c800b02a600bc00d800100760d040d680070602039407e819108b600e411b801d0042023c20b401d803600e400e801f005e00ec06c800b000206b4003830101ca054c001801101fa0d040b78029074e008c15b8031060e18b4177811d0086077c49a401b803e03641c6802f05b200dc00582cd0602006c0c0815300060e9c01c8351029d00e633e802f80160044011802f000207a2017c0d9068206b41e0400b80220364011806d022a0c0417e800b01f200a401f810b008a0172005c01f00220bf41a880c303ae007400183a7004e000401d806f002e00e4183862d023a002a013c01f00060e9c06c801b01060b6200fc01d01b2007c1cd8145004e10c4165803306820c92014c001006603640db81c10229007e008802f003e0124013c001003a03640a2839b08620b2a00fc02f0022010427e8081003a036400f8145073609dc218848d0cd20b2c1b980330682009c02e810b0052011610683370235009e0228056803f036400086cf0ac9007601380010066007c06c802f091e007402a8049046a044a013c01f01b200bc166823503e2010411f802705b1007e06c805900e600cc00f807f05b21b640f780c904d9016606c848f00fe0074054810300aa09dc03c803700b209840db811480b3008c00a867d00de01640b4407981b2008c0628193036e00540f440578cfa070c1ae405581b2027c13b40498ab2010201fc1b90001008e01180d9010a01b4003807d0599008e11a803f010a01e400180d907e601540118001081e012403d8341021d008e06c839b05961b3c16c82ad03f607b45db851b05de0bf417f86bf0045)))) (q (q (ReplayFast.packedGroup 4 0x137c00887c90036013427e80610126026422a80a103360572008c00b000600241a380190022087200ac0010016000c1a38009003200445d585f90e722dcc17b8830801b0004001800900320bdc43b400380020054006800f002613ac00b8bd90005005e33e800c802b0004004800705e5004e276800e801b003c27680010012001c4408873001e13ac3e18077001a00541b18017003a187c009401d8002003c27583d101c21194010815f006a04ec13585070a2a051c64b40178a22003a006c0010016002400387c300ce1a7c43983770206051423282e704ea00344c0887d04fe00aa00ac001001e13ac23e861f003a000400a4013800200240038873001e002c3e1806700ee137c275869f1372096c0ac819b00b6018a007c00f0012001c009801f1111004e02680130cfa00040048007001e005c440887304b6002c3e180670032221c24d804704d626e200fc007001e002441b87c30016005c10b8880802f038c406400f8002003c00ac00700120332007c00f002713f4026818f051a1472007c00b068e002400c8011175617d40008009000e049c17b826f10f220c405a87f90ed1002600c83b10026003c00480228027003c004800710ad003e0048007001e005400988e0802b001c0c9805f028a00343f1401380160024003800f11a6) (ReplayFast.packedGroup 3 0x1ac111839d05fa001c00083bb09d2063c2a3893b050a05fc02540078006000417e82230776063c28b8284800b000c00082ff05fa0be40388025044601ac4398005057e010405887810e3e02743e940058a92000c00082f905fe0bf4012887303be088c46088930f0204ac38f40038002001c0048011028a000c07f80cd03260012001c00100220024005876905ee000a005c00300160d1c0068c650bea2c4400481010556148409480a502e2003c2688003001a0e0c005834718ca17dc5a88535073e043410c83eb08660ae40914011802a01a40008009000e005400784d10f7a19c4009802d0f82096c0c7828d09d6)) (q (ReplayFast.packedGroup 2 0xbe40a180090e1221e43b4800100060be43de883107de0d0c1a4400980060004003800502860be40ef80090e4a231c09587848013000c00081df000e00140a182f900121b7c3db87228013000c00081df000e00140a182f900121e0c168875e8013000c00081df000e0be404e812b0fad001e31280030002) (q (ReplayFast.packedGroup 1 0x1c0028009169a001a004c22311260512003c00300020bfc17c800700120afc460800100060be417f88730fa6212c4ce8233051d00260018001000a) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17867 : (runProg 6 (evenMask 217) (s17867,get4 s17867 0) p17867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h87 h90 h92 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u90 Z1443 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1452 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1454 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1455 90) 92) 124)
  have u93 := (R u29 Z1466 29)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5469 u22 22) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1358 90),Z7141,(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u113 Z2556 113),Z3765⟩,⟨⟨(R u65 Z221 65),(R Z5774 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u107 Z1830 107),(R Z7482 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u87 Z2817 87),(R Z4352 u22 22)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6182,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3037 107),(R (R Z4965 u22 22) u76 76)⟩,⟨⟨(R u87 Z1071 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u45 Z2331 45),Z3326,Z5287⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5497 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z7319 u16 16) u64 64),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2651,Z3848⟩,⟨⟨(R Z296 u72 72),Z5803,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1887,Z7600,Z1887,Z1887⟩,(R u40 Z2852 40),(R Z4572 u96 96)⟩,⟨⟨(R u78 Z721 78),Z6418,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u43 Z2224 43),(R u45 (R u29 Z3115 29) 45),(R Z5032 u76 76)⟩,⟨⟨Z1145,Z6809,Z1145,Z1145⟩,(R u45 (R u43 Z2393 43) 45),Z3467,(R (R Z5319 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5675 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R Z7345 u16 16),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u113 Z2718 113),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5830,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1962,(R Z7775 u64 64),Z1962,Z1962⟩,(R Z2891 u104 104),Z4656⟩,⟨⟨Z776,Z6574,Z776,Z776⟩,(R u43 Z2244 43),Z3206,(R Z5201 u84 84)⟩,⟨⟨(R u87 Z1189 87),(R Z6880 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2495 49),Z3559,(R (R Z5376 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5753 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1756,Z7402,Z1756,Z1756⟩,Z2774,Z4218⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5868,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R Z2047 u104 104),Z2978,(R Z4930 u76 76)⟩,⟨⟨(R Z932 u84 84),(R Z6732 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2313 109),Z3261,(R Z5254 u91 91)⟩,⟨⟨(R u87 Z1231 87),(R Z6981 u64 64),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u49 Z2523 49),Z3637,(R Z5408 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5475 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1385 u28 28),Z7261,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2579 49),Z3795⟩,⟨⟨(R u65 Z232 65),(R Z5782 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1853,Z7517,Z1853,Z1853⟩,(R u87 Z2822 87),(R Z4488 u91 91)⟩,⟨⟨(R u109 Z659 109),(R Z6246 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3083 124),(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z1124,Z6784,Z1124,Z1124⟩,(R u45 Z2337 45),Z3372,Z5297⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5502 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1572,(R Z7324 u16 16),Z1572,Z1572⟩,(R u124 Z2665 124),Z3868⟩,⟨⟨(R u87 Z340 87),Z5810,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u45 Z1892 45),(R Z7642 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2868,Z4596⟩,⟨⟨(R Z746 u16 16),Z6438,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2229 107),(R u109 Z3139 109),(R Z5038 u76 76)⟩,⟨⟨(R u87 Z1176 87),(R Z6828 u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3495,(R (R Z5323 u22 22) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5681 u91 91),Z87,Z87⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7352 u16 16) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2731,(R Z4092 u76 76)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z5838,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1990 u104 104),Z7787,(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u113 Z2924 113),Z4676⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6598 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2251 43),Z3210,(R (R Z5210 u22 22) u91 91)⟩,⟨⟨(R u87 Z1193 87),Z6887,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u113 Z2509 113),Z3579,(R (R Z5381 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5757 u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1772,(R Z7410 u64 64),Z1772,Z1772⟩,Z2779,Z4240⟩,⟨⟨(R u43 Z522 43),Z5978,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u40 Z2054 40),(R u124 (R u90 Z2985 90) 124),(R (R Z4943 u76 76) u84 84)⟩,⟨⟨Z990,Z6740,Z990,Z990⟩,(R u109 Z2317 109),Z3292,(R Z5269 u96 96)⟩,⟨⟨(R (R Z1306 u91 91) u93 93),Z7012,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,(R u49 Z2527 49),Z3668,(R Z5414 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5482 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1472 29),(R Z7295 u16 16),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2603 113),Z3813⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z5791,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1873,Z7541,Z1873,Z1873⟩,(R u87 Z2833 87),(R Z4498 u91 91)⟩,⟨⟨(R u78 Z708 78),Z6298,(R u78 Z708 78),(R u78 Z708 78)⟩,Z2196,(R u124 (R u92 Z3091 92) 124),(R Z5022 u76 76)⟩,⟨⟨Z1131,(R Z6792 u64 64),Z1131,Z1131⟩,(R u109 (R u78 Z2359 78) 109),Z3417,Z5303⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5664 u91 91) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1578,(R (R Z7331 u16 16) u64 64),Z1578,Z1578⟩,(R u49 Z2682 49),Z3880⟩,⟨⟨Z344,Z5817,Z344,Z344⟩,⟨(R u109 Z1925 109),(R Z7666 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2875,Z4624⟩,⟨⟨Z752,Z6458,Z752,Z752⟩,(R u107 Z2234 107),Z3158,(R Z5046 u76 76)⟩,⟨⟨(R u87 Z1180 87),Z6852,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R (R Z2458 u16 16) u64 64),Z3501,(R (R Z5355 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5694 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7367 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2757 u22 22),(R Z4106 u76 76)⟩,⟨⟨(R u65 Z446 65),Z5853,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1994,(R Z7793 u64 64),Z1994,Z1994⟩,Z2946,Z4696⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6708 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2273 107),(R Z3236 u64 64),(R Z5216 u22 22)⟩,⟨⟨(R u87 Z1198 87),Z6893,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u113 Z2513 113),Z3615,(R Z5390 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5762 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1781,(R Z7433 u64 64),Z1781,Z1781⟩,Z2783,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z6050,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u40 Z2060 40),(R u90 Z2991 90),(R (R (R Z4956 u22 22) u76 76) u96 96)⟩,⟨⟨Z996,(R Z6766 u16 16),Z996,Z996⟩,(R u109 Z2323 109),Z3298,(R Z5276 u96 96)⟩,⟨⟨(R u90 Z1342 90),(R Z7057 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2532 49),Z3735,(R (R Z5450 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5489 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1490 29),(R Z7308 u16 16),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u113 Z2616 113),Z3823⟩,⟨⟨(R u78 Z290 78),Z5797,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1883,Z7569,Z1883,Z1883⟩,(R u40 Z2843 40),(R Z4554 u96 96)⟩,⟨⟨(R u78 Z715 78),Z6402,(R u78 Z715 78),(R u78 Z715 78)⟩,Z2206,(R u124 (R u92 Z3097 92) 124),(R Z5028 u76 76)⟩,⟨⟨Z1137,Z6798,Z1137,Z1137⟩,(R u109 Z2363 109),Z3439,Z5312⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5668 u91 91) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1585 29),(R Z7338 u16 16),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2708 113),Z3885⟩,⟨⟨(R u8 Z354 8),Z5824,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1949,Z7682,Z1949,Z1949⟩,(R Z2887 u104 104),Z4644⟩,⟨⟨Z772,Z6478,Z772,Z772⟩,(R u107 Z2239 107),(R Z3182 u64 64),(R (R Z5193 u22 22) u84 84)⟩,⟨⟨(R u87 Z1184 87),(R Z6868 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2484,Z3519,(R (R Z5361 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5701 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1731,(R (R Z7394 u16 16) u64 64),Z1731,Z1731⟩,Z2769,(R Z4194 u22 22)⟩,⟨⟨Z474,Z5859,Z474,Z474⟩,⟨Z2038,(R Z7802 u64 64),Z2038,Z2038⟩,(R (R Z2972 u26 26) u60 60),Z4732⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z6719,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u45 Z2301 45),Z3246,(R Z5221 u22 22)⟩,⟨⟨(R u8 Z1218 8),(R Z6923 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2517 113),Z3620,(R Z5398 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5767 u96 96),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u107 Z1818 107),(R Z7460 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2787,(R Z4296 u84 84)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6118,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u40 (R u8 Z2065 8) 40),(R u43 Z3018 43),(R (R Z4960 u22 22) u76 76)⟩,⟨⟨Z1005,(R Z6771 u16 16),Z1005,Z1005⟩,(R u109 Z2327 109),(R Z3314 u96 96),Z5283⟩,⟨⟨(R u92 (R u90 Z1348 90) 92),(R Z7066 u16 16),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u113 Z2552 113),Z3760,(R (R Z5465 u22 22) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5471 u22 22) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1381 u28 28),(R Z7144 u64 64),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2557 113),Z3771⟩,⟨⟨(R u65 Z225 65),(R Z5775 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1837,Z7503,Z1837,Z1837⟩,Z2818,(R Z4355 u22 22)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6186,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3042 107),(R (R Z4993 u76 76) u91 91)⟩,⟨⟨(R u87 Z1072 87),Z6779,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u45 Z2332 45),Z3327,Z5290⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5498 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1563 90),(R Z7320 u16 16),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u124 Z2659 124),Z3854⟩,⟨⟨Z300,Z5805,Z300,Z300⟩,⟨(R Z1888 u104 104),Z7601,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u40 Z2856 40),(R Z4574 u96 96)⟩,⟨⟨(R u78 Z722 78),Z6422,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u43 Z2225 43),(R u45 (R u29 Z3121 29) 45),(R Z5034 u76 76)⟩,⟨⟨Z1146,Z6811,Z1146,Z1146⟩,(R u45 (R u43 Z2394 43) 45),Z3488,(R (R Z5320 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5678 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z7348 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2719 113),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z5831,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1975,Z7777,Z1975,Z1975⟩,(R Z2892 u104 104),Z4660⟩,⟨⟨(R u78 Z807 78),Z6586,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u43 Z2246 43),Z3207,(R Z5204 u84 84)⟩,⟨⟨(R u87 Z1190 87),(R Z6883 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2505 49),Z3572,(R (R Z5377 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5754 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1768,Z7403,Z1768,Z1768⟩,Z2775,Z4228⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5871,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z2048,(R u90 Z2982 90),(R Z4933 u76 76)⟩,⟨⟨(R Z959 u23 23),Z6735,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z2314 109),Z3262,(R Z5256 u91 91)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z7005,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,(R u49 Z2524 49),Z3639,(R Z5410 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5476 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1467 29),(R Z7264 u64 64),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨(R u65 Z233 65),(R Z5784 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u40 Z1856 40),Z7534,(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R u87 Z2823 87),(R Z4492 u91 91)⟩,⟨⟨(R u78 Z699 78),(R Z6248 u16 16),(R u78 Z699 78),(R u78 Z699 78)⟩,Z2175,(R u124 (R u92 Z3085 92) 124),(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1125,Z6785,Z1125,Z1125⟩,(R u109 Z2356 109),Z3375,Z5299⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5504 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1573 29),(R Z7327 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,Z2666,Z3873⟩,⟨⟨Z341,Z5812,Z341,Z341⟩,⟨Z1913,Z7655,Z1913,Z1913⟩,Z2870,Z4597⟩,⟨⟨(R Z747 u16 16),Z6442,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2230 107),(R u109 Z3143 109),(R Z5040 u76 76)⟩,⟨⟨(R u87 Z1177 87),Z6834,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3496,(R (R Z5325 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5682 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7362 u16 16),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2734,(R Z4096 u76 76)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5843,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1991 u104 104),Z7788,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u113 Z2928 113),Z4680⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z2269 107),Z3211,(R (R Z5212 u22 22) u96 96)⟩,⟨⟨(R u87 Z1194 87),Z6888,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u113 Z2510 113),Z3591,(R Z5382 u84 84)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5759 u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1778,Z7414,Z1778,Z1778⟩,Z2780,Z4248⟩,⟨⟨(R u43 Z531 43),Z5984,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u40 Z2057 40),(R u124 (R u90 Z2987 90) 124),(R (R Z4945 u76 76) u84 84)⟩,⟨⟨Z992,(R Z6747 u64 64),Z992,Z992⟩,(R u109 Z2319 109),Z3293,(R Z5270 u96 96)⟩,⟨⟨(R u92 (R u90 Z1335 90) 92),Z7013,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u49 Z2528 49),Z3708,(R (R (R Z5444 u22 22) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5484 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1473 29),(R Z7302 u16 16),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2604 113),Z3816⟩,⟨⟨(R u78 Z281 78),Z5792,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1877,Z7557,Z1877,Z1877⟩,Z2834,(R Z4500 u91 91)⟩,⟨⟨(R u78 Z709 78),Z6304,(R u78 Z709 78),(R u78 Z709 78)⟩,Z2202,(R u124 (R u92 Z3093 92) 124),(R Z5023 u76 76)⟩,⟨⟨Z1132,Z6794,Z1132,Z1132⟩,(R u109 Z2360 109),Z3418,Z5305⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5665 u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1579,(R Z7332 u16 16),Z1579,Z1579⟩,(R u49 Z2687 49),Z3881⟩,⟨⟨(R u87 Z345 87),Z5818,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u109 Z1931 109),Z7678,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2877,Z4630⟩,⟨⟨Z755,Z6460,Z755,Z755⟩,(R u107 Z2235 107),Z3176,(R Z5047 u76 76)⟩,⟨⟨(R u87 Z1181 87),(R Z6855 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2480,Z3505,(R (R Z5356 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5696 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7368 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2759 u22 22),(R Z4108 u76 76)⟩,⟨⟨Z455,Z5855,Z455,Z455⟩,⟨(R Z1995 u104 104),(R Z7795 u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2963,Z4704⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6713,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u124 (R u107 Z2274 107) 124),Z3238,(R Z5217 u22 22)⟩,⟨⟨(R u87 Z1199 87),(R Z6900 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u113 Z2514 113),Z3616,(R Z5392 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5763 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1782,Z7439,Z1782,Z1782⟩,Z2784,(R Z4280 u84 84)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z6058,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u40 Z2061 40),Z2999,(R (R Z4957 u22 22) u76 76)⟩,⟨⟨Z999,(R Z6767 u16 16),Z999,Z999⟩,(R u109 Z2324 109),(R u124 Z3301 124),Z5278⟩,⟨⟨(R u92 (R u90 Z1344 90) 92),(R Z7059 u16 16),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u113 Z2549 113),Z3756,(R (R Z5452 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5493 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1492 29),(R Z7309 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u113 Z2617 113),Z3825⟩,⟨⟨(R u78 Z291 78),Z5800,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1884 u104 104),(R Z7577 u64 64),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u40 Z2846 40),(R Z4560 u96 96)⟩,⟨⟨(R u78 Z718 78),Z6406,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u43 Z2213 43),(R u124 (R u92 Z3098 92) 124),(R Z5029 u76 76)⟩,⟨⟨Z1140,Z6801,Z1140,Z1140⟩,(R u109 (R u78 Z2364 78) 109),Z3460,(R (R (R Z5315 u22 22) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5670 u91 91) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1588 29),(R Z7339 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2712 113),Z3886⟩,⟨⟨(R u8 Z356 8),Z5826,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u40 Z1955 40),(R Z7686 u64 64),(R u40 Z1955 40),(R u40 Z1955 40)⟩,Z2888,Z4648⟩,⟨⟨Z773,(R Z6490 u64 64),Z773,Z773⟩,(R u107 Z2240 107),Z3186,(R (R Z5196 u84 84) u91 91)⟩,⟨⟨(R u87 Z1185 87),Z6874,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R Z2485 u104 104),Z3521,(R (R Z5362 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5703 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1742,(R (R Z7396 u16 16) u64 64),Z1742,Z1742⟩,Z2770,(R Z4196 u22 22)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5862,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z2043 u104 104),(R Z7817 u64 64),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u124 Z2973 124),(R (R Z4922 u22 22) u76 76)⟩,⟨⟨(R Z906 u22 22),Z6722,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u45 Z2308 45),Z3255,(R (R Z5248 u91 91) u96 96)⟩,⟨⟨Z1219,(R Z6924 u16 16),Z1219,Z1219⟩,(R u113 Z2518 113),Z3632,(R Z5399 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5768 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u107 Z1819 107),Z7463,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2795,(R Z4308 u84 84)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6126,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u40 (R u8 Z2067 8) 40),(R u124 (R u107 Z3028 107) 124),(R (R Z4961 u22 22) u76 76)⟩,⟨⟨Z1008,(R Z6772 u16 16),Z1008,Z1008⟩,(R u109 Z2328 109),Z3322,Z5284⟩,⟨⟨(R u92 (R u90 Z1349 90) 92),(R (R Z7067 u16 16) u64 64),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2553 113),Z3762,(R (R Z5466 u22 22) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5472 u22 22) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1382 u28 28),(R Z7151 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2558 113),Z3793⟩,⟨⟨(R u65 Z226 65),(R Z5779 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u40 Z1849 40),Z7507,(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u87 Z2820 87),(R Z4478 u91 91)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6198,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u109 (R u107 Z2139 107) 109),(R u124 Z3079 124),(R (R Z4998 u76 76) u91 91)⟩,⟨⟨(R Z1093 u93 93),Z6781,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u45 Z2334 45),Z3328,Z5291⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5499 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z7321 u16 16),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,Z2660,Z3861⟩,⟨⟨(R u8 Z302 8),Z5807,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1889 u104 104),(R Z7604 u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u40 Z2859 40),(R Z4576 u96 96)⟩,⟨⟨(R u78 Z723 78),Z6430,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u107 Z2226 107),(R u109 Z3134 109),(R Z5035 u76 76)⟩,⟨⟨Z1147,Z6820,Z1147,Z1147⟩,(R u45 (R u43 Z2395 43) 45),Z3489,(R (R Z5321 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5679 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7349 u16 16),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2720 113),(R Z4086 u76 76)⟩,⟨⟨(R u8 Z365 8),Z5834,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1986,Z7778,Z1986,Z1986⟩,(R u49 Z2902 49),Z4668⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),Z6588,(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,(R u43 Z2247 43),Z3208,(R Z5206 u84 84)⟩,⟨⟨(R u87 Z1191 87),(R Z6885 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u113 Z2506 113),Z3575,(R (R Z5378 u84 84) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5755 u96 96),Z141,Z141⟩,⟨Z1769,Z7406,Z1769,Z1769⟩,Z2776,Z4232⟩,⟨⟨(R u90 Z505 90),Z5972,(R u90 Z505 90),(R u90 Z505 90)⟩,(R u40 Z2051 40),(R u124 Z2983 124),(R (R (R Z4937 u22 22) u76 76) u84 84)⟩,⟨⟨(R u87 Z981 87),Z6736,(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 Z2315 109),Z3263,(R Z5257 u91 91)⟩,⟨⟨Z1254,(R Z7008 u64 64),Z1254,Z1254⟩,(R u49 Z2525 49),Z3641,(R Z5411 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5477 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1468 29),(R Z7293 u16 16),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2591 49),Z3810⟩,⟨⟨(R u65 Z239 65),(R Z5785 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1866,Z7535,Z1866,Z1866⟩,(R u87 Z2828 87),(R Z4494 u91 91)⟩,⟨⟨(R u78 Z700 78),(R Z6264 u16 16),(R u78 Z700 78),(R u78 Z700 78)⟩,Z2176,(R u124 (R u92 Z3087 92) 124),(R (R Z5016 u76 76) u96 96)⟩,⟨⟨Z1127,Z6788,Z1127,Z1127⟩,(R u109 Z2357 109),Z3378,Z5301⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5505 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1575 29),(R Z7328 u16 16),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u124 Z2671 124),Z3874⟩,⟨⟨(R u87 Z342 87),Z5813,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u109 Z1918 109),Z7656,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2871,Z4599⟩,⟨⟨(R Z748 u16 16),(R Z6446 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2232 107),(R u109 Z3145 109),(R Z5041 u76 76)⟩,⟨⟨(R u87 Z1178 87),Z6849,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3498,(R (R Z5326 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5685 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7363 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2748,(R Z4100 u76 76)⟩,⟨⟨(R u1 Z414 1),Z5845,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1992 u104 104),(R Z7790 u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u113 Z2937 113),Z4688⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6638,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2270 107),(R Z3234 u64 64),(R Z5214 u22 22)⟩,⟨⟨(R u87 Z1196 87),Z6889,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u113 Z2511 113),Z3613,(R Z5385 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5760 u96 96),Z161,Z161⟩,⟨Z1779,Z7425,Z1779,Z1779⟩,Z2781,Z4252⟩,⟨⟨(R u107 Z551 107),Z5994,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u40 (R u8 Z2058 8) 40),(R u124 (R u90 Z2988 90) 124),(R (R Z4947 u76 76) u84 84)⟩,⟨⟨Z993,(R Z6764 u16 16),Z993,Z993⟩,(R u109 Z2321 109),(R u124 Z3295 124),(R Z5273 u96 96)⟩,⟨⟨(R u92 (R u90 Z1336 90) 92),(R Z7055 u16 16),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u49 Z2529 49),Z3719,(R (R Z5448 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5487 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1477 29),(R (R Z7306 u16 16) u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2605 113),Z3817⟩,⟨⟨(R u78 Z282 78),Z5795,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1878,Z7558,Z1878,Z1878⟩,Z2840,(R Z4508 u91 91)⟩,⟨⟨(R u78 Z711 78),Z6350,(R u78 Z711 78),(R u78 Z711 78)⟩,Z2203,(R u124 (R u92 Z3094 92) 124),(R Z5024 u76 76)⟩,⟨⟨Z1133,Z6795,Z1133,Z1133⟩,(R u109 Z2361 109),Z3432,Z5308⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5666 u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1582,(R Z7334 u16 16),Z1582,Z1582⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨(R u87 Z346 87),Z5819,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1939,Z7679,Z1939,Z1939⟩,Z2879,Z4632⟩,⟨⟨Z756,Z6462,Z756,Z756⟩,(R u107 Z2237 107),(R Z3179 u64 64),(R Z5052 u76 76)⟩,⟨⟨(R u87 Z1182 87),Z6856,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R Z2482 u104 104),Z3506,(R (R Z5358 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5698 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7369 u16 16) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2762,(R Z4116 u76 76)⟩,⟨⟨Z459,Z5856,Z459,Z459⟩,⟨Z1996,(R Z7796 u64 64),Z1996,Z1996⟩,(R (R Z2970 u26 26) u60 60),Z4708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u124 (R u107 Z2276 107) 124),Z3239,(R Z5218 u22 22)⟩,⟨⟨(R u87 Z1200 87),(R Z6919 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u113 Z2515 113),Z3618,(R Z5393 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5764 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1807,Z7456,Z1807,Z1807⟩,Z2785,(R Z4282 u84 84)⟩,⟨⟨(R Z587 u16 16),Z6066,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u40 (R u8 Z2062 8) 40),(R u43 Z3011 43),(R (R Z4958 u22 22) u76 76)⟩,⟨⟨Z1001,(R Z6768 u16 16),Z1001,Z1001⟩,(R u109 Z2325 109),(R u124 Z3302 124),Z5280⟩,⟨⟨(R u92 (R u90 Z1345 90) 92),(R Z7061 u16 16),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u113 Z2550 113),Z3758,(R (R Z5453 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5494 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1519,(R Z7311 u16 16),Z1519,Z1519⟩,Z2626,Z3842⟩,⟨⟨Z292,Z5801,Z292,Z292⟩,⟨(R Z1885 u104 104),Z7583,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2847,(R Z4564 u96 96)⟩,⟨⟨(R u78 Z719 78),Z6414,(R u78 Z719 78),(R u78 Z719 78)⟩,(R u43 Z2214 43),(R u124 Z3099 124),(R Z5030 u76 76)⟩,⟨⟨Z1142,Z6803,Z1142,Z1142⟩,(R u109 (R u78 Z2365 78) 109),Z3462,(R (R (R Z5317 u22 22) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5671 u91 91) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1591,(R (R Z7342 u16 16) u64 64),Z1591,Z1591⟩,(R u113 Z2713 113),(R Z4056 u76 76)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5827,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u40 Z1956 40),(R Z7704 u64 64),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R Z2889 u104 104),Z4652⟩,⟨⟨Z774,(R Z6492 u64 64),Z774,Z774⟩,(R u107 Z2241 107),Z3188,(R (R Z5198 u84 84) u96 96)⟩,⟨⟨(R u87 Z1186 87),Z6875,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u49 Z2490 49),Z3524,(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5704 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1754,Z7399,Z1754,Z1754⟩,Z2771,(R Z4206 u91 91)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5864,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z2044 u104 104),Z7843,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u124 Z2975 124),(R Z4928 u76 76)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6723,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u45 Z2311 45),Z3258,(R Z5249 u91 91)⟩,⟨⟨(R u8 Z1220 8),(R (R Z6931 u16 16) u64 64),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u113 Z2519 113),Z3633,(R Z5401 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5769 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u107 Z1827 107),Z7479,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2810 u23 23),(R Z4344 u22 22)⟩,⟨⟨Z618,Z6134,Z618,Z618⟩,(R u40 (R u8 Z2068 8) 40),(R u124 (R u107 Z3031 107) 124),(R (R Z4962 u22 22) u76 76)⟩,⟨⟨Z1042,(R Z6774 u16 16),Z1042,Z1042⟩,Z2329,Z3324,Z5285⟩,⟨⟨(R u90 Z1351 90),Z7109,(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u113 Z2554 113),Z3763,(R (R Z5467 u22 22) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5473 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1383 u28 28),(R Z7179 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2576 49),Z3794⟩,⟨⟨(R u65 Z227 65),(R Z5781 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u40 Z1850 40),(R Z7511 u64 64),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2821,(R Z4484 u91 91)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6218,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 (R u92 Z3082 92) 124),(R (R Z5012 u76 76) u96 96)⟩,⟨⟨Z1122,Z6782,Z1122,Z1122⟩,(R u45 Z2335 45),Z3339,Z5293⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5501 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u78 Z1565 78),(R Z7323 u16 16),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u124 Z2662 124),Z3866⟩,⟨⟨(R u8 Z309 8),Z5809,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1890,(R Z7611 u64 64),Z1890,Z1890⟩,Z2867,Z4592⟩,⟨⟨Z724,Z6434,Z724,Z724⟩,(R u107 Z2228 107),(R u109 Z3137 109),(R Z5037 u76 76)⟩,⟨⟨(R u87 Z1175 87),Z6824,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3491,(R (R Z5322 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5680 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7350 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2726 113),(R Z4088 u76 76)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5837,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1988,(R Z7781 u64 64),Z1988,Z1988⟩,(R u113 Z2921 113),Z4672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6594,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2249 43),Z3209,(R Z5207 u84 84)⟩,⟨⟨(R u87 Z1192 87),Z6886,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u113 Z2507 113),Z3578,(R (R Z5380 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5756 u96 96),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1770,Z7408,Z1770,Z1770⟩,Z2778,Z4236⟩,⟨⟨(R u43 Z519 43),Z5976,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u40 (R u8 Z2053 8) 40),(R u124 Z2984 124),(R (R (R Z4940 u76 76) u84 84) u91 91)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6739,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u109 Z2316 109),(R u124 Z3291 124),(R Z5268 u96 96)⟩,⟨⟨(R Z1278 u26 26),Z7011,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u49 Z2526 49),Z3651,(R Z5413 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5480 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1471 29),(R Z7294 u16 16),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2602 113),Z3811⟩,⟨⟨Z244,(R Z5788 u96 96),Z244,Z244⟩,⟨Z1867,(R Z7538 u64 64),Z1867,Z1867⟩,(R u87 Z2831 87),(R Z4496 u91 91)⟩,⟨⟨(R u78 Z702 78),Z6296,(R u78 Z702 78),(R u78 Z702 78)⟩,Z2177,(R u124 Z3089 124),(R (R Z5017 u76 76) u96 96)⟩,⟨⟨Z1128,Z6790,Z1128,Z1128⟩,(R u109 Z2358 109),Z3380,Z5302⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5663 u91 91) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1576 29),(R Z7329 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R Z2677 u84 84),Z3875⟩,⟨⟨(R u87 Z343 87),Z5816,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u109 Z1924 109),(R Z7659 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2873,Z4614⟩,⟨⟨(R Z749 u16 16),Z6450,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2233 107),(R Z3153 u93 93),(R Z5043 u76 76)⟩,⟨⟨(R u87 Z1179 87),Z6851,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2435,Z3500,(R (R (R Z5353 u84 84) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5688 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7365 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2756 u22 22),(R Z4104 u76 76)⟩,⟨⟨(R u65 Z434 65),Z5846,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1993 u104 104),Z7791,(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2942,Z4692⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6694,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u124 (R u107 Z2271 107) 124),(R Z3235 u64 64),(R Z5215 u22 22)⟩,⟨⟨(R u87 Z1197 87),Z6892,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u113 Z2512 113),Z3614,(R Z5388 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5761 u96 96),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1780,Z7429,Z1780,Z1780⟩,Z2782,(R (R Z4266 u84 84) u91 91)⟩,⟨⟨(R u107 Z556 107),Z5996,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u40 (R u8 Z2059 8) 40),(R u90 Z2990 90),(R (R (R Z4954 u22 22) u76 76) u91 91)⟩,⟨⟨Z995,(R Z6765 u16 16),Z995,Z995⟩,(R u109 Z2322 109),(R u124 Z3296 124),(R Z5275 u96 96)⟩,⟨⟨(R u90 Z1341 90),(R Z7056 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2530 49),Z3733,(R (R Z5449 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5488 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1489 29),(R Z7307 u16 16),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u113 Z2614 113),Z3818⟩,⟨⟨Z283,Z5796,Z283,Z283⟩,⟨Z1879,(R Z7560 u64 64),Z1879,Z1879⟩,Z2841,(R Z4512 u91 91)⟩,⟨⟨(R u78 Z712 78),Z6356,(R u78 Z712 78),(R u78 Z712 78)⟩,Z2204,(R u124 (R u92 Z3096 92) 124),(R Z5027 u76 76)⟩,⟨⟨Z1134,Z6797,Z1134,Z1134⟩,(R u109 (R u78 Z2362 78) 109),Z3434,Z5309⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5667 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1584 29),(R Z7335 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u49 Z2694 49),Z3883⟩,⟨⟨(R Z348 u72 72),Z5823,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1943,(R Z7681 u64 64),Z1943,Z1943⟩,Z2881,Z4636⟩,⟨⟨Z758,Z6466,Z758,Z758⟩,(R u107 Z2238 107),(R Z3181 u64 64),(R Z5053 u76 76)⟩,⟨⟨(R u87 Z1183 87),Z6858,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R Z2483 u104 104),Z3517,(R (R Z5359 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5700 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7376 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2764,(R Z4120 u76 76)⟩,⟨⟨Z463,Z5858,Z463,Z463⟩,⟨(R u40 Z2006 40),Z7798,(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R Z2971 u26 26),Z4720⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z6718,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,(R u45 Z2300 45),Z3241,(R Z5220 u22 22)⟩,⟨⟨Z1201,(R Z6920 u16 16),Z1201,Z1201⟩,(R u113 Z2516 113),Z3619,(R Z5395 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5766 u96 96),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u107 Z1815 107),Z7457,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2786,(R Z4294 u84 84)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6102,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u40 (R u8 Z2064 8) 40),(R u43 Z3016 43),(R (R Z4959 u22 22) u76 76)⟩,⟨⟨Z1002,(R Z6770 u16 16),Z1002,Z1002⟩,(R u109 Z2326 109),(R u124 Z3307 124),Z5281⟩,⟨⟨(R u92 (R u90 Z1347 90) 92),(R Z7064 u16 16),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u113 Z2551 113),Z3759,(R (R Z5464 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5495 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1523 29),(R Z7315 u16 16),(R u29 Z1523 29),(R u29 Z1523 29)⟩,Z2628,Z3847⟩,⟨⟨(R u78 Z293 78),Z5802,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1886 u104 104),(R Z7587 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u40 Z2850 40),(R Z4570 u96 96)⟩,⟨⟨(R u78 Z720 78),Z6416,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u43 Z2221 43),(R u45 Z3108 45),(R Z5031 u76 76)⟩,⟨⟨Z1143,(R Z6805 u64 64),Z1143,Z1143⟩,(R u45 (R u43 Z2383 43) 45),Z3465,(R (R Z5318 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5673 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1618 87),(R Z7344 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2714 113),(R (R Z4060 u76 76) u84 84)⟩,⟨⟨(R u8 Z359 8),Z5828,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u40 Z1959 40),(R Z7711 u64 64),(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R Z2890 u104 104),Z4654⟩,⟨⟨Z775,Z6526,Z775,Z775⟩,(R u43 Z2243 43),Z3195,(R Z5199 u84 84)⟩,⟨⟨(R u87 Z1188 87),(R Z6877 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u49 Z2491 49),Z3525,(R (R Z5375 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5707 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1755,Z7400,Z1755,Z1755⟩,Z2773,(R Z4208 u91 91)⟩,⟨⟨(R u78 Z492 78),Z5865,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z2046 u104 104),(R Z7847 u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u124 (R u90 Z2976 90) 124),(R Z4929 u76 76)⟩,⟨⟨(R u90 Z926 90),(R Z6730 u64 64),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u45 Z2312 45),Z3260,(R Z5250 u91 91)⟩,⟨⟨(R u8 Z1221 8),Z6973,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2521 113),Z3635,(R Z5404 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5773 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u107 Z1828 107),Z7480,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2815,(R Z4350 u22 22)⟩,⟨⟨(R u45 Z633 45),Z6142,(R u45 Z633 45),(R u45 Z633 45)⟩,(R u40 (R u8 Z2069 8) 40),(R u124 (R u107 Z3033 107) 124),(R (R Z4964 u22 22) u76 76)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6775 u16 16),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u45 Z2330 45),Z3325,Z5286⟩,⟨⟨(R u90 Z1353 90),(R Z7117 u64 64),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2555 113),Z3764,(R (R Z5468 u22 22) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17867 ok17867)
