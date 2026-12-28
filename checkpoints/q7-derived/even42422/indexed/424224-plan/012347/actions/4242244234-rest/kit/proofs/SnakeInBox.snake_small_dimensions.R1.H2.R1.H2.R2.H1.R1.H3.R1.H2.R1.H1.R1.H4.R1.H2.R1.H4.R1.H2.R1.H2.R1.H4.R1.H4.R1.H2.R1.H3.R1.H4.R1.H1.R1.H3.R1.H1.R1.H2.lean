import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33631 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214327) (lf 3589) (lf 3589)) (node (lf 31321313959) (lf 6766963657297936) (lf 31321313959) (lf 31321313959)) (node (lf 14112033289) (lf 28504533056) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 25275955236) (lf 62770855) (lf 62770855))) (node (node (lf 52761221) (lf 199021) (lf 52761221) (lf 52761221)) (node (lf 32123999887) (lf 6415121812836382) (lf 32123999887) (lf 32123999887)) (node (lf 32132931275) (lf 7895069038252096) (lf 32132931275) (lf 32132931275)) (node (lf 15195741743) (lf 26355992636) (lf 15195741743) (lf 15195741743))) (node (node (lf 28089589385) (lf 13425306530856) (lf 28089589385) (lf 28089589385)) (node (lf 25685227179) (lf 23129511976) (lf 25685227179) (lf 25685227179)) (node (lf 108179) (lf 55403570) (lf 108179) (lf 108179)) (lf 25579378755668)) (node (node (lf 5155429569463331854) (lf 17480967322678) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34275683999) (lf 7262022529488940) (lf 34275683999) (lf 34275683999)) (node (lf 113357) (lf 38807564) (lf 113357) (lf 113357)) (lf 9024756340341950))) (node (node (node (lf 68101) (lf 200005) (lf 68101) (lf 68101)) (node (lf 25144153739) (lf 11839109879824) (lf 25144153739) (lf 25144153739)) (node (lf 15970888682692) (lf 53540940) (lf 15970888682692) (lf 15970888682692)) (node (lf 32407669449) (lf 24739606566) (lf 32407669449) (lf 32407669449))) (node (node (lf 13904191757451) (lf 211325) (lf 13904191757451) (lf 13904191757451)) (node (lf 16654588003474) (lf 8948671500015646) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187877453) (lf 15418965147712) (lf 15187877453) (lf 15187877453)) (node (lf 34288291503) (lf 31193092176) (lf 34288291503) (lf 34288291503))) (node (node (lf 55913107) (lf 15416291016748) (lf 55913107) (lf 55913107)) (node (lf 8740173357) (lf 6767928951204904) (lf 8740173357) (lf 8740173357)) (node (lf 60999) (lf 14526166108222) (lf 60999) (lf 60999)) (lf 67497717)) (node (node (lf 85667) (lf 15418975371328) (lf 85667) (lf 85667)) (node (lf 25954187961) (lf 25010140206) (lf 25954187961) (lf 25954187961)) (node (lf 17622443342032) (lf 54566924) (lf 17622443342032) (lf 17622443342032)) (lf 67501793))) (node (node (node (lf 51726981) (lf 218447) (lf 51726981) (lf 51726981)) (node (lf 14641550861) (lf 32250060816) (lf 14641550861) (lf 14641550861)) (node (lf 10354461197) (lf 66649212) (lf 10354461197) (lf 10354461197)) (node (lf 62248619) (lf 8389845784776742) (lf 62248619) (lf 62248619))) (node (node (lf 27821153931) (lf 13423421184016) (lf 27821153931) (lf 27821153931)) (node (lf 24878337687) (lf 27690310686) (lf 24878337687) (lf 24878337687)) (node (lf 15187874321) (lf 15420575760460) (lf 15187874321) (lf 15187874321)) (node (lf 15195230801) (lf 8386961982651448) (lf 15195230801) (lf 15195230801))) (node (node (lf 48049799) (lf 51211318) (lf 48049799) (lf 48049799)) (node (lf 17062723127) (lf 6415536008748076) (lf 17062723127) (lf 17062723127)) (node (lf 47691) (lf 8385168833792008) (lf 47691) (lf 47691)) (lf 33356411)) (node (node (lf 5298136284355380230) (lf 15420594372684) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840188786643076100) (lf 7894516866514990) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 6696457205206030) (lf 124611) (lf 124611)) (lf 204041))) (node (node (node (lf 9808650761) (lf 207763) (lf 9808650761) (lf 9808650761)) (node (lf 8468059687) (lf 7262018771392528) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068976836) (lf 17479207811126) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408721101) (lf 8386960103603242) (lf 32408721101) (lf 32408721101))) (node (node (lf 7259957204161670) (lf 42810398) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50688695) (lf 7261196016713758) (lf 50688695) (lf 50688695)) (node (lf 30253882001) (lf 8953353282838624) (lf 30253882001) (lf 30253882001)) (node (lf 9023792654438608) (lf 7331843934292030) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 95899) (lf 58803808) (lf 95899) (lf 95899)) (node (lf 25954186911) (lf 7471616935095340) (lf 25954186911) (lf 25954186911)) (node (lf 108187) (lf 8175711867140104) (lf 108187) (lf 108187)) (lf 6849983639568037948)) (node (node (lf 7661178405) (lf 32255047792) (lf 7661178405) (lf 7661178405)) (node (lf 101959) (lf 30112530486) (lf 101959) (lf 101959)) (node (lf 62245573) (lf 8389842563551246) (lf 62245573) (lf 62245573)) (lf 220447)))) (node (node (node (node (lf 75397) (lf 210235) (lf 75397) (lf 75397)) (node (lf 31317117577) (lf 8455813530144784) (lf 31317117577) (lf 31317117577)) (node (lf 5912387393181747208) (lf 34141699136) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 119401) (lf 31718430756) (lf 119401) (lf 119401))) (node (node (lf 52777609) (lf 205711) (lf 52777609) (lf 52777609)) (node (lf 32128196239) (lf 11566111019038) (lf 32128196239) (lf 32128196239)) (node (lf 32132931215) (lf 7895343916161088) (lf 32132931215) (lf 32132931215)) (node (lf 34288819947) (lf 31993158716) (lf 34288819947) (lf 34288819947))) (node (node (lf 27955371144) (lf 22591371304) (lf 27955371144) (lf 27955371144)) (node (lf 25416259227) (lf 8948810281147432) (lf 25416259227) (lf 25416259227)) (node (lf 6128138514200037396) (lf 55408700) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 126583)) (node (node (lf 15281266963598) (lf 14044994508858) (lf 15281266963598) (lf 15281266963598)) (node (lf 8950050334534814) (lf 8950872402335788) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 48671) (lf 12941289080844) (lf 48671) (lf 48671)) (lf 131713))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 31587128971) (lf 7893275889392656) (lf 31587128971) (lf 31587128971)) (node (lf 15970888681608) (lf 32266313806) (lf 15970888681608) (lf 15970888681608)) (node (lf 63296201) (lf 31182082086) (lf 63296201) (lf 63296201))) (node (node (lf 4830535838627795972) (lf 217469) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8470687283) (lf 6767377853209630) (lf 8470687283) (lf 8470687283)) (node (lf 10892382737) (lf 17480549988416) (lf 10892382737) (lf 10892382737)) (node (lf 8953355324476590) (lf 31736256616) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 55913093) (lf 26217609260) (lf 55913093) (lf 55913093)) (node (lf 25953662637) (lf 7472303592996904) (lf 25953662637) (lf 25953662637)) (node (lf 108231) (lf 17620555857982) (lf 108231) (lf 108231)) (lf 67497657)) (node (node (lf 10276865685341188) (lf 25812596800) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17618139969720) (lf 27694505006) (lf 17618139969720) (lf 17618139969720)) (node (lf 118501) (lf 67174412) (lf 118501) (lf 118501)) (lf 34560918209))) (node (node (node (lf 10228231) (lf 214357) (lf 10228231) (lf 10228231)) (node (lf 14645746189) (lf 6767925729979408) (lf 14645746189) (lf 14645746189)) (node (lf 14649952781) (lf 8949636793922614) (lf 14649952781) (lf 14649952781)) (node (lf 65918635) (lf 25277528106) (lf 65918635) (lf 65918635))) (node (node (lf 23529857679) (lf 13424763366416) (lf 23529857679) (lf 23529857679)) (node (lf 8668436978558118) (lf 41482270) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 32401366733) (lf 17482160601164) (lf 32401366733) (lf 32401366733)) (node (lf 12956660217206864) (lf 7331431348993084) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 48573065) (lf 50415168) (lf 48573065) (lf 48573065)) (node (lf 8471211567) (lf 25814925356) (lf 8471211567) (lf 8471211567)) (node (lf 38427) (lf 7330049980126216) (lf 38427) (lf 38427)) (lf 66975475)) (node (node (lf 23532490375) (lf 15420862808142) (lf 23532490375) (lf 23532490375)) (node (lf 30789702341) (lf 14179598638126) (lf 30789702341) (lf 30789702341)) (node (lf 28627557) (lf 25538624526) (lf 28627557) (lf 28627557)) (lf 200975))) (node (node (node (lf 9293627406684678) (lf 217441) (lf 9293627406684678) (lf 9293627406684678)) (node (lf 14910510607) (lf 7895474912664592) (lf 14910510607) (lf 14910510607)) (node (lf 16247378252996) (lf 13219136569402) (lf 16247378252996) (lf 16247378252996)) (node (lf 32408717997) (lf 8390121199556650) (lf 32408717997) (lf 32408717997))) (node (node (lf 74257) (lf 13425303909406) (lf 74257) (lf 74257)) (node (lf 50688681) (lf 13765134290974) (lf 50688681) (lf 50688681)) (node (lf 32401363601) (lf 58527752) (lf 32401363601) (lf 32401363601)) (node (lf 17624595026128) (lf 8319480261300286) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 49100435) (lf 83580) (lf 49100435) (lf 49100435)) (node (lf 34276212407) (lf 7049679344792620) (lf 34276212407) (lf 34276212407)) (node (lf 8811378329097370) (lf 8175849306094600) (lf 8811378329097370) (lf 8811378329097370)) (lf 6886012574028586078)) (node (node (lf 14107824679) (lf 34134097020) (lf 14107824679) (lf 14107824679)) (node (lf 54366919) (lf 25818595386) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 25271760916) (lf 60132005) (lf 60132005)) (lf 200999)))) (node (node (node (node (lf 75399) (lf 209815) (lf 75399) (lf 75399)) (node (lf 15967659052168) (lf 23123220496) (lf 15967659052168) (lf 15967659052168)) (node (lf 31325523653) (lf 30117249096) (lf 31325523653) (lf 31325523653)) (node (lf 12674084653010984) (lf 9020140561659940) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 11278859) (lf 216433) (lf 11278859) (lf 11278859)) (node (lf 16380782793870) (lf 6415396690745374) (lf 16380782793870) (lf 16380782793870)) (node (lf 8389164252632262) (lf 7473268886903872) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409243343) (lf 31188373566) (lf 32409243343) (lf 32409243343))) (node (node (lf 40708755) (lf 51206188) (lf 40708755) (lf 40708755)) (node (lf 33738815147) (lf 26887622696) (lf 33738815147) (lf 33738815147)) (node (lf 32939281045) (lf 55418960) (lf 32939281045) (lf 32939281045)) (lf 130807)) (node (node (lf 25443857) (lf 26221279290) (lf 25443857) (lf 25443857)) (node (lf 98881) (lf 8951422158153772) (lf 98881) (lf 98881)) (node (lf 114335) (lf 44585996) (lf 114335) (lf 114335)) (lf 17347437153))) (node (node (node (lf 9710085) (lf 203083) (lf 9710085) (lf 9710085)) (node (lf 8245948021818506) (lf 24465402896) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5948486421909898250) (lf 32267886676) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 8460291869348008) (lf 8386822127777830) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 73231) (lf 211867) (lf 73231) (lf 73231)) (node (lf 15986880039) (lf 7893277768440862) (lf 15986880039) (lf 15986880039)) (node (lf 13040392777) (lf 8952250549977160) (lf 13040392777) (lf 13040392777)) (node (lf 8953285932850350) (lf 34421669996) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 77459) (lf 51207214) (lf 77459) (lf 77459)) (node (lf 25819444396) (lf 8950047231737896) (lf 25819444396) (lf 25819444396)) (node (lf 114327) (lf 35657736) (lf 114327) (lf 114327)) (lf 64344761)) (node (node (lf 30781297317) (lf 14045667956808) (lf 30781297317) (lf 30781297317)) (node (lf 34410428600) (lf 45676590) (lf 34410428600) (lf 34410428600)) (node (lf 117411) (lf 15968447265804) (lf 117411) (lf 117411)) (lf 34557248193))) (node (node (node (lf 43848327) (lf 210263) (lf 43848327) (lf 43848327)) (node (lf 31859235493) (lf 7050087903559696) (lf 31859235493) (lf 31859235493)) (node (lf 5984586550283110412) (lf 13218599698486) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16806894181) (lf 34404368426) (lf 16806894181) (lf 16806894181))) (node (node (lf 27824823947) (lf 14044983498768) (lf 27824823947) (lf 27824823947)) (node (lf 8668436843023510) (lf 12528183700510) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 28105872017) (lf 8953350866919502) (lf 28105872017) (lf 28105872017)) (node (lf 34557255405) (lf 7331843665856572) (lf 34557255405) (lf 34557255405))) (node (node (lf 48311432) (lf 52528712) (lf 48311432) (lf 48311432)) (node (lf 17062196783) (lf 28499290156) (lf 17062196783) (lf 17062196783)) (node (lf 113363) (lf 26342361096) (lf 113363) (lf 113363)) (lf 65918651)) (node (node (lf 31052357287) (lf 16521179750484) (lf 31052357287) (lf 31052357287)) (node (lf 30788651653) (lf 16516060864558) (lf 30788651653) (lf 30788651653)) (node (lf 28625445) (lf 34397028366) (lf 28625445) (lf 28625445)) (lf 199957))) (node (node (node (lf 27015844487) (lf 197987) (lf 27015844487) (lf 27015844487)) (node (lf 14914706959) (lf 8459661820870672) (lf 14914706959) (lf 14914706959)) (node (lf 14919441935) (lf 8458430507424826) (lf 14919441935) (lf 14919441935)) (node (lf 16524545476780) (lf 25281198136) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 4464137) (lf 14594742986782) (lf 4464137) (lf 4464137)) (node (lf 95803) (lf 14177451154462) (lf 95803) (lf 95803)) (node (lf 8458639374389392) (lf 58530830) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 65923827) (lf 8390123883911230) (lf 65923827) (lf 65923827))) (node (node (lf 49362068) (lf 13425310200886) (lf 49362068) (lf 49362068)) (node (lf 25684700847) (lf 8457054238831660) (lf 25684700847) (lf 25684700847)) (node (lf 24422989) (lf 9021511193108488) (lf 24422989) (lf 24422989)) (lf 6885977045520137278)) (node (node (lf 14103628297) (lf 21244165136) (lf 14103628297) (lf 14103628297)) (node (lf 54365831) (lf 28502960186) (lf 54365831) (lf 54365831)) (node (lf 27577895) (lf 22323153956) (lf 27577895) (lf 27577895)) (lf 210223)))) (node (node (node (node (lf 83595) (lf 217409) (lf 83595) (lf 83595)) (node (lf 5372023466279846922) (lf 7189451003418640) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31327621829) (lf 27702369356) (lf 31327621829) (lf 31327621829)) (node (lf 61198025) (lf 8177090014781476) (lf 61198025) (lf 61198025))) (node (node (lf 44899979) (lf 203659) (lf 44899979) (lf 44899979)) (node (lf 10774259140674578) (lf 7259821627168798) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8389164117101710) (lf 7895893671979072) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409231023) (lf 27968708676) (lf 32409231023) (lf 32409231023))) (node (node (lf 76309) (lf 14041901471788) (lf 76309) (lf 76309)) (node (lf 8809175004828826) (lf 30108860456) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 45651) (lf 62498414) (lf 45651) (lf 45651)) (lf 64874167)) (node (node (lf 20003) (lf 14044585826368) (lf 20003) (lf 20003)) (node (lf 17331157561) (lf 16515792429100) (lf 17331157561) (lf 17331157561)) (node (lf 34553051857) (lf 46687244) (lf 34553051857) (lf 34553051857)) (lf 17346912833))) (node (node (node (lf 43324037) (lf 210255) (lf 43324037) (lf 43324037)) (node (lf 6051088909) (lf 27418204176) (lf 6051088909) (lf 6051088909)) (node (lf 61710027) (lf 58783840) (lf 61710027) (lf 61710027)) (node (lf 28087851) (lf 9020278269049894) (lf 28087851) (lf 28087851))) (node (node (lf 10615537167) (lf 219519) (lf 10615537167) (lf 10615537167)) (node (lf 25684176563) (lf 25005945886) (lf 25684176563) (lf 25684176563)) (node (lf 13040392721) (lf 7895482965728332) (lf 13040392721) (lf 13040392721)) (node (lf 15195757137) (lf 7331430006815794) (lf 15195757137) (lf 15195757137))) (node (node (lf 41758355) (lf 15419380908078) (lf 41758355) (lf 41758355)) (node (lf 8740697631) (lf 16515255558184) (lf 8740697631) (lf 8740697631)) (node (lf 16934842764438) (lf 6624438387743752) (lf 16934842764438) (lf 16934842764438)) (lf 33081643192)) (node (node (lf 15690632610948) (lf 16519569137736) (lf 15690632610948) (lf 15690632610948)) (node (lf 102083) (lf 7893829671742510) (lf 102083) (lf 102083)) (node (lf 118435) (lf 16245742149644) (lf 118435) (lf 118435)) (lf 205711))) (node (node (node (lf 52240007) (lf 210267) (lf 52240007) (lf 52240007)) (node (lf 31724755626) (lf 13213499424784) (lf 31724755626) (lf 31724755626)) (node (lf 29717011141) (lf 14180672379958) (lf 29717011141) (lf 29717011141)) (node (lf 16805829165) (lf 8316453919946794) (lf 16805829165) (lf 16805829165))) (node (node (lf 27829018247) (lf 13422887981086) (lf 27829018247) (lf 27829018247)) (node (lf 21449081646120) (lf 12803061609502) (lf 21449081646120) (lf 21449081646120)) (node (lf 30253882057) (lf 16521161138260) (lf 30253882057) (lf 30253882057)) (node (lf 34557254377) (lf 8177093236006972) (lf 34557254377) (lf 34557254377))) (node (node (lf 15482395) (lf 54101582) (lf 15482395) (lf 15482395)) (node (lf 17062194719) (lf 34136456236) (lf 17062194719) (lf 17062194719)) (node (lf 128735) (lf 31979527176) (lf 128735) (lf 128735)) (lf 16807942717)) (node (node (lf 8104385361822854) (lf 16522790363232) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 7473132551373956) (lf 26891292726) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 7331425174977550) (lf 64344805) (lf 64344805)) (lf 213279))) (node (node (node (lf 38081157) (lf 201065) (lf 38081157) (lf 38081157)) (node (lf 23533014671) (lf 8953342545420304) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732878) (lf 16517671477306) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16524543891628) (lf 31186800696) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 10876099081) (lf 26213939230) (lf 10876099081) (lf 10876099081)) (node (lf 8471209515) (lf 8952244912832542) (lf 8471209515) (lf 8471209515)) (node (lf 43603) (lf 55397414) (lf 43603) (lf 43603)) (node (lf 8813030826419378) (lf 9023170124238928) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29577262228) (lf 15419383005238) (lf 29577262228) (lf 29577262228)) (node (lf 34275686063) (lf 7895066353897516) (lf 34275686063) (lf 34275686063)) (node (lf 59095757) (lf 12938336279564) (lf 59095757) (lf 59095757)) (lf 34291445439)) (node (node (lf 24874667685) (lf 6133644954980368) (lf 24874667685) (lf 24874667685)) (node (lf 14112034373) (lf 34140126266) (lf 14112034373) (lf 14112034373)) (node (lf 61198023) (lf 6626366291203108) (lf 61198023) (lf 61198023)) (lf 219439))))) (node (node (node (node (node (lf 5637) (lf 198969) (lf 5637) (lf 5637)) (node (lf 31317118601) (lf 7189176125509648) (lf 31317118601) (lf 31317118601)) (node (lf 14114132489) (lf 30115151936) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 25544391716) (lf 64868007) (lf 64868007))) (node (node (lf 44376713) (lf 200045) (lf 44376713) (lf 44376713)) (node (lf 25681546895) (lf 6555859302240286) (lf 25681546895) (lf 25681546895)) (node (lf 28105873039) (lf 8458018995867712) (lf 28105873039) (lf 28105873039)) (node (lf 17074804271) (lf 27966611516) (lf 17074804271) (lf 17074804271))) (node (node (lf 38083720) (lf 13216730873896) (lf 38083720) (lf 38083720)) (node (lf 33738816187) (lf 23397948456) (lf 33738816187) (lf 33738816187)) (node (lf 109141) (lf 55406648) (lf 109141) (lf 109141)) (lf 64349909)) (node (node (lf 25677344399) (lf 13219146793018) (lf 25677344399) (lf 25677344399)) (node (lf 34275679903) (lf 7895341231806508) (lf 34275679903) (lf 34275679903)) (node (lf 49759) (lf 13488899500044) (lf 49759) (lf 49759)) (lf 9024756338244798))) (node (node (node (lf 3412485) (lf 202053) (lf 3412485) (lf 3412485)) (node (lf 31590275755) (lf 8948669620967440) (lf 31590275755) (lf 31590275755)) (node (lf 14320680929416) (lf 34144844876) (lf 14320680929416) (lf 14320680929416)) (node (lf 61197001) (lf 25276479526) (lf 61197001) (lf 61197001))) (node (node (lf 10346570253) (lf 212349) (lf 10346570253) (lf 10346570253)) (node (lf 16655124874386) (lf 23395327006) (lf 16655124874386) (lf 16655124874386)) (node (lf 10892384785) (lf 8952249476235328) (lf 10892384785) (lf 10892384785)) (node (lf 32138698415) (lf 31729965136) (lf 32138698415) (lf 32138698415))) (node (node (lf 55913107) (lf 15419380383788) (lf 55913107) (lf 55913107)) (node (lf 16794286651) (lf 7893828866436136) (lf 16794286651) (lf 16794286651)) (node (lf 36375) (lf 16383605267518) (lf 36375) (lf 36375)) (lf 64875241)) (node (node (lf 87715) (lf 15419385626688) (lf 87715) (lf 87715)) (node (lf 34544647869) (lf 25815449646) (lf 34544647869) (lf 34544647869)) (node (lf 34418834640) (lf 60870668) (lf 34418834640) (lf 34418834640)) (lf 67501761))) (node (node (node (lf 13491068014725) (lf 221519) (lf 13491068014725) (lf 13491068014725)) (node (lf 8199096845) (lf 37812240) (lf 8199096845) (lf 8199096845)) (node (lf 14651005509) (lf 6768205708162102) (lf 14651005509) (lf 14651005509)) (node (lf 65920747) (lf 8390120662685734) (lf 65920747) (lf 65920747))) (node (node (lf 21378702983) (lf 13423689620496) (lf 21378702983) (lf 21378702983)) (node (lf 33200369319) (lf 28495620126) (lf 33200369319) (lf 33200369319)) (node (lf 15192072721) (lf 8952251086848076) (lf 15192072721) (lf 15192072721)) (node (lf 17343765073) (lf 9020280684969016) (lf 17343765073) (lf 17343765073))) (node (node (lf 39660169) (lf 48842298) (lf 39660169) (lf 39660169)) (node (lf 8740691487) (lf 6556273498151980) (lf 8740691487) (lf 8740691487)) (node (lf 63069) (lf 22315813896) (lf 63069) (lf 63069)) (lf 32831083)) (node (node (lf 5299825684777029154) (lf 16520106008652) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336398889988) (lf 8457466824130606) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 9018625780370446) (lf 124579) (lf 124579)) (lf 206089))) (node (node (node (lf 9291425160367108) (lf 211297) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 6319525391) (lf 7895337473710096) (lf 6319525391) (lf 6319525391)) (node (lf 15146256012484) (lf 7190831030108218) (lf 15146256012484) (lf 15146256012484)) (node (lf 32408721069) (lf 9020278805920810) (lf 32408721069) (lf 32408721069))) (node (node (lf 7259959083474570) (lf 51199006) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 48590505) (lf 7472302250819614) (lf 48590505) (lf 48590505)) (node (lf 32401365649) (lf 17484844955744) (lf 32401365649) (lf 32401365649)) (node (lf 17624595028200) (lf 8176268870715454) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 41760403) (lf 58820192) (lf 41760403) (lf 41760403)) (node (lf 34276212411) (lf 7893829403307052) (lf 34276212411) (lf 34276212411)) (node (lf 128715) (lf 9020136803563528) (lf 128715) (lf 128715)) (lf 6849877879488034876)) (node (node (lf 5513169417) (lf 32263436400) (lf 5513169417) (lf 5513169417)) (node (lf 20746823) (lf 32260022326) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 8390117441460238) (lf 62245541) (lf 62245541)) (lf 202021)))) (node (node (node (node (lf 83589) (lf 212283) (lf 83589) (lf 83589)) (node (lf 12667110115464) (lf 11564231970832) (lf 12667110115464) (lf 12667110115464)) (node (lf 5912387943877872648) (lf 27432884296) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15194165801) (lf 34402795556) (lf 15194165801) (lf 15194165801))) (node (node (lf 7048438653193348) (lf 211313) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 13080233331854) (lf 8948396622106654) (lf 13080233331854) (lf 13080233331854)) (node (lf 27836386959) (lf 8458293873776704) (lf 27836386959) (lf 27836386959)) (node (lf 32409245391) (lf 32798468156) (lf 32409245391) (lf 32409245391))) (node (node (lf 54600328) (lf 11980317154348) (lf 54600328) (lf 54600328)) (node (lf 33738290859) (lf 24471694376) (lf 33738290859) (lf 33738290859)) (node (lf 6128983214411523092) (lf 49331772) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33353319)) (node (node (lf 15281266961550) (lf 14594750326842) (lf 15281266961550) (lf 15281266961550)) (node (lf 8950050334530718) (lf 7895478670761004) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 115423) (lf 13491046991884) (lf 115423) (lf 115423)) (lf 17347443313))) (node (node (node (lf 5511685) (lf 211273) (lf 5511685) (lf 5511685)) (node (lf 6556273527833738) (lf 8456225847008272) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 104011) (lf 54065230) (lf 104011) (lf 104011)) (node (lf 63296169) (lf 31718955046) (lf 63296169) (lf 63296169))) (node (node (lf 9434640309819914) (lf 219517) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 7664854567) (lf 7048852832017438) (lf 7664854567) (lf 7664854567)) (node (lf 15192072783) (lf 14045649344584) (lf 15192072783) (lf 15192072783)) (node (lf 8460704723606702) (lf 32004693096) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 55913093) (lf 17477875334188) (lf 55913093) (lf 55913093)) (node (lf 50690747) (lf 7894516061208616) (lf 50690747) (lf 50690747)) (node (lf 126675) (lf 17622166470718) (lf 126675) (lf 126675)) (lf 64869049)) (node (node (lf 5263725831013024772) (lf 26222852160) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17618139969720) (lf 28499814446) (lf 17618139969720) (lf 17618139969720)) (node (lf 120549) (lf 14318905096204) (lf 120549) (lf 120549)) (lf 67494625))) (node (node (node (lf 10231303) (lf 217429) (lf 10231303) (lf 10231303)) (node (lf 25412589221) (lf 12526304652304) (lf 25412589221) (lf 25412589221)) (node (lf 5984586550283113540) (lf 7190830493237302) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 61707947) (lf 25545964586) (lf 61707947) (lf 61707947))) (node (node (lf 27824824975) (lf 13425300239376) (lf 27824824975) (lf 27824824975)) (node (lf 8668436978558102) (lf 34132786206) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 28105874065) (lf 14596210468942) (lf 28105874065) (lf 28105874065)) (node (lf 12956660217204816) (lf 8175856285416508) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 39397512) (lf 50366016) (lf 39397512) (lf 39397512)) (node (lf 8471211551) (lf 26888671276) (lf 8471211551) (lf 8471211551)) (node (lf 63003) (lf 24731742216) (lf 63003) (lf 63003)) (lf 66975467)) (node (node (lf 31050257063) (lf 27691645006) (lf 31050257063) (lf 31050257063)) (node (lf 27567426181) (lf 8459665847402542) (lf 27567426181) (lf 27567426181)) (node (lf 27576901) (lf 27954552846) (lf 27576901) (lf 27576901)) (lf 206095))) (node (node (node (lf 9293627406684676) (lf 218465) (lf 9293627406684676) (lf 9293627406684676)) (node (lf 8468057615) (lf 8458424870280208) (lf 8468057615) (lf 8468057615)) (node (lf 16247379040964) (lf 8950049647657018) (lf 16247379040964) (lf 16247379040964)) (node (lf 32408705709) (lf 25279625266) (lf 32408705709) (lf 32408705709))) (node (node (lf 2285640201) (lf 13426109218846) (lf 2285640201) (lf 2285640201)) (node (lf 50688681) (lf 7895339352758302) (lf 50688681) (lf 50688681)) (node (lf 32405562001) (lf 108044) (lf 32405562001) (lf 32405562001)) (node (lf 17624594501840) (lf 8389849006002238) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 49100427) (lf 99964) (lf 49100427) (lf 49100427)) (node (lf 25954180767) (lf 7190416834196524) (lf 25954180767) (lf 25954180767)) (node (lf 25475669) (lf 8386955540200456) (lf 25475669) (lf 25475669)) (lf 6886012574028577854)) (node (node (lf 14103629321) (lf 34142485628) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 26892341306) (lf 60658375) (lf 60658375)) (node (lf 8601235784829092) (lf 31714236436) (lf 8601235784829092) (lf 8601235784829092)) (lf 207143)))) (node (node (node (node (lf 83591) (lf 211265) (lf 83591) (lf 83591)) (node (lf 15967659051144) (lf 6415394811697168) (lf 15967659051144) (lf 15967659051144)) (node (lf 27030030985) (lf 32264740936) (lf 27030030985) (lf 27030030985)) (node (lf 12674084652486696) (lf 8175853064191012) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 11279883) (lf 218023) (lf 11279883) (lf 11279883)) (node (lf 16380782791822) (lf 6556134180149278) (lf 16380782791822) (lf 16380782791822)) (node (lf 7825252091006094) (lf 8458431312731200) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409243311) (lf 31725246526) (lf 32409243311) (lf 32409243311))) (node (node (lf 47000211) (lf 13424770706476) (lf 47000211) (lf 47000211)) (node (lf 6697975103968410) (lf 27424495656) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 16797136168132) (lf 58564688) (lf 16797136168132) (lf 16797136168132)) (lf 126695)) (node (node (lf 25461279) (lf 17480968371258) (lf 25461279) (lf 25461279)) (node (lf 17071677) (lf 8459665578967084) (lf 17071677) (lf 17071677)) (node (lf 115297) (lf 12942094390284) (lf 115297) (lf 115297)) (lf 17347437121))) (node (node (node (lf 18098693) (lf 211277) (lf 18098693) (lf 18098693)) (node (lf 8245948290253962) (lf 25002275856) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 54368971) (lf 55638100) (lf 54368971) (lf 54368971)) (node (lf 29153899) (lf 6909215927991334) (lf 29153899) (lf 29153899))) (node (node (lf 6316368399) (lf 213375) (lf 6316368399) (lf 6316368399)) (node (lf 5586648824694721558) (lf 11978427882526) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15187876425) (lf 16519550525512) (lf 15187876425) (lf 15187876425)) (node (lf 123505) (lf 34422194286) (lf 123505) (lf 123505))) (node (node (lf 81559) (lf 13217536180270) (lf 81559) (lf 81559)) (node (lf 97855) (lf 8459665042096168) (lf 97855) (lf 97855)) (node (lf 126663) (lf 12937530972168) (lf 126663) (lf 126663)) (lf 67490489)) (node (node (lf 11842341913732) (lf 14183106911304) (lf 11842341913732) (lf 11842341913732)) (node (lf 35395) (lf 34136980526) (lf 35395) (lf 35395)) (node (lf 120551) (lf 16380765699084) (lf 120551) (lf 120551)) (lf 17695059853504))) (node (node (node (lf 52236935) (lf 214359) (lf 52236935) (lf 52236935)) (node (lf 25278370980) (lf 7261194137665552) (lf 25278370980) (lf 25278370980)) (node (lf 28105348805) (lf 8950049110786102) (lf 28105348805) (lf 28105348805)) (node (lf 16806894157) (lf 9019454172193834) (lf 16806894157) (lf 16806894157))) (node (node (lf 27829018251) (lf 16518884679696) (lf 27829018251) (lf 27829018251)) (node (lf 94777) (lf 8949358694788126) (lf 94777) (lf 94777)) (node (lf 32405562063) (lf 17482429036622) (lf 32405562063) (lf 32405562063)) (node (lf 32409246417) (lf 8176268602279996) (lf 32409246417) (lf 32409246417))) (node (node (lf 48310408) (lf 53560908) (lf 48310408) (lf 48310408)) (node (lf 17062196767) (lf 30109909036) (lf 17062196767) (lf 17062196767)) (node (lf 113355) (lf 27952979976) (lf 113355) (lf 113355)) (lf 17488499299514)) (node (node (lf 31050256007) (lf 28505339988) (lf 31050256007) (lf 31050256007)) (node (lf 30791801541) (lf 17478134069294) (lf 30791801541) (lf 30791801541)) (node (lf 30722629) (lf 6697281838933006) (lf 30722629) (lf 30722629)) (lf 205077))) (node (node (node (lf 44372615) (lf 202083) (lf 44372615) (lf 44372615)) (node (lf 10629947297647630) (lf 15412522696720) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 14918915599) (lf 14181209250874) (lf 14918915599) (lf 14918915599)) (node (lf 8460567284127916) (lf 25549634616) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 10876100105) (lf 15419376713758) (lf 10876100105) (lf 10876100105)) (node (lf 8471737907) (lf 14589768017950) (lf 8471737907) (lf 8471737907)) (node (lf 8459670569719952) (lf 14525349788692) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 64349875) (lf 9023580025183294) (lf 64349875) (lf 64349875))) (node (node (lf 57750676) (lf 13426115510326) (lf 57750676) (lf 57750676)) (node (lf 25684700831) (lf 12804940657708) (lf 25684700831) (lf 25684700831)) (node (lf 32815701) (lf 8389841758244872) (lf 32815701) (lf 32815701)) (lf 34560931567)) (node (node (lf 14107824649) (lf 6766276462525456) (lf 14107824649) (lf 14107824649)) (node (lf 60657287) (lf 30113579066) (lf 60657287) (lf 60657287)) (node (lf 29150759) (lf 6696460157996068) (lf 29150759) (lf 29150759)) (lf 213295)))) (node (node (node (node (lf 99979) (lf 219457) (lf 99979) (lf 99979)) (node (lf 25144679083) (lf 7259819748120592) (lf 25144679083) (lf 25144679083)) (node (lf 28104297097) (lf 28507678796) (lf 28104297097) (lf 28104297097)) (node (lf 61197993) (lf 8389845516341284) (lf 61197993) (lf 61197993))) (node (node (lf 53288587) (lf 215971) (lf 53288587) (lf 53288587)) (node (lf 32664022707) (lf 7893140329486366) (lf 32664022707) (lf 32664022707)) (node (lf 107089) (lf 14594331420736) (lf 107089) (lf 107089)) (node (lf 34288293583) (lf 31189946436) (lf 34288293583) (lf 34288293583))) (node (node (lf 37049607172) (lf 14044990838828) (lf 37049607172) (lf 37049607172)) (node (lf 8809037429298330) (lf 32256352296) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 45639) (lf 67223168) (lf 45639) (lf 45639)) (lf 66973415)) (node (node (lf 22051) (lf 14044996081728) (lf 22051) (lf 22051)) (node (lf 33849917) (lf 8953346303516716) (lf 33849917) (lf 33849917)) (node (lf 17622443342032) (lf 48263180) (lf 17622443342032) (lf 17622443342032)) (lf 17346904641))) (node (node (node (lf 51712645) (lf 213327) (lf 51712645) (lf 51712645)) (node (lf 14641550885) (lf 27686640656) (lf 14641550885) (lf 14641550885)) (node (lf 54367883) (lf 34150087776) (lf 54367883) (lf 54367883)) (node (lf 62773995) (lf 7331840713066534) (lf 62773995) (lf 62773995))) (node (node (lf 4866635141830415366) (lf 221567) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 24878343847) (lf 25811255326) (lf 24878343847) (lf 24878343847)) (node (lf 15187876369) (lf 8458432923343948) (lf 15187876369) (lf 15187876369)) (node (lf 17343766121) (lf 9020279879662642) (lf 17343766121) (lf 17343766121))) (node (node (lf 48049811) (lf 16518892544046) (lf 48049811) (lf 48049811)) (node (lf 17062723131) (lf 8953345766645800) (lf 17062723131) (lf 17062723131)) (node (lf 25473621) (lf 6694807132445704) (lf 25473621) (lf 25473621)) (lf 34424344760)) (node (node (lf 15691169481860) (lf 26894727240) (lf 15691169481860) (lf 15691169481860)) (node (lf 104131) (lf 6768204634420270) (lf 104131) (lf 104131)) (node (lf 124651) (lf 17620136927244) (lf 124651) (lf 124651)) (lf 207763))) (node (node (node (lf 43855495) (lf 212315) (lf 43855495) (lf 43855495)) (node (lf 16243074880676) (lf 8950044010512400) (lf 16243074880676) (lf 16243074880676)) (node (lf 31864494789) (lf 14592989243446) (lf 31864494789) (lf 31864494789)) (node (lf 6561611630829422668) (lf 8386822664648746) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 27829026447) (lf 11841668929566) (lf 27829026447) (lf 27829026447)) (node (lf 41892737590) (lf 8949633572697118) (lf 41892737590) (lf 41892737590)) (node (lf 32401365705) (lf 8953351672225876) (lf 32401365705) (lf 32401365705)) (node (lf 32408720081) (lf 9021518172430396) (lf 32408720081) (lf 32408720081))) (node (node (lf 81563) (lf 55658068) (lf 81563) (lf 81563)) (node (lf 17062190623) (lf 6556823253969964) (lf 17062190623) (lf 17062190623)) (node (lf 114331) (lf 34395455496) (lf 114331) (lf 114331)) (lf 6849983639570143324)) (node (node (lf 8104935117636742) (lf 30107564128) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8036082504795268) (lf 27428165686) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 8175850111400974) (lf 61196997) (lf 61196997)) (lf 215327))) (node (node (node (lf 22720877189) (lf 202089) (lf 22720877189) (lf 22720877189)) (node (lf 32123999911) (lf 17474107537424) (lf 32123999911) (lf 32123999911)) (node (lf 6020685853485730830) (lf 8953348182564922) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122479) (lf 31723673656) (lf 122479) (lf 122479))) (node (node (lf 21242381) (lf 17480961031198) (lf 21242381) (lf 21242381)) (node (lf 5660817894048293914) (lf 16513913380894) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 109267) (lf 58543142) (lf 109267) (lf 109267)) (node (lf 125557) (lf 8390126299830352) (lf 125557) (lf 125557))) (node (node (lf 57768084) (lf 16517144830006) (lf 57768084) (lf 57768084)) (node (lf 34275686047) (lf 8458016311513132) (lf 34275686047) (lf 34275686047)) (node (lf 115421) (lf 13075775757324) (lf 115421) (lf 115421)) (lf 34291441343)) (node (node (lf 22726658697) (lf 22586347536) (lf 22726658697) (lf 22726658697)) (node (lf 10890808841) (lf 26893914176) (lf 10890808841) (lf 10890808841)) (node (lf 61197991) (lf 8315216164049956) (lf 61197991) (lf 61197991)) (lf 220463))))) (node (node (node (node (node (lf 69253) (lf 201017) (lf 69253) (lf 69253)) (node (lf 24874666633) (lf 7259544870211600) (lf 24874666633) (lf 24874666633)) (node (lf 5912387943877872708) (lf 32262643776) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 27960320036) (lf 60657319) (lf 60657319))) (node (node (lf 52765321) (lf 203117) (lf 52765321) (lf 52765321)) (node (lf 32128196263) (lf 6766965536346142) (lf 32128196263) (lf 32128196263)) (node (lf 32132931271) (lf 13769697693760) (lf 32132931271) (lf 32132931271)) (node (lf 17074789935) (lf 31187849276) (lf 17074789935) (lf 17074789935))) (node (node (lf 27955371144) (lf 15415754145832) (lf 27955371144) (lf 27955371144)) (node (lf 25416263339) (lf 6556272961281064) (lf 25416263339) (lf 25416263339)) (node (lf 15725791765) (lf 58552376) (lf 15725791765) (lf 15725791765)) (lf 64342741)) (node (node (lf 15277104901262) (lf 13426116558906) (lf 15277104901262) (lf 15277104901262)) (node (lf 6768549873409182) (lf 8458291189422124) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 48719) (lf 11704333781004) (lf 48719) (lf 48719)) (lf 9024755801373886))) (node (node (node (lf 5509637) (lf 204101) (lf 5509637) (lf 5509637)) (node (lf 25144678027) (lf 23391656976) (lf 25144678027) (lf 25144678027)) (node (lf 15969948371080) (lf 28508203086) (lf 15969948371080) (lf 15969948371080)) (node (lf 61196969) (lf 25544916006) (lf 61196969) (lf 61196969))) (node (node (lf 9432437527680004) (lf 213919) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 8527424342803602) (lf 6415534129699870) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 16518476783680) (lf 13040393801) (lf 13040393801)) (node (lf 34288279215) (lf 31998401616) (lf 34288279215) (lf 34288279215))) (node (node (lf 76421) (lf 16515802652716) (lf 76421) (lf 76421)) (node (lf 16793237037) (lf 6768203829113896) (lf 16793237037) (lf 16793237037)) (node (lf 60951) (lf 16385215880254) (lf 60951) (lf 60951)) (lf 64875193)) (node (node (lf 91811) (lf 16518487007296) (lf 91811) (lf 91811)) (node (lf 34544646841) (lf 26889195566) (lf 34544646841) (lf 34544646841)) (node (lf 52837) (lf 61921292) (lf 52837) (lf 52837)) (lf 34560926433))) (node (node (node (lf 69127) (lf 211285) (lf 69127) (lf 69127)) (node (lf 14645746213) (lf 34129116176) (lf 14645746213) (lf 14645746213)) (node (lf 10891856397) (lf 7894105623393334) (lf 10891856397) (lf 10891856397)) (node (lf 62772939) (lf 23935345706) (lf 62772939) (lf 62772939))) (node (node (lf 23526186631) (lf 42803216) (lf 23526186631) (lf 23526186631)) (node (lf 25683644055) (lf 30106239006) (lf 25683644055) (lf 25683644055)) (node (lf 28105874121) (lf 16520087396428) (lf 28105874121) (lf 28105874121)) (node (lf 17343763025) (lf 8177092699136056) (lf 17343763025) (lf 17343763025))) (node (node (lf 48574101) (lf 51213370) (lf 48574101) (lf 48574101)) (node (lf 17062723119) (lf 24472742956) (lf 17062723119) (lf 17062723119)) (node (lf 42571) (lf 6696456399899656) (lf 42571) (lf 42571)) (lf 32831035)) (node (node (lf 5299825134215644166) (lf 27431598156) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336935760900) (lf 13217525956654) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 100003) (lf 7330050785432590) (lf 100003) (lf 100003)) (lf 199949))) (node (node (node (lf 4758337232222555140) (lf 213345) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14910510631) (lf 8458287431325712) (lf 14910510631) (lf 14910510631)) (node (lf 16245767640260) (lf 7261199774810170) (lf 16245767640260) (lf 16245767640260)) (node (lf 31871310509) (lf 7331841249937450) (lf 31871310509) (lf 31871310509))) (node (node (lf 7259959083474566) (lf 12528863702046) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 48590505) (lf 13215378472990) (lf 48590505) (lf 48590505)) (node (lf 32405562057) (lf 17486992439408) (lf 32405562057) (lf 32405562057)) (node (lf 16593399697616) (lf 8387375104821310) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41760395) (lf 62998128) (lf 41760395) (lf 41760395)) (node (lf 25954184879) (lf 12530062748716) (lf 25954184879) (lf 25954184879)) (node (lf 104091) (lf 6909211901459464) (lf 104091) (lf 104091)) (lf 6849983638762731580)) (node (node (lf 14103629349) (lf 17487002139760) (lf 14103629349) (lf 14103629349)) (node (lf 27038279) (lf 47773750) (lf 27038279) (lf 27038279)) (node (lf 64342725) (lf 22050523156) (lf 64342725) (lf 64342725)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 219451) (lf 99973) (lf 99973)) (node (lf 15967659052196) (lf 8948394743058448) (lf 15967659052196) (lf 15967659052196)) (node (lf 5912387943877871624) (lf 27701320776) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12674084653025320) (lf 6909078220601380) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 71179) (lf 213361) (lf 71179) (lf 71179)) (node (lf 16380782793894) (lf 6133921711937566) (lf 16380782793894) (lf 16380782793894)) (node (lf 32132404879) (lf 14044575602752) (lf 32132404879) (lf 32132404879)) (node (lf 32409245359) (lf 34409087036) (lf 32409245359) (lf 32409245359))) (node (node (lf 13380115) (lf 13423696960556) (lf 13380115) (lf 13380115)) (node (lf 25684698795) (lf 25008567336) (lf 25684698795) (lf 25684698795)) (node (lf 32941386437) (lf 58554428) (lf 32941386437) (lf 32941386437)) (lf 33353271)) (node (node (lf 7824008685366414) (lf 15419384053818) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8950050333482142) (lf 8458428628376620) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 114383) (lf 16239836547084) (lf 114383) (lf 114383)) (lf 17347443297))) (node (node (node (lf 9705989) (lf 213321) (lf 9705989) (lf 9705989)) (node (lf 8245948290520738) (lf 11976548834320) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 20748875) (lf 34145369166) (lf 20748875) (lf 20748875)) (node (lf 32407655081) (lf 34403319846) (lf 32407655081) (lf 32407655081))) (node (node (lf 9434640309031940) (lf 221565) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8470687271) (lf 7189590321421342) (lf 8470687271) (lf 8470687271)) (node (lf 13040393745) (lf 14183088299080) (lf 13040393745) (lf 13040393745)) (node (lf 8953355324464302) (lf 34420621416) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 77335) (lf 17480964701228) (lf 77335) (lf 77335)) (node (lf 49641133) (lf 8457466018824232) (lf 49641133) (lf 49641133)) (node (lf 108183) (lf 16386966215788) (lf 108183) (lf 108183)) (lf 67496681)) (node (node (lf 10280714512909316) (lf 17480559688768) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34410429628) (lf 30110433326) (lf 34410429628) (lf 34410429628)) (node (lf 124645) (lf 16243057784844) (lf 124645) (lf 124645)) (lf 67494593))) (node (node (node (lf 37556871) (lf 218453) (lf 37556871) (lf 37556871)) (node (lf 31855040165) (lf 8949356815739920) (lf 31855040165) (lf 31855040165)) (node (lf 5984585725245949964) (lf 7261199237939254) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 8812479994762410) (lf 27961892906) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27829019279) (lf 13216054804496) (lf 27829019279) (lf 27829019279)) (node (lf 8668024526163094) (lf 6556821374921758) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 30253883081) (lf 8459670142369870) (lf 30253883081) (lf 30253883081)) (node (lf 12956660216680528) (lf 8386962519522364) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 48311444) (lf 51216448) (lf 48311444) (lf 48311444)) (node (lf 17062196791) (lf 27425544236) (lf 17062196791) (lf 17062196791)) (node (lf 6237280849675981850) (lf 25268615176) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 66975419)) (node (node (lf 24606232199) (lf 27700033614) (lf 24606232199) (lf 24606232199)) (node (lf 30791799493) (lf 15416549228590) (lf 30791799493) (lf 30791799493)) (node (lf 27576869) (lf 31712663566) (lf 27576869) (lf 27576869)) (lf 211217))) (node (node (node (lf 38081159) (lf 220075) (lf 38081159) (lf 38081159)) (node (lf 14914706983) (lf 14175572106256) (lf 14914706983) (lf 14914706983)) (node (lf 106063) (lf 13768892387386) (lf 106063) (lf 106063)) (node (lf 31869737645) (lf 27963990066) (lf 31869737645) (lf 31869737645))) (node (node (lf 4464141) (lf 13770109259806) (lf 4464141) (lf 4464141)) (node (lf 99001) (lf 8458289310373918) (lf 99001) (lf 99001)) (node (lf 8459670569720008) (lf 114188) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 124531) (lf 8600955240108094) (lf 124531) (lf 124531))) (node (node (lf 49624725) (lf 66668158) (lf 49624725) (lf 49624725)) (node (lf 34276212399) (lf 7260785578898476) (lf 34276212399) (lf 34276212399)) (node (lf 25475661) (lf 9020274242518024) (lf 25475661) (lf 25475661)) (lf 6886012574026480702)) (node (node (lf 7661177353) (lf 5921851526102032) (lf 7661177353) (lf 7661177353)) (node (lf 52792967) (lf 27429214266) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 34398601236) (lf 118375) (lf 118375)) (lf 214313)))) (node (node (node (node (lf 99975) (lf 213313) (lf 99975) (lf 99975)) (node (lf 87595) (lf 6556132301101072) (lf 87595) (lf 87595)) (node (lf 28104298121) (lf 52492360) (lf 28104298121) (lf 28104298121)) (node (lf 63296231) (lf 8386959298296868) (lf 63296231) (lf 63296231))) (node (node (lf 19668491) (lf 219505) (lf 19668491) (lf 19668491)) (node (lf 91699) (lf 7048715393062942) (lf 91699) (lf 91699)) (node (lf 8389164252632206) (lf 14182014557248) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288819919) (lf 31993683006) (lf 34288819919) (lf 34288819919))) (node (node (lf 47003283) (lf 13767023562796) (lf 47003283) (lf 47003283)) (node (lf 8809175004832938) (lf 27692932136) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 15146928408724) (lf 60931688) (lf 15146928408724) (lf 15146928408724)) (lf 126647)) (node (node (lf 25461265) (lf 13769707917376) (lf 25461265) (lf 25461265)) (node (lf 17071673) (lf 15416280793132) (lf 17071673) (lf 17071673)) (node (lf 33866321) (lf 14316489167884) (lf 33866321) (lf 33866321)) (lf 17347428929))) (node (node (node (lf 18106885) (lf 212301) (lf 18106885) (lf 18106885)) (node (lf 88621) (lf 25807585296) (lf 88621) (lf 88621)) (node (lf 61709003) (lf 34146942036) (lf 61709003) (lf 61709003)) (node (lf 28628555) (lf 8175853332626470) (lf 28628555) (lf 28628555))) (node (node (lf 10611335695) (lf 215423) (lf 10611335695) (lf 10611335695)) (node (lf 5588619561984091174) (lf 8948808938970142) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 10891858449) (lf 8953350061613128) (lf 10891858449) (lf 10891858449)) (node (lf 15195757161) (lf 34423767156) (lf 15195757161) (lf 15195757161))) (node (node (lf 77447) (lf 13426113413166) (lf 77447) (lf 77447)) (node (lf 8740697655) (lf 15415743922216) (lf 8740697655) (lf 8740697655)) (node (lf 102039) (lf 13074970449928) (lf 102039) (lf 102039)) (lf 34424350952)) (node (node (lf 15691170269858) (lf 14595423774792) (lf 15691170269858) (lf 15691170269858)) (node (lf 38467) (lf 6556823522405422) (lf 38467) (lf 38467)) (node (lf 124647) (lf 17617720998924) (lf 124647) (lf 124647)) (lf 199555))) (node (node (node (lf 39657095) (lf 217431) (lf 39657095) (lf 39657095)) (node (lf 16243074880676) (lf 7894512839983120) (lf 16243074880676) (lf 16243074880676)) (node (lf 31864494795) (lf 13768355516470) (lf 31864494795) (lf 31864494795)) (node (lf 16806894125) (lf 6697697913892906) (lf 16806894125) (lf 16806894125))) (node (node (lf 23529856647) (lf 26210269200) (lf 23529856647) (lf 23529856647)) (node (lf 8739122729) (lf 6768202486936606) (lf 8739122729) (lf 8739122729)) (node (lf 30253883025) (lf 15421649502292) (lf 30253883025) (lf 30253883025)) (node (lf 32409244369) (lf 8387374836385852) (lf 32409244369) (lf 32409244369))) (node (node (lf 79387) (lf 53577292) (lf 79387) (lf 79387)) (node (lf 8470158879) (lf 32257400876) (lf 8470158879) (lf 8470158879)) (node (lf 128733) (lf 31174217736) (lf 128733) (lf 128733)) (lf 17346917949)) (node (node (lf 6415535501558918) (lf 17483252431956) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 28642216581) (lf 25012237366) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 6697694155796494) (lf 26511909) (lf 26511909)) (lf 206101))) (node (node (node (lf 52761223) (lf 207203) (lf 52761223) (lf 52761223)) (node (lf 10633247847107598) (lf 8952243033784336) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 6020685853485732934) (lf 8459667458015290) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524545464492) (lf 26354944056) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 21242383) (lf 16518888349726) (lf 21242383) (lf 21242383)) (node (lf 8471737899) (lf 8459663699918878) (lf 8471737899) (lf 8471737899)) (node (lf 8459670569717904) (lf 55396388) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 64874163) (lf 9021519246172228) (lf 64874163) (lf 64874163))) (node (node (lf 29577262228) (lf 14044993460278) (lf 29577262228) (lf 29577262228)) (node (lf 34275686071) (lf 7191378906877996) (lf 34275686071) (lf 34275686071)) (node (lf 32815693) (lf 11701380979724) (lf 32815693) (lf 32815693)) (lf 34560931519)) (node (node (lf 10418427941898248) (lf 7892176377756688) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 8106588688450694) (lf 32261070906) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771943) (lf 8385310030842916) (lf 62771943) (lf 62771943)) (lf 215343)))) (node (node (node (node (lf 99987) (lf 220481) (lf 99987) (lf 99987)) (node (lf 23533541003) (lf 7893138450438160) (lf 23533541003) (lf 23533541003)) (node (lf 31325522569) (lf 30118297676) (lf 31325522569) (lf 31325522569)) (node (lf 31333388969) (lf 22860551206) (lf 31333388969) (lf 31333388969))) (node (node (lf 44906123) (lf 199555) (lf 44906123) (lf 44906123)) (node (lf 12806297306258) (lf 8456090287101982) (lf 12806297306258) (lf 12806297306258)) (node (lf 10892384841) (lf 8951424842508352) (lf 10892384841) (lf 10892384841)) (node (lf 34288293551) (lf 31726819396) (lf 34288293551) (lf 34288293551))) (node (node (lf 37066123780) (lf 14179340426284) (lf 37066123780) (lf 37066123780)) (node (lf 8809174868251802) (lf 44103720) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 61017) (lf 14525357653042) (lf 61017) (lf 61017)) (lf 66973367)) (node (node (lf 26147) (lf 14182024780864) (lf 26147) (lf 26147)) (node (lf 33849913) (lf 17477865633836) (lf 33849913) (lf 33849913)) (node (lf 30257297616) (lf 49313804) (lf 30257297616) (lf 30257297616)) (lf 17343758913))) (node (node (node (lf 43330181) (lf 215375) (lf 43330181) (lf 43330181)) (node (lf 8199099917) (lf 28491950096) (lf 8199099917) (lf 8199099917)) (node (lf 8247326714725514) (lf 62978160) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65919723) (lf 8177090283216934) (lf 65919723) (lf 65919723))) (node (node (lf 21378702987) (lf 13421542128656) (lf 21378702987) (lf 21378702987)) (node (lf 33200369331) (lf 26885001246) (lf 33200369331) (lf 33200369331)) (node (lf 15192072777) (lf 14183625169996) (lf 15192072777) (lf 15192072777)) (node (lf 15195755089) (lf 8175855748545592) (lf 15195755089) (lf 15195755089))) (node (node (lf 41758343) (lf 17480965225518) (lf 41758343) (lf 41758343)) (node (lf 8740695599) (lf 17477328762920) (lf 8740695599) (lf 8740695599)) (node (lf 23374409) (lf 22047377416) (lf 23374409) (lf 23374409)) (lf 34423820472)) (node (node (lf 85543) (lf 17481641819208) (lf 85543) (lf 85543)) (node (lf 100933) (lf 8949635720180782) (lf 100933) (lf 100933)) (node (lf 120515) (lf 17623895037964) (lf 120515) (lf 120515)) (lf 220075))) (node (node (node (lf 52252295) (lf 215387) (lf 52252295) (lf 52252295)) (node (lf 31724755620) (lf 7895062595801104) (lf 31724755620) (lf 31724755620)) (node (lf 31867642573) (lf 15417622970422) (lf 31867642573) (lf 31867642573)) (node (lf 6561611630829422636) (lf 9020141366966314) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 6132957785691270) (lf 13423424854046) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 41892737576) (lf 7050089782607902) (lf 41892737576) (lf 41892737576)) (node (lf 28105347729) (lf 17483234342996) (lf 28105347729) (lf 28105347729)) (node (lf 34557254353) (lf 9023167439884348) (lf 34557254353) (lf 34557254353))) (node (node (lf 79507) (lf 55674452) (lf 79507) (lf 79507)) (node (lf 25954186935) (lf 7190141956287532) (lf 25954186935) (lf 25954186935)) (node (lf 108235) (lf 6909074462504968) (lf 108235) (lf 108235)) (lf 6849983639570143292)) (node (node (lf 8104935922943110) (lf 30115952736) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8036632260609156) (lf 27696602166) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 8386956345506830) (lf 61196965) (lf 61196965)) (lf 217375))) (node (node (node (lf 27015844485) (lf 207209) (lf 27015844485) (lf 27015844485)) (node (lf 25681548943) (lf 6133646834028574) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853350202382) (lf 7261750335934528) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17075330639) (lf 34408038456) (lf 17075330639) (lf 17075330639))) (node (node (lf 21242377) (lf 44123688) (lf 21242377) (lf 21242377)) (node (lf 5660817894048289818) (lf 8953344424468510) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108227) (lf 55399466) (lf 108227) (lf 108227)) (node (lf 16807945813) (lf 9023445002147920) (lf 16807945813) (lf 16807945813))) (node (node (lf 81439) (lf 16518894641206) (lf 81439) (lf 81439)) (node (lf 25683648159) (lf 13767013339180) (lf 25683648159) (lf 25683648159)) (node (lf 58043085) (lf 16236883745804) (lf 58043085) (lf 58043085)) (lf 34290392767)) (node (node (lf 31317118629) (lf 6415119933788176) (lf 31317118629) (lf 31317118629)) (node (lf 14114132549) (lf 27430787136) (lf 14114132549) (lf 14114132549)) (node (lf 64872167) (lf 23933772836) (lf 64872167) (lf 64872167)) (lf 197939))))) (node (node (node (node (node (lf 71301) (lf 205113) (lf 71301) (lf 71301)) (node (lf 31321313957) (lf 7892863572529168) (lf 31321313957) (lf 31321313957)) (node (lf 5911824443228325896) (lf 50395200) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 31181557796) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022140041) (lf 197999) (lf 27022140041) (lf 27022140041)) (node (lf 32123997839) (lf 7892865451577374) (lf 32123997839) (lf 32123997839)) (node (lf 28105870991) (lf 8950600208781376) (lf 28105870991) (lf 28105870991)) (node (lf 6597710796861000750) (lf 31724722236) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 54600334) (lf 15419379335208) (lf 54600334) (lf 54600334)) (node (lf 33738290867) (lf 11979770059816) (lf 33738290867) (lf 33738290867)) (node (lf 6128983214411523140) (lf 49325628) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32946899156)) (node (node (lf 15281266963606) (lf 13770116599866) (lf 15281266963606) (lf 15281266963606)) (node (lf 8950050334534830) (lf 14041891248172) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 65119) (lf 43010060) (lf 65119) (lf 65119)) (lf 8989227831901374))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 31590276779) (lf 6767375974161424) (lf 31590276779) (lf 31590276779)) (node (lf 15970888682632) (lf 30118821966) (lf 15970888682632) (lf 15970888682632)) (node (lf 31332864681) (lf 27960844326) (lf 31332864681) (lf 31332864681))) (node (node (lf 9434636550935556) (lf 215421) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 93751) (lf 6556271619103774) (lf 93751) (lf 93751)) (node (lf 15187877449) (lf 8953348987871296) (lf 15187877449) (lf 15187877449)) (node (lf 8953355324476622) (lf 34414329936) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 109205) (lf 16518892019756) (lf 109205) (lf 109205)) (node (lf 16794286637) (lf 8949634914874408) (lf 16794286637) (lf 16794286637)) (node (lf 6165082517612825622) (lf 16795922131006) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 67497705)) (node (node (lf 84517) (lf 16518897262656) (lf 84517) (lf 84517)) (node (lf 25953925304) (lf 27426068526) (lf 25953925304) (lf 25953925304)) (node (lf 6381115388755739682) (lf 62446604) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560926401))) (node (node (node (lf 3936775) (lf 212309) (lf 3936775) (lf 3936775)) (node (lf 14641547789) (lf 6556819495873552) (lf 14641547789) (lf 14641547789)) (node (lf 14651005453) (lf 12806282834998) (lf 14651005453) (lf 14651005453)) (node (lf 62772907) (lf 24740655146) (lf 62772907) (lf 62772907))) (node (node (lf 27821153927) (lf 51191824) (lf 27821153927) (lf 27821153927)) (node (lf 6697699689188502) (lf 32253730846) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 30253883085) (lf 8953350598484044) (lf 30253883085) (lf 30253883085)) (node (lf 12956660217206888) (lf 6909218880781372) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 48574089) (lf 50364451) (lf 48574089) (lf 48574089)) (node (lf 17062723103) (lf 25009615916) (lf 17062723103) (lf 17062723103)) (node (lf 63051) (lf 8385306272746504) (lf 63051) (lf 63051)) (lf 33355323)) (node (node (lf 24607806119) (lf 17482178690124) (lf 24607806119) (lf 24607806119)) (node (lf 28642218693) (lf 8950048037044270) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 25270188046) (lf 8530729332999330) (lf 8530729332999330)) (lf 203021))) (node (node (node (lf 9293627404848132) (lf 215393) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14914706987) (lf 14038133151760) (lf 14914706987) (lf 14914706987)) (node (lf 16247379040970) (lf 8457468434743354) (lf 16247379040970) (lf 16247379040970)) (node (lf 32408718029) (lf 8177090820087850) (lf 32408718029) (lf 32408718029))) (node (node (lf 7259959083209862) (lf 13424767036446) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 94903) (lf 8950045889560606) (lf 94903) (lf 94903)) (node (lf 30253879953) (lf 55382024) (lf 30253879953) (lf 30253879953)) (node (lf 17624595028176) (lf 8177093504442430) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 49102491) (lf 63014512) (lf 49102491) (lf 49102491)) (node (lf 25954184863) (lf 8949360573836332) (lf 25954184863) (lf 25954184863)) (node (lf 128667) (lf 7331424369671176) (lf 128667) (lf 128667)) (lf 130687)) (node (node (lf 7661178377) (lf 17487010528368) (lf 7661178377) (lf 7661178377)) (node (lf 27041351) (lf 34139077686) (lf 27041351) (lf 27041351)) (node (lf 64342693) (lf 6907426805663764) (lf 64342693) (lf 64342693)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 220475) (lf 71303) (lf 71303)) (node (lf 15965644998792) (lf 6133919832889360) (lf 15965644998792) (lf 15965644998792)) (node (lf 28104298181) (lf 28506630216) (lf 28104298181) (lf 28104298181)) (node (lf 6489131342348980264) (lf 8316453114640420) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 3938827) (lf 215409) (lf 3938827) (lf 3938827)) (node (lf 16378768215182) (lf 23126890526) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132402831) (lf 8950875086690368) (lf 32132402831) (lf 32132402831)) (node (lf 34288819943) (lf 27967135806) (lf 34288819943) (lf 34288819943))) (node (node (lf 39660179) (lf 45172268) (lf 39660179) (lf 39660179)) (node (lf 25684694683) (lf 25813876776) (lf 25684694683) (lf 25684694683)) (node (lf 29718055573) (lf 55409726) (lf 29718055573) (lf 29718055573)) (lf 126707)) (node (node (lf 17055249) (lf 16518895689786) (lf 17055249) (lf 17055249)) (node (lf 8949980942916766) (lf 8951009841290284) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 130783) (lf 43535372) (lf 130783) (lf 130783)) (lf 17347443265))) (node (node (node (lf 18094597) (lf 214345) (lf 18094597) (lf 18094597)) (node (lf 8245123388097674) (lf 8948807059921936) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28089931) (lf 30120394836) (lf 28089931) (lf 28089931)) (node (lf 61182633) (lf 6697972254930982) (lf 61182633) (lf 61182633))) (node (node (lf 9434640309819908) (lf 210303) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 7664848407) (lf 7471065300229150) (lf 7664848407) (lf 7664848407)) (node (lf 15187877393) (lf 15420038889544) (lf 15187877393) (lf 15187877393)) (node (lf 8953355323415726) (lf 32005741676) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 14433815) (lf 45696558) (lf 14433815) (lf 14433815)) (node (lf 50690733) (lf 13216720650280) (lf 50690733) (lf 50690733)) (node (lf 126687) (lf 17623916806252) (lf 126687) (lf 126687)) (lf 67496633)) (node (node (lf 23264053893) (lf 17480969944128) (lf 23264053893) (lf 23264053893)) (node (lf 34410429624) (lf 32257925166) (lf 34410429624) (lf 34410429624)) (node (lf 117443) (lf 14319173532684) (lf 117443) (lf 117443)) (lf 67486401))) (node (node (node (lf 39654023) (lf 221525) (lf 39654023) (lf 39654023)) (node (lf 31859235499) (lf 8949631693648912) (lf 31859235499) (lf 31859235499)) (node (lf 5984586550283113484) (lf 7472305472045110) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 121453) (lf 31720003626) (lf 121453) (lf 121453))) (node (node (lf 23529856651) (lf 13426105548816) (lf 23529856651) (lf 23529856651)) (node (lf 8668436978551958) (lf 6767927609027614) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32401366729) (lf 16520355831886) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 9020281221839932) (lf 32409246441) (lf 32409246441))) (node (node (lf 24735459464) (lf 52512328) (lf 24735459464) (lf 24735459464)) (node (lf 8471207455) (lf 27693980716) (lf 8471207455) (lf 8471207455)) (node (lf 114397) (lf 25537051656) (lf 114397) (lf 114397)) (lf 65922747)) (node (node (lf 24607805063) (lf 15421668114516) (lf 24607805063) (lf 24607805063)) (node (lf 28641168005) (lf 8952247060316206) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 31981100046) (lf 28625477) (lf 28625477)) (lf 198933))) (node (node (node (lf 22720877191) (lf 221537) (lf 22720877191) (lf 22720877191)) (node (lf 14910508559) (lf 14587888969744) (lf 14910508559) (lf 14910508559)) (node (lf 10892381711) (lf 14043770296378) (lf 10892381711) (lf 10892381711)) (node (lf 16524545476812) (lf 31722100786) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10876100109) (lf 14044987168798) (lf 10876100109) (lf 10876100109)) (node (lf 94889) (lf 14040012199966) (lf 94889) (lf 94889)) (node (lf 7895689420968080) (lf 55385102) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 30729779) (lf 9023167708319806) (lf 30729779) (lf 30729779))) (node (node (lf 58030741) (lf 66684542) (lf 58030741) (lf 58030741)) (node (lf 34276212383) (lf 7894104281216044) (lf 34276212383) (lf 34276212383)) (node (lf 32817757) (lf 8317823746088968) (lf 32817757) (lf 32817757)) (lf 6886012573489609790)) (node (node (lf 14107824677) (lf 6062589015505936) (lf 14107824677) (lf 14107824677)) (node (lf 60661447) (lf 27697650746) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 8386957150813204) (lf 29151847) (lf 29151847)) (lf 199979)))) (node (node (node (node (lf 75403) (lf 215361) (lf 75403) (lf 75403)) (node (lf 7931189803) (lf 7048713514014736) (lf 7931189803) (lf 7931189803)) (node (lf 31325523593) (lf 34143796296) (lf 31325523593) (lf 31325523593)) (node (lf 32407670473) (lf 9020278000614436) (lf 32407670473) (lf 32407670473))) (node (node (lf 40705675) (lf 205173) (lf 40705675) (lf 40705675)) (node (lf 15450533427) (lf 7189452882466846) (lf 15450533427) (lf 15450533427)) (node (lf 8389164252630158) (lf 8951012525644864) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288819887) (lf 34409611326) (lf 34288819887) (lf 34288819887))) (node (node (lf 7400970914441363) (lf 13770112929836) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8809175004832922) (lf 28498241576) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 16797136168084) (lf 61974124) (lf 16797136168084) (lf 16797136168084)) (lf 66973427)) (node (node (lf 18979) (lf 13770118172736) (lf 18979) (lf 18979)) (node (lf 17070649) (lf 8952246791880748) (lf 17070649) (lf 17070649)) (node (lf 6345578553394901072) (lf 16240641856524) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 17346912865))) (node (node (node (lf 39129733) (lf 216397) (lf 39129733) (lf 39129733)) (node (lf 8199099941) (lf 26881331216) (lf 8199099941) (lf 8199099941)) (node (lf 53843595) (lf 32271032416) (lf 53843595) (lf 53843595)) (node (lf 29152811) (lf 8386959566732326) (lf 29152811) (lf 29152811))) (node (node (lf 10615529999) (lf 217471) (lf 10615529999) (lf 10615529999)) (node (lf 5588619561984085014) (lf 24469072926) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15192072781) (lf 17481623730248) (lf 15192072781) (lf 15192072781)) (node (lf 17343766125) (lf 9020142440708146) (lf 17343766125) (lf 17343766125))) (node (node (lf 93847) (lf 14044991363118) (lf 93847) (lf 93847)) (node (lf 8740697647) (lf 8952246255009832) (lf 8740697647) (lf 8740697647)) (node (lf 126615) (lf 19094576136) (lf 126615) (lf 126615)) (lf 34424350904)) (node (node (lf 8033879178167428) (lf 15420057501768) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 101059) (lf 6767929756511278) (lf 101059) (lf 101059)) (node (lf 118467) (lf 16244131530764) (lf 118467) (lf 118467)) (lf 203659))) (node (node (node (lf 43851399) (lf 218455) (lf 43851399) (lf 43851399)) (node (lf 31720821924) (lf 8457462797598736) (lf 31720821924) (lf 31720821924)) (node (lf 31863445189) (lf 14043233425462) (lf 31863445189) (lf 31863445189)) (node (lf 15195216429) (lf 6697972791801898) (lf 15195216429) (lf 15195216429))) (node (node (lf 27824823943) (lf 17480957361168) (lf 27824823943) (lf 27824823943)) (node (lf 21449081646120) (lf 7894102402167838) (lf 21449081646120) (lf 21449081646120)) (node (lf 32401366673) (lf 8952252160589908) (lf 32401366673) (lf 32401366673)) (node (lf 34557255377) (lf 9020693538703420) (lf 34557255377) (lf 34557255377))) (node (node (lf 8140307) (lf 54085198) (lf 8140307) (lf 8140307)) (node (lf 17062194735) (lf 45152300) (lf 17062194735) (lf 17062194735)) (node (lf 113307) (lf 31711090696) (lf 113307) (lf 113307)) (lf 17346914925)) (node (node (lf 8104935923207842) (lf 16522781974624) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8036632798268098) (lf 25817546806) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 7331287736023054) (lf 62247653) (lf 62247653)) (lf 210207))) (node (node (node (lf 27022135943) (lf 199017) (lf 27022135943) (lf 27022135943)) (node (lf 25681548967) (lf 16512034332688) (lf 25681548967) (lf 25681548967)) (node (lf 6020121941324106766) (lf 8952248670928954) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16317982808236) (lf 27965562936) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 4463113) (lf 21918971934) (lf 4463113) (lf 4463113)) (node (lf 8202774059) (lf 15414401744926) (lf 8202774059) (lf 8202774059)) (node (lf 8459670569193616) (lf 58542116) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 65922739) (lf 8390124689217604) (lf 65922739) (lf 65922739))) (node (node (lf 57768090) (lf 14594749278262) (lf 57768090) (lf 57768090)) (node (lf 25684696735) (lf 7261747651579948) (lf 25684696735) (lf 25684696735)) (node (lf 59095765) (lf 37231628) (lf 59095765) (lf 59095765)) (lf 34560925375)) (node (node (lf 10421728490834952) (lf 10877037198352) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 102985) (lf 48822330) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 22860026916) (lf 64869095) (lf 64869095)) (lf 216367)))) (node (node (node (node (lf 6836920372497540) (lf 222127) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31587130027) (lf 8456088408053776) (lf 31587130027) (lf 31587130027)) (node (lf 31327621769) (lf 32265789516) (lf 31327621769) (lf 31327621769)) (node (lf 63296229) (lf 6626366559638566) (lf 63296229) (lf 63296229))) (node (node (lf 53302923) (lf 201607) (lf 53302923) (lf 53302923)) (node (lf 16655125669538) (lf 11840988928030) (lf 16655125669538) (lf 16655125669538)) (node (lf 13040393805) (lf 8459668263321664) (lf 13040393805) (lf 13040393805)) (node (lf 34288291535) (lf 34411184196) (lf 34288291535) (lf 34288291535))) (node (node (lf 76435) (lf 14182429793324) (lf 76435) (lf 76435)) (node (lf 96829) (lf 34135407656) (lf 96829) (lf 96829)) (node (lf 45591) (lf 16246164740152) (lf 45591) (lf 45591)) (lf 64868023)) (node (node (lf 84643) (lf 14594751899712) (lf 84643) (lf 84643)) (node (lf 11267803901884472) (lf 24473267246) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 34418834652) (lf 49839116) (lf 34418834652) (lf 34418834652)) (lf 67501809))) (node (node (node (lf 51718789) (lf 216399) (lf 51718789) (lf 51718789)) (node (lf 14645746219) (lf 30102568976) (lf 14645746219) (lf 14645746219)) (node (lf 105037) (lf 34154282096) (lf 105037) (lf 105037)) (node (lf 62248651) (lf 9021515219640358) (lf 62248651) (lf 62248651))) (node (node (lf 23526186635) (lf 11841665259536) (lf 23526186635) (lf 23526186635)) (node (lf 25684176551) (lf 27421874206) (lf 25684176551) (lf 25684176551)) (node (lf 13040390673) (lf 8459669873934412) (lf 13040390673) (lf 13040390673)) (node (lf 17343765097) (lf 8316593237949496) (lf 17343765097) (lf 17343765097))) (node (node (lf 48053911) (lf 47793718) (lf 48053911) (lf 48053911)) (node (lf 8740695583) (lf 23398997036) (lf 8740695583) (lf 8740695583)) (node (lf 25473609) (lf 6696318960945160) (lf 25473609) (lf 25473609)) (lf 128635)) (node (node (lf 7394316839) (lf 14183643782220) (lf 7394316839) (lf 7394316839)) (node (lf 11428729413) (lf 7261198164197422) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 22048950286) (lf 120483) (lf 120483)) (lf 200969))) (node (node (node (lf 70153) (lf 218459) (lf 70153) (lf 70153)) (node (lf 89647) (lf 13763255242768) (lf 89647) (lf 89647)) (node (lf 31867640517) (lf 8952248134058038) (lf 31867640517) (lf 31867640517)) (node (lf 6561189211801688108) (lf 7331428933073962) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 7258857692533894) (lf 13423693290526) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50688695) (lf 7190827272011806) (lf 50688695) (lf 50688695)) (node (lf 32405562061) (lf 16522771751008) (lf 32405562061) (lf 32405562061)) (node (lf 34557252305) (lf 8390123615475772) (lf 34557252305) (lf 34557252305))) (node (node (lf 79499) (lf 58769443) (lf 79499) (lf 79499)) (node (lf 25954186927) (lf 7260510700989484) (lf 25954186927) (lf 25954186927)) (node (lf 128723) (lf 7331286930716680) (lf 128723) (lf 128723)) (lf 6849983639570135100)) (node (node (lf 86569) (lf 17484863044704) (lf 86569) (lf 86569)) (node (lf 8036632797480068) (lf 28501911606) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 8317824551395342) (lf 64346853) (lf 64346853)) (lf 218399))) (node (node (node (lf 44372613) (lf 209257) (lf 44372613) (lf 44372613)) (node (lf 32128196267) (lf 22590017566) (lf 32128196267) (lf 32128196267)) (node (lf 28105873095) (lf 7472856570040384) (lf 28105873095) (lf 28105873095)) (node (lf 17075330607) (lf 25550683196) (lf 17075330607) (lf 17075330607))) (node (node (lf 9575649051678728) (lf 12529536101416) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25685227187) (lf 17475986585630) (lf 25685227187) (lf 25685227187)) (node (lf 124627) (lf 58545194) (lf 124627) (lf 124627)) (node (lf 16807938645) (lf 9023586199198828) (lf 16807938645) (lf 16807938645))) (node (node (lf 16530959) (lf 26220230710) (lf 16530959) (lf 16530959)) (node (lf 34275684015) (lf 8950597524426796) (lf 34275684015) (lf 34275684015)) (node (lf 113365) (lf 11289867855884) (lf 113365) (lf 113365)) (lf 9024756340350174)) (node (node (lf 24874667657) (lf 6555857423192080) (lf 24874667657) (lf 24874667657)) (node (lf 10890807817) (lf 27699223616) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 24739082276) (lf 62770887) (lf 62770887)) (lf 210231))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x824ce2a1738e75823ca0229c4b432c58b41822d0724154a1327c8a11821d11636560831f188153fbd1263fb84e981fce2239b607b2eb8b8d7c0cb1e7c05a8f29a8295426d0da4264b3f2c58b3d6a0dae66a083ca6a35073458907181dcbea3535f930d19f9181cdf8a4455fe339a9fe27d54a3f28f8a3a15b4a2727d8a25448d126448606f29b8e6d81ace2630a8e69819c6f62c79f41818da9e71283c67015e1b2c89e1978adc520f99e293fdd03e3fd605f0df856d816c4ea45ba0574498fed814d14640a45932198ad1163c58e29b8591813c24e7d4604b2aa8aae18b46e72c886e57c0c6ea7c0604724481c5810c10a0a8603f78d82e580ec0f2036803d05ecb220ad830a797817a0809f7e0a55017452901580dc9f21df8a0d80cce827e04fff4588ffd80bcd3a80a5fab7ea82a5428d1624288a4d80ace2e38d8b8d7a1c9f67a1503b40f9039809d16e41fd12641f4b432758b41808cb221bd9e19789ce2a09b9e267d48a7220f824a02981157eccb0e1ad9fb1807c6ba806c6561d35faf0ad9fad805ca7e25e8b2d804c9fe2b4600f01b80da78d82ed802c19e00f5f7b2c59f7924bc9ae24b600738a8e6d800cb221b09e197ffc19a78c5f0b27d9f093f0d03e3f05ffb2bc89c22ce5ff708082a1400d1364005ff33898e1e2e35fef45791627fb5f4f7d3915d7fbd0261cf5feb2c786de7845fe73a58e922e35fe327f8e9237c5fdf1349d117f6cb1e3a686f63c34a2f27d8afa28b5fd727d8a2d289c78e2895fd32c0899621988c57f3cbae3385fcb27d8a25435d0da4355fc72c7870634b8f097d5cc3e7d55ee72fa8bae7b95fc334e8d422e35fbf3a286463af5fbb17687617edcd123478b8d7ecccfe3b65faf2c886ce09f830d7eac0da7e9c0f278d5fa30ad82ed797c27a7975f9f0b2817a0c25f9b2bd82e97e5cc5239d5f732c59f717e4cc821175f8f4319f8b458915d7e1cb0e38686823b55f832c38e1a1ac8ed57d2ce1a1a09f497dfc24a08f803d7decaf62cf5f771f4884d451d14a4515f732bd8f5e2cf5f6f206908f4239f6b45290597d9c5da7d6509344d90911b9c6e609f9e197d2cb0e3a08f1e7d28ed67d8d14645291657d7ce9a3888b1e3d186c63c05f5b0998299420d0824515f573888b1e30a8b8e3a58d123bf5f5309b82993efd0da3ef5f4f45890257d2cf1e7d1ce823af5f430999e1933ccb1633c435701a83557cfcafe28a5f3b3238d517c0ce9a38e8f017b8c3423029ee1161c3427ce858629c8c0a7c05f3b0d083ae78fce2678f422b2dd8b7e08a85457cdc46a3385f272fd9f257cccbbe33b5f2f04e8ad1235cc0232388d60ee5f2b2dd8ce17c9c0ae0ee5f2309b9e257c7ce2239c5eb70d29eb57c6c1ba7c5c0aa29c5f13089853b0d285397c3cbea3545f0b2bb8a2d7c1cc5e39c5f0302e83b17bfcafe0bb504f430904d7becbae3375ef72fb8b8d32ecd6a32e5ef31f6803d1e1c76628287857bbc67219a956d7bacbb23185e4f7938c617b9cd9e3185ee302e83b578fcc0a29c513301f9e3d43dd13243d5edf31d8ce10b4c2d60b4803d3e2d13e3e25edb1b48d517b5c4f202b845e2d983b97b4cbc633843070c181b9442d1324425e0b1d98ba62828789440c33e78248af22f88ae2b44ffb44e8ff9438cac62334cbb3198bde32e43730cf837132eccba2d3910244e90e10dccbba0dc5ecf2f19ecb0cf83717b1c0b229c47bf1db87bd44bc0ba29c4f732fa8c61380d04a3dc912e3805ec302b83b17afc3aa0eb801e2d984657aecbce0dac33e0da4faf0cf8fad7adc22679f4fcf44e8fcd7acc33e0208bd20dc4f6b3da8fcd7abc77202c891e2ff87e97aaccde7a9cc7a31f8ad17a8c2de2b44fdf0a0859d3dacf6a43b8c193f4cfd244f8fdd0ddc33e00383757a7c33e0dd5e9b1db80822f487b53eac76e0208bd21ee4f773dd8fa97a5c33e2ee8369235c01e11748cb2358aa62325e931db87be00f8b027a3c86e2335e8b78d82f17a1cafe28b5e833e391324115e7f37985450d9c33e0d95e7b0cf80822f4836d3f1d1323f150e7325813e1184faf2f38de615180120dd4f6f3db90e62d34cf32bb8b3933accea2d58cf1072d1623eb41c7071801e0725e770d282ba0b0854579cc0922f8838979bc2be79ac13e2b45e6704c8c821195e632c589ce2ce5e5f0619e55796cb163d58b3d795c2b60c25e5313d9e49793c82229c5e4b3238d55791cc863535e4318d8e9f3a88e9e2e35e3f1db8a222f287bd322c33e2f48375321cc8a3218ad178ec8722b48c8624c5e370ae82be00f4c274328c23452908d2d2cc262d28c21420d14a4324ef32c78a723bc8ad13decf7a4205e332c687d2219898a2495e2f3a68f05230c8662305e2b6a19a960f49aa9357cc8e1194d5b3578b663565e2717382a1788cfbe436917118ac45611782c23248c962b44613184813a118462718a8ace1895e1f14383b9786c2ce0c35e1729981122125e130ad830d783cb7e2d59e0b01e8375781c2261505e030cb8355) (ReplayFast.packedGroup 6 0x2d3904e1e0629738e8d3e8a55e8b0039e898a8ce9a18b5e8b2c09e898a7c50e355629b3178e75113c44e18c62971b49fe63c050534148fc98a4dd3e2829bd98a3cc5639e628b34f8d362e362872f087b58a0c2ca068830989fccfa3a09f8a8708eda05886660c5627b39782a589dc7ea29c62733a290ad456c25e80c8e1a4299169407d01e456626f3d0a07d89ac86e234626709a8115898ce9a3c3625f1f48921896c26e0a8625709a8295894c50279261eb039826a87a624f04282a5892c85a42b62473878df1890ca6e0a5623f177a0c288c623b2b288cd88dc7c67d5623331585de39d61432b58a76258877e850622f063803d88ac07e1ee622731585de39e62232c09fd2219a21f1ee8bc2233621b06781aa00f453302b8531230c9922304c6b31a90ad885cf3e884ce2239d620f1fe88026a9620b177a20704182a5880cc9e23461ff0999f9e7979f7d87ece223bf61f704182a187cce1a84c61ef3128b8d87ac5de0a761e72f487bd878c26679561df29b82a1876d07e43461d709982a1874c93e7d561cf314884d872c26a83e61c71f489e5870df8a41c8e8233e8ed229088f505ec26605e61bf26ea0f586ed07e45b8edd7dbc77e2b89f6e28461b7308a0ea2846183860916d86cc1ae79561af2bd82ed86aca6e0c361a72b188d1868c6f6867ce9a3c0619b41f8fb9865ccfe3b6481739c8c122056193212a18f2998e75862df8a41561872a38ed1345c44a18c487321c8d16248618341f88f185fcf7a4554ca33288eb5246cc86246887985ec7d2249617721b88c585cc7c623b616f01d87b185acbbe39c61672ef8ce1858c86a2b4615f3d58b45856caf679851270a09125855cf562cd4c273098a0d80fcb0280f61530438c5e834614f80988e9852c77e284889641b9095851c8f68098ed9850ca1230890ca2cb613f0ad82e544acf7a44a5f6b2029f6a225613b2bda03d84dc27200f61333a08ed584bcca63645ed73179ed6212612b429916a3b861272f287b5848c866248611f34088f5846caf62ce61170ada1132bf82e5843c27208b610b3218d557ecce3a3c04fdf2ed87b50e6c39a3f74c8b0208c897d5c85a23a5ed72998e717afca8e3b05e9301f87b579cccfe1ab8edd78ec38e1635e2722a8ad1787ccfa23a51633a09fb1452ce2a39c513f01b807628a513b0a091370298a711e9c7a67f2512709d803d444c942329910f22588ea41c9065441c5ce78950ff01f9e9118ac34618a50eb3cf9f55436cb1a78e492f2c6892d0d5cbaa0d550c30d19ebd42fc3467b548d70d188d540fc3d679c43830cc838114cc34278744330ce85310e2c3320e243870cc83850cdc33610c47831d987811e2c7661e2435b0cb835923bcb0a23b4a1727c8a15283c9f22834b2f2c18b2d3b5cb0e3b543032c483013b6cb0e3b64ed32c38ed13b8cb0e3b848fb2c288f923dcb0a23d48eb2c288e923ccb0a23c43530cb8351407d03e40750b343690b1418d0da418504344f90413e8d13e3e850bb44f910541bd12641b50a744d90a53f6d1363f650ab45290a941ad14a41a50af45890ad404d1624044fe34588fe1408d02243f505340890513e5d0c23e54f874308f85403d1124034fa74448fa542dd13a4434b4f43a8b4d2a6d0ba2a650b342f8a9942bd0b22a650ab42d8a99293d0aa29350a74298a4d418d0ae29348634188861805cb06805610700b8545289cafa28961030ada0ff099830d3b7cb0e3b75ffb2c59ff97d4c5ce7d45f3f27d9f3d782c0667825f270d09f257b0c3427b05e5f2c89e5d795cb227955e670d19e6579fc34a79f5e533009e5178bcb1e78b4d5f0d18d5d1ebc76e1eb47bb1db87b937cc9fe37c46130d1861108bca0208b436f0cf836d0edc3420ed43bb0d083b9115c3461154b3b2c58b392cdcb162cd43b30d083b10ebc3420eb43ab0d083a928ac9f628a487b1dd88791ecc76e1ec47b71db87b5249cb1a2494b472c58b451fac7721fa44670d18465116c34611644630d18461117c346117492b2c68929248cb1a24849332c689313c3cb1e3c34eff2c78efd3c1cb1e3c145470d28545152c34a15245430d2854114fc34a14f5e070d29e050c5cb220c5430b2c883090c3cb220c34f032c78f013c2cb1e3c250e70d190e583ec03e7df82620a560f704282152d0caf62d060f33c49f7983bc07623160eb08c82e5839c9ba08560e30ad827e1be831b2c88319784cb2278460df1f58a71836cb020b960d725b8ca677e60d31f489a221360cf21988cd832cc5239a60c706482ce1bb83132c883111c0cb1e09f870278460c329b829982fcb1a1f48a7182ec29a0a98a6e02f8e72304881982dd0163ec60b30a682a2090a0397e7cb227e760a720b8a71442cb1682949cb2c58f562725047442904582bd09a45560ab37d8e797dadf6a41a49cb2728b45829caf226c8b397d0cb167d060a3252a081417d136417609f099810a0a5570724e9705457d1622c3915e3b5609b7ad8e71825ce8e2c3869a3868ed5)) (q (ReplayFast.packedGroup 6 0x349c6b21a996b5346cd263468b8d527c7160e38599526d49e1a59499956c32250a6557002800e07365531ee88c540fc34a0d186350ccc33240f654f2d9845d952cfca30665470d184622de803d950c4fa08159ef2fd83ad483d9da67b8486686520b483920a80e653f2c78b1694ecc563d965372ee841201c836d947c40694750b742d90ed937d9ca3ca99bd0e9c43e10e83a693783b594cc5163008d4d682cc020ed59d368299ee0f699d194bc6ca1d3435b05283590e9cb6e0e9803d68ad9ee67483e268a652b2fd83b5949c0a2026851d932e4ca57365231a9988567dda0a67b83c267d651f2fda51b02883b5945d9420c895c95e4ccfa5e4651330083ad943c0ae0ea650b1ad98d5941d9f667483c667b65035df816a5134cbf3198cbd93fcf363c7979d93ed7823c6978d93dc06e04564f302883b193bc0a20ea64eb2fd83b13f1d9ee68a83ca67d43533f18351939c7ee27658ff29f98fd938c68e1a08676566414b8d98149937c02a2e364db10e8141935c6a659864d319d9515933c6b21a695a9928c4f29284be70248be5932c69663564c73ce8f263cc99c5137c0961378be5584c0a200f560b24f915d53ed60a58486a653e64c31a3964d92fcbea2c68b1e31d8d9e3534be72f9838992ecd6691d64b73328b8d92ccdae35664af04c8d5d92ac09a06f540724f9405929cc027b043530168351928cb1a2c88132927c0ae073456b6829a2a0f799ed159c56a2928565926c13213c845d925c05e1e09e820534c1f2f78b9a307a4918a7cc763008da6244a29d924c05a780648f7a687b601d8425922c8367a66487140845d920c6d68e1647f3428ed991ec7c625288ed162ca6e3bf8f02300850a16283b991dcc7633760d73cba0d5348cd221f7892191cc83a2ed80761ee646f2eb8bbe39a646b29f894a2cb4223088812e00f646729f8ade2cb4cbb2e48cb98aece8e8ae64632558cfa9178ed228e8a422cba1da23a645f45b917241f90d623a8a362cb645b33e9e1e386a1b9094c0f20948295844c24e844645729f897a457642b6ce9c021239d0d72cc4ba1165c1f3128e716fdc0762ed883a1ed5bf3126a4216d6c24e28a5a8744890d169eda7a0f883ca6a15a7b90a9a796cbdc161219b516c9cd2a2778dd56c4db2e6d69b2611d9b116d6c4826fc5b2f6d69c1e11c9cb16c6db1a11e84866fd5b1b6cb846e6c664530f29c01913c02600aa0296c1c06201a805a6c1644b35f8b9232d644713d83ad6fcc48e6fc64431a58692551643f13da43190ec42e6fb64375d6842e5f96433323845990bc0fe039803d90ac3d66f864276cc84726fe64232f1836914ccc0214c641f2bb8b3d906c07e00f64173c18f0a38d9fe58c2cc5a8c264132b68b2d903cada25b8b2d902cada2588b2d901c1ae068803d900c3420cf841d8ffc07a0208a298fecb6e2de8d558fdcb5635563f32bf9fc98fbcd2a26b8dd18facade2b698418f9e3e632a8ca65a663e76108cae5ab63c78f183018dbcafe8db4a8b3ee907e3ed8b1205a87c64298a8a23b61170b082ed802ccfe74a43132a388e909cc2728459e120ad8312095827a80263e31aba14d0bdcafe09582f5853cd0a1f1885a8538ee18f7c64a61c63db78d9efd8f5e02a3c263d305f818a00f40f70af82ba03d80de00f42e30b88aae0bd63cf3a28ebd8f2dfe680bcf0280b8f058f1ca9223c5023065820d307cc1e3f2d0223f263c32c082e98efce8e45763bb0b383118edca6a212635f043a35d09cc2c609c830d8ecc9d2085610f0b1a10d8ebc2b60ba5bd71239bd58eacc1e032a3a73e190f98e8c0ae0ee639f21688f18e6c36280a613709ea135787c96621687c67876387064831186acaf28e14f533d4a1a98e5c6d6064831586ae1aa2cf639312e9e6612961ab2ab8aaa1b7a1aa1b78f018e3cd2e371630f2bca30d8e2c9ce2d163872708b358e0ce8a3298ec18dfc1b60c4637b05ca19b86683018ddc2ba0ba637305c9b8d8dbc2c219582e942cd0b2455636b3a58f0d8d9cfc63e3636332c8ec18d7cc5a27488518d6e35a8d79c921219b218d7c46e11c9b398d6dc026c3847a6fb635701ea3532f39e9d8d3c07e1ef634b066821184ac7c684a63473b79f8e2cb4bef2fc8bee29c63432b58a158cfc9667db633b386915f4578b2d8cdcb222c7871d8ccc9f21f191598cbc77e284632b82b9f458c9d0d62cb632337a9e058c7c00e117631b10d86318c5cb020bb63131118b8d8c3c9be2cd630b1f4899e2136307044a303171a2598bfc79e0959f3d8becd2e3c262f71708e2a8b3515f45790c5210cc5221062f32fd83b98bbc9c608262eb1b287518b9c5c2801614b29ea149220c88242b4f6f04c803d218cf6e21850bf04c90bd8b8c97a5bf5ed33209ed1866e19a23d62df3a386a23b562db1dd8ad18b5cd2e78b62d31de88c58b3cf5a7e562cb34a89218b1cbea7f962c329b83198afcbea2ec8b8d8aec6a286562b77f98efd8acc39210562af2efa2ab31d8b8d8a9cf4681f504f) (ReplayFast.packedGroup 6 0x24c87d227b636b91da36a337669b10b85f99a5c80222866931a9a3bd9a3c2c219682ed938d12240c589319f867262455a793895a656d60531cfa0523ae668b340a39e44a8d919a1c976340a39e44aa12d8e7cd028e76683091825600f667f19186425ab667b0d1a13999dc6f23a6a31b0b0865a8c666730af82ed99bc4622d59e9d99ac77227e8a71999ccae36466636d6a126987422f098822d997caaa996cace0b9634b26ba3496b6dada77783e270b66570af887605066530d28342166664f29589fe1518599992c20e36b85211c9c7261cb872a73f4727739872673855a719c95a5991c84e2118bb61ef6643617832a51e54d3534831e98fc32a56254d351f83264f840d725d896e25094d1034c9f22b890a9000c0d200080d598ecd32897663733ea6333b7a0268e762730aca271094db5a9878252849662f09b810617182a1472d1ca473803d98ad1ee47c803d989c26a03a8295988c0f2036a139987c24e7a15e1b1bb9e1985ec19a268a179986c99a2ce661709f86fa784661333e8942364660f26a8b398cbcae28cb65af2dc83420d18b7e3538519569c66a19d95a5918cf2291863832baa3818cfca7a8cf61c33c5a1c17dbca7a7db657b175a5ad933c6829335e733869e71458cf1645864832c7a48195bcad695e656b2f2a56d911ce8295a6177300a445162c0b616243572c0a1750cbc32e0d548d713d88d5982c266800431333e83123b64f07805897a4348e374488d9938bce3638b9fe67ed8f05981c9f629c660325287c623a491b2b4813624665ff02988261fa510f216910d444c85a2ba911197ec2ce0c265f709982a27e7a03997cc85a91e648327e87723888a718e1c6468e05ed70ada3856b9c2b6920536b1db9b5a2e08b6e2d78e0e7b5936a893a2066b9829a3188a6e39c5ed71959ed697acf5a1d85ed70b086568c59ed61db9b5a2e08b5e383939a7dca5ea3c4801a2d79eca1dd8b7a1dc8cde12e92224ae92d64aa92ce4b792c68fa8a7625b8b2e43491229598cf633e8cfe4ac926206689317b5c6560b0876e6d68b822d78e0e7dc81068819ed608c87623c482ee2c092ba4aa92c685092a1978c65e1d8525397892524e28cae4f15ae73d69ae597acb6e2d78e7a39b8a6e81082a2979c10631865431db87762c089c6231536b4da846a1db9b5a4a292ba4b5864a3a2a5423c492d62b98b7a2d78f5a7dc8ce24b392c696fa3e629d92aa3b0896e972e32645565433a285da1db9b5a4ae8ae608c87767de92c629d939a39b92de29b8e1238a8f1a81092824a8869a850876245792aa0b78936231536b488a5e62de80364da84660068b5e197a5421299eca041821636e8cde197876e2c09fd27e8a5c9979cb7a00d936a119801a2d79222197876212985d27b2536b4da865e488536b2de803697aa5e6118a5424daa5ef176874d4dac6661b286d61b684fa08382060a487623c4936997ac01a2d79e9e7b2a54217481061d8874e0858f1219986ca1b586da4dacdba1db9b5a2de8b5e33789ba7fe936a47891f647a91f247991ce4768e823868ae691565e71299221950c01a2de80362d7865e12c84ba1199eca1748106950874d978e5e23298cb249365e34e18caa48d65bf2c0a5c16d6cafe6d65beb1dd8b7a1dc8b6e26aa5be249523f48f925a33e924d6b9e06e0a65a836b99a820f583e26fa65df2bc8b3d976c5da3888f4639d65d726ea5a5974c9c223165cf3a98ad14e4df724e463334488d914e4cb7a2d78cde2c0a3324e465cb0068b7a00d8b5e00a846607384a608181067b263331db8b822d79b5a383939b176a2a54e4d36a4b18322463536b1db8b7a2d78cde2c0877633888c624d865e7f489ba4b7936a4ddcf127ee536b0bb82c24e48ab60aa82e227e87724da90c60729f8a7e093763848a4a4e686a60c08162081828629c539b96892e14e4ce8e3a093214ddced67e086661a9874e17092e14dac76e2c49b5a968936a4ee93924db939e4bc8a7a8cc536b4da939a4dd93a62b5a4694dacade919a57a4da65c711984a5970c76e1dd88d196fc19a354892196ecd5224c5bc333e816a6f05c83342927570dcd0233e92796b9dae672083c670d65b7274a5a596cc76e1dc884996bcc5610865ab0d39b121229b19967c61e2b45cb372c84a94dfc5d61d8536738ea59d4d8d36224f89624d953634df894a4d865a71db87720428845964c9ae8b2c7761dca2c969eda7a6aa9c0e0f19c51210c76e1dc884181fe5923c88f3a3cb8b8e3c4935681f93d61db8e227cf8e0e1768e6d81fcf223cb8f1281f65a327e877238aa59f09b8a7181fcb8e4f5824e38385da81f659b1768299965ce2a3c265934b18b8d963c6be1d6658b4cd877e4cf537b4e3937a1df93a9961c18221d8925960cf3e87e657f91d8cde31e8efd95eca762cb612f25da12d95dcaee28a65730e386e2167656f28887b995acf1e7e161ef1bca19d3b2cc3687b4ebb3ae8a863b2656732a8d91958c31e565648704c8c8e921655f3c48761))) (q (q (ReplayFast.packedGroup 6 0xa4fcede2908311a4ecf3e7c0693711281417e3df8e91f594fa4d99523cb994da4dcf223c69949a4ce9326208f2e61f69333c88f1a61e692f26582092d3cdfa37f8b4d9f1c6b691f658724fa7c5310c9a29614c2f3108c2da4ac69e6214c2f30b8b8da08c9c6a08692721b8141a48ccd6233886a9cb84b18b6c9fa8b6691f11e9ca1a43de362b45907a4394a22619905a46cb521fa691723488ca21989e9a44c26e171949da43c97e25e94ad7d1cade7d1690b171a571a41c19a265a7fb2198929412c2c29fe4fa73e99049a40cad628368673a28caaa1968ff219899223345932c685911eac7aa28a663b219a6399b3c1a69b362d38b48a11a3ed04243c68cf2c08cda12e8bd22344d2383b82f1262c866262a25d230cac623389b62b38ac6a3382f121cc9922198d222c687d221ca012333879223060132e38e9e80468f738e86d23c2679f9e788c5a3cd2924a69e35a26c94ea2668ef8f48205405d01645968eb05f9f7d788de220c067072b6a705a39c24e0a94d170b48d1600f68e31de823228468df043a0e538bce2e3c068db0e38415405d01617e68d72f087bd40fc2c240f68d387a8a2a1ea803da33c8d295ac07e95a576b19f9769a32c9c6a2064c3611a14261a612719ca4c17f5ca2a8499fd5a31d07287468c301e8365888c99688868bf0818216058893623b58931a39891a2ec34a0d18625a2dc07a9ba68b30668d3224b68af33584b9a2ac9d684668a71f1893a20368a302b83b5817c25e1aaa05da27cbc22ef9fc9a26c7c6a25c172340a81d866c94e1f1817286668932f08ce1a23cf023bf8d2e1c2688b1a7978d954cb663385fab2c0a0da0a99faa2b280f22d8a551a1fc2c2a1f5fab7eaa0d9a21c6d29bc68830418215a1fc6568c560ef2c08aca83b9e35a1ec6d21d768772b282eda1ccb7e338619b1a78d02866686f7ac88d1a1adb361209c8d847c7c684768671928ec17c5c0b27c5686345590d6805685f4488d8da16c20e085817e026803da15c9ba21368532718215537d4de52f877e533684f2aa8635887e21e23162f304182a2109841609aa2f1a12c9c6232549f5278595a11cb5e00f576b1a19769a10c9c6083683f219899623349bf2bc89be2ce683b2998efd88dc93a88d68377f0a7b9a0cc78e6d66257844824e6d682be0ae87aa00fa03a895682f2bca82b2638b39a09c2c28c568231988cd6233681f365912a23d681b2ba8ec22a38895a05c9d237568137ab8a71a03c31e462680b19c867e5ea68076d6a66209380760a965231aca521a00c31e52067ff6d49ab60759ba18c2c1128c267fb19682f19fdce3a1baa2619fccbc21eb67e3093a2fe9899b5a1dba7e19fbc65a0b867eb1f489a299167e718f873d9f8de3684463632ba864e8d867df2ba9fbd9f6c85642a67d769e96019f4cd3224a67c37a6a7c21ed67cf32588799f2caf69a362d71bca2d59f1ca427d55ef31dc9ef19f0cbc212a67bf25da6893dfcf8a3df67bb38e86fe3c367b738e86fe8be67b325d814632b889d9ebe70a12e67ab38e8efd3ecd0aa3ec5e6b3a08e8a6354f4b3d28b4118ade6a18a67a721680d19aecaea9ae678f2aaa78d9e8c392107679f2b282f1407ce8a2ba901d5dcc68619f97718e7c94205ca39d9e6cd5e9cba7970af8ad19b8cd2a9b867930858912081678f2b382f19e2c46612b678778f83b59c5cb529c567832e08b7a1dda5cd21dc77621d9f7d7c9c4167c9842544ec2be2b0826e994a66a44e9f7d96ecb6e1dc8b7a1dda5b95e7d8be1aa979d9dfe476146677b09b859d9ddc09a06e67731b6a2f99dbc59e1638e3215163b3042a3b19dac83620c8426879c08287967671ec807e0b8676332084659d7c7b21eb9e9a01d8bb6109675b03491652a6d0a62a6675701e9ec99d4c4fa799674f01ea6f99d2c42e32b9c9d9d1cb562d68ea59d0c226151673f1f88a719cec3aa0eb80b678f65777c2a12695d673720d913e1ed67330519b499cbc13e119672b1f6a6059c9d0e62b4672332084618acc0de8ac58ef0cf834612948a31978ce9226c89a2a088a1622d88a1a9869662f588b63b86b26224e3738d91513f7c8323f7671f0b08e9a18c671b3208cdd9c5cb6633740ef1f680ee21267131a985f9526d49a1a986b2523670f3a28e825934277163859e09d854563dce8a3a098f59c2cb5a2dd8cdd89ccb1289c6707216893e342a45e3b7670332084599bfc93e90466fb2f19e9d88bc18288b66f7066820d9bccf4e1d766ef11086319bacbce7b266e705882059b8c9ae24a66df1f889319b6cafe2b466d734c819a24a66d310d85199b3c1b200f46c71b19e2d9b2c42e72866c719782e1407e6ba192842e40766bb3a2a6b99b0ccc62e35b276c98dc59afcdf6309501f40785f99aec64a8d866b71b1a19d9acccb2051889d98ec99e98e66af87fa09d4bec19679552f74bd92fa00f61c7212a1c621466ab3a0915d9a5cada258a6959a9cbc28d365871f4a5859a8c0a20454c27258877e3098b2d9a7c92a) (ReplayFast.packedGroup 6 0xad8e0c2877823202f9f6dad7d0e63209f2e1186b5b00980320706b57564864655c6b5355e877e5616b4f27f8545ad2c26e16782a20a6ab47028a4f5ad0c86e7df6b3f09983092a2ca8a0c06b3b2ae8141acdc24a0b96b331c1a1016acdb4a07b9aad5dadb4e07b9ab1566c136070554b5daab32566866e5526b3319a867a5535e837489d2a35a9d25056de820566b2f07881da6986497200a495ac8d1c2471ab214d9cb1e4d9513709a91355dac6725da6b2b0ed828e78f6b2704781da0d64ba3224a4950d6c48e2e883596fbc4826fb65532d4a551ac8c26a84e576f69b81ee6bb49035dd95521a5976d21ecc862408879ac7ccfe3429719ac6df725a46b177c0ab13a76a4323bf4fdf2718fddac3ce2a29c6b0b09382e1ac1cbea31da07dac0c22678186ba15166ef00f82d29bb6affa698bb24e66afb036810a0a3a275abdce220998b223d08b3e2a88aaa2ab8a7287e9eae0c26af3177a299abbcdaaaae45879ce858216165fb099a5f9860cd0a05ba1823b46aeb33e895e3a0a12e4459f5741c9f8a7d5aae72908ed1ab8c5c238a8595ab7c26e1656adb16fa01dab5cb522fda37b3838e718c3c7c68de4f633d8a30d904ca7e258a6ba420d0829044f0b3d18f0a8a98f0239d8d422ec9fe5ab4c3b20289f21ab3c6ca1d75a53694a73a71c669b3a2864a9a66acbab2aace1d09cf9ab3dd2eab2c74a1d19ce5865ce828656ac7342885a917a47d23eca4223e691309ba9128c180e61518b6a27f8dee29c8ad223f87e9ab0caf679661638588b8d0c3c30e0c56abf02e83b1aaed0ea3a4a5810c3ea160c36ab71779f05aace9c24316aaf09f9e11aaac26a03a82a17d3df4e8256aa73338b8d7f5d13e7f565772bb913e95d6aa32eb8e79a74c93e904a9d2431504f1d9904daa7ce9a1986a9b11786be1186a97028883e93d829a09ba51daa4ce223c2594f3bb85123565943653993e6518f166504e032ed87b91e1ca0a3808785aa3c582a9f6a8b2d98c615c9cf365c96a872fdaa7daa0ccd62326a7f7b883b602d8a71a9ec01e00381156c6c2920b85b0b6c49b1a124847e6c26a773c7a949a9cdef200f80ea2116a6f085820e0bb82e203e80e20886a6b3c5a12da99c65e7e8637f1b5a37da98c6b29166a5f7df9bcda96cf1a8ce6a5716fa52d0bfdf8a41c8cfaa7082fea4f6a53329a68983acc2283a673709982a297d82020b18309983c9aa98362670a6a2660a94cf39879b5a2f2824e2bf82a69cd8cf1a93e7e289582518dbc24e8db6637250a635a92c57214e6a470868235a90c3c67166a3f534957651a83226016a3b6b1880276b6a371f58849a8bc00ea8b46531af8651a8cccfaa706a2f04ca955a8ac1321196a27109841a02883b9a88c6f60b3a19e78b8a6e9218319a87dece12c8365a86c2667fa6a170a8829a026806e08841878e58186498925e00f6a134a0927e886973da11c33ea119ec9a83c0720dc6a0b5f0975aa81c37e58c6a0304c8455a7fe206041910210569fb7568d7a7534fef45b837e3fb69f7379853d83ae0ea8cb69e70ac825e1a5830121ccb0221c6753023804607580c98b0e2c212ea75212962c301e9ece7b284b22d5813213e8465122c48aa79491b246a2c1a43c2a60a8824a2968a6209aa90da7cc32247a69ef2c882b68b669eb09282e1a70d0727e2a9c1961cb0216486068c5642b16fa04d6f3e1028eb87427d65b170df84e96c1df8a41c8d0a9618ed128aca2a3835aff0478151015db060159afe0199b15015c0560179bcd122c48a6d2848690a448b122848e6ce69e77049b0e124a429a78de3e89d69df00a8026008800a06ca3d227769db3248459194c6521d369d7378a74638369d32c28ada89269cf3868f2a45769cb27d89fe38369c738e8f0da70c8f623c8a4286169bf7c08e3a1198c923bf660f065a60e2a98aae2498a6a0c269bb16fa0410c5c2660c569b73a68efda6cc0462e48892a6bc8021e069ab126a6f9a69c5da39d69a33d08b3da67ce223cfa231325cc96117699b3d09f79a65d78a3cb9785a64c26ea63ce2a173a651a0ddfe6a0d4c473118c327f9698b6358cfa633696ba5a8f2a3cd99b9a5ad9363c69939643e96a3c68f3664358932b78f2ea1947a738287a5569d89256963873cca3858d0ca768d0690329da9018cbca7a8cb672f325a72d86dcae286d43a70d083a589fcf1689f520b0419209915cf229154a8b2548a89853c93a85363e3386a3e18f6c2f68f6515b2c391598e1caea8e16893a2488c59dcce223d1a771a61cdd222d8dc5326c86a32669833798e0d638c98625698e18bac5c28ba697fa5f8f2a3ce94f1a5fd4b63c894ad18bc62e18d84fa1c6697b33588d1a5de47201d87ba2f28e71a5cce72a5bcdbe36c88c995cc64e5a7439f1b8a572167839e04563c30b0865a8f0696b6428f2a65b69671bca261a58cd2e960695f255a565a56cc163c1695712c9ece12969532ee9101a53cbbe383694b3a08ec1a51cc561096907352a905a50c6861a39765)) (q (ReplayFast.packedGroup 6 0x61c8f1e9669805210c3ee0999e56068a1b22108f1a4b39f9b4b492d67df52cf0fb88423ca8f1a8708ece0999e5606da102412a59a1c3504b800980d210e1c20fb8ece0999e5606581b6058a10219982b6210829a16985da177870eae78cf333c8e1aaf597ad33ce3ea33c97ae51a9746587980e5fe837e3a0a13225c916a457900228f4cf30ca946251293f652194720df8e8284c916645a916e45d9146400a05640ea36215984e61cf942214a842a18fa84e41248430fb82667958196068a1b206da1021998232093abdaaf7884249792b67e68ad629da60a17692863a3a2de4579166261897e30892ca4a7a3423d68c5282a4843af7a1b20999e560688196af6824e0fba1021999f7e4ae8a762b5832a4a68cf24578936261897e4b388424a86bdf87083ee0999e56068a1b22c88e12386a66a49f9f7daf6d18e4629f7daf5c32a5186b9f0ada0d9ae6cade6194cf398283ee3a08cf16f3cafe0939bcd870c266795819663dab9eae6a1c24b06b9b0999e56068a1b263dabd64b1ab99af5eb9e0999e5606581a286c9f527df832a4636bd30ca946dae7e1021b3826679581a286c929a4a4ab9b7df9f510fbc3ee0999e560659906068a1b27fa92daa04df7e7d943efa0483ee0999e560659906068a1b26049292ae668130fb8266795819664181a286c98f6a0492c261dab9b7df82960408e2200f8a0282f68130fb87d20999e560659906068a1b22c8a8127df8296040803e2808a72388ab230ca9489a04c2667958196870c32a46243ef0999e56065990663da1020fb92da4b0918a1b79f9b0ca9291641d8f684092de4b1918e1b7832a4a643ef0999e5606581a286c81b663da1020ad9f7e7e686de1c0a1c20a6a17e0a585a63978e661778f3e987a50e0b982e22c0863e27b83ee60197465fd97ae587980a641837e3059c790fbc266795819663d89ee86c811601d81b61c0a50e02fa10219983ee51e947e518946e51293f652094720df897a98dc77e71d43ef1cf902e3f6832a6089632a82986e30583ed980c32a52161c30999e56068a1b27df8f1285fc26679582b62c88e2299782e687e8aa2a045f9b09998f661d98827e68f3696698117e6e1020999e5663d987606d8196522832a604a60a06882e25fc97661978746115a6ca5ac5a030ca981163de99a0de98820dea11a24d9f7a3c48af60999e56058a1021998f564b492d661e98f660a9a026158cfa1f188f641f916e3b68ede3a38e1a5fb86e65f25a032bd826679582b686c81a2ae658f7442a61a61098562168cfa98d88f2386907e5f2916e1b98eda33cce8e5fb437b2bd9e5aa669f7a0be837a4b69f9a4ada61e3978cf10dedf7284689367de8f122bda99a0999e56058a10219982b62c882fa680a6161739f527c8a5a21b98cf208f82020269f7e06881360bb863e0de980a618987e5fa975e63d98522b9a47e342916645b914641f9fbe23da6021f1910a609437b38a837a5d9944a5d4a1c233eaaea445974e364910a327a976234437b38a837a61a985a52297f22b9a6863408e8a611910aa5d982e23487c632788f685f8ec10dece2a8658cfe45ba05644884ea365837a304859a79f8e71680df7284689367de8f122bda99a84086660999e560adab227d6824a08f9a025f392825f1aa12ae7a19633f916e0bb9122196a5665a25a030999e56ac882a20269f5a08f824a0be8cf27dc8af6a66a1020ad8b220bba9eeae7a21a7df860617f81362b48a5627fabd26819a0215599f1af4ead60ee69ef0ad8b2227ea9ee181a781ac8df728468af6a669f7a0999e5684082b62c88e5239985de99a817aae786eeae1a50eac8824a0a482ee196836669e963e58d93f65818cfe5da6b232bda13d7e6df727de8f128468266795816284086660ad92924b2a98e49fa1f2ac8917608c903a0a69f9a169a7e5ac8c936386a1f2459916e308907eac892ae98d8cfa4a988f644287c64a76b23263899a4a9a32e4a75f431bb9f41980cdf68469f7a3d5958e4b292ce099a7367d6ab9e79582a238a809a39c9f7e20f81a22784cf30938af633c829a7d687aaac8618791a8d0a43190727e2a1869806bcf422907288d6bcb3d0abc7388a19daf0ce228686bbf3d78b45aeece223d0a1a1aedcf5e2cf6b6339e8e6e304ab6197dc5da97d6bb301c82a5aebc6da1768f09aeac77e74c6ba73d0a1edae8e61e3978cf1ae7caf6a6882b60999e56840870e06781aaae6df7e0b96b972d48bea3838e69ab1cada24faac5a99cb02a996b9387282a1ae3cb020ada1fe0b96b8b895a7e29986b872448d59ae0cb029a3564f2c0a8762345517593869e1a89515593d5061ad964d0c3c2660c3482f29c882e0a86b7f0d2834216369af3c88f1659a5ccb2e5a9ad3dac2ce3a686f618c438b3da83896a4dcca2009a91370eaba3706b7b52a8f1a52d6b7738a85ce8248e6e2eca981adcc1120a86b6f34084e9adac0ae13c83a9ad9e4824d761b309aa1b182ec77e29e8ae22cba1424338232417a0b9) (ReplayFast.packedGroup 6 0x7e28722199a6161bbaa121b7a0964a246df2b58a763b39c768868e8e4a1434f08b83ee4ac92ae87f94760d3a05a0fb86de616822e093984a2b58a7684086667eba60a5ee97de3868e8e582915d816c3ee1b7985a08b92b24aba1fe51d824e6128ad629d8252606823224d897260c86ce1de8a124229f8a0ca97fe7eba60a5ee97de825960b3c698551b7c3ee08b92b24aba1fe51d86de84046cf08f824a0d5aa71094c22e0fba10209492b24aba1fe51d86ce61686df1b7834d412c5de0a846cf0fb825208b92b24aba1fe51d897e093984a2b58a7e1fba1021998ece615960a3a0915e38697ba0ca86ce5ff425329f87ee08b824e08c8266795816284086660fa82523c4960a1b7a0661c0ab327c4a4824128f363cb929260097d25eb9746602a99e587837e7f88df695a8a164228fe241c84e697ca47a10b97fa21596922c0a9797f8ce227f8600343190ca3f88c2213aa34233d98e337d92cd412c7ee582826684086de920822e60392d2412560b58297f26038f2a62057f33c68f36604560b840a9323c4822e08f824a0999e567eb86d617682a2026928293d9f9e4da9f9a80e92d73c692d94a0c5da4dfa232315865e3898e7a8d4aa25094c22e09383ea08c82667958162840866691a90c640490727e2a47a2a48a8e094a60a7fa86d64a0988291f97614a0dfae816a4c25fc9766a99a69a5ac42530999e56058822e09383ea91a90c641ca47a2158a8e1f1894a23da5f243291463089f8a29fa1021998b2258282524b792d687ca5a24a0425329f822e09383ea91a90ca30891460999e5605890c641ca5f21f1894a23da47a2a3885658287ee08f824a08ca1021999c7609498e237d8a166809865094c266795a102199822e092823e29f894a09383ea058a46a431907291e8a8e4328c22451a5f21f188f6215960a71d9f8a1b982526039882a7397c9094c6e608ba102199a00287f8252816e1f291f973d800d2da87c927d71dc4be985a21aa8492daa739291638c22e09298f60999e56840870ea63a1fe1738e2a7c88e6e39c809a94e8115582c22e09383ea08c83ee0999e560ada066acca4825829a0237d98e2ad6925e4a98d022c0a316a0892c9638c266920ab3208ba1fe6385a032858ebe60086465f858e36388fda5d158e333d8d024b3980a0ca94814b3ce224b3560b33d97624b498663408e228d0987a37d92cf3cfaaba39a504b87fa60108bc266966822d33cce1a86148434a8929e24f895a605ab8e51b43eb2b5ab9908bc3ee63d826679582b62c89f520a68296177809a33c822e61d984e210ab32388947e070a50ea8282e6a9e8aa22c08a7260e882a2519c4d08bccf20999e5608bab320648253680948908bc3ee08b825271d434f0ca97fd094c266795829602683ee08b82e20ad82e62c08aa20a685de070aa7a04c9f529438cf216981628408666094904a980ab2218f80be0998b228198e221988a721f0882a0d38f3e0ca94624fd944a51c837e24f9c7d0d3cade3f6873e409902aaf5907245183ea0d384ae3278ec22a38e8a23b98e25194fdb0ca94490fac73e40b8fda0fa832a4fd43eb0df83e908bccf2099829a17782967d483ee84082b62c8a0da8279f9e03c82e60b88aa208ba066388a17e198aafa3cf8b522d9a7167b2a78908bd2de4b6870e80e85fe08b504b3c48f36980a09e85f9881094c2660a685de7d49e569438cf20a583ee058a10219982b62c898125eb97465878e220df8252412a65e0b98f122a88b0287e8a725fe8cf61f0a1d26c58ff64214253099829679582b6836a09e08082525fe97f685b980224fa635412ce225d1809a05881c251a82e6a9e895a2a88b0229c97fa603882a9a19c7e3cf980933cc2660a685de1699f520fb9e56058a1021998ece4b3960a1c3a00233c904a5eb97465878f1a87c8d0a3fb4cf384086660fb9f52099829a16985de4b3960a3b3870e8009e5605882b63caa05a8368cf1816cf2a8409f520999e560a5809a0a685a619982b62c89f9e03c82e218f85fe08b9fee8168e12386a66a49f803d816e1323b78d0a5d860035ff97ba6158f2a386a13245d903a1cfa7ee95c560b4b382660fb9e56064960a71dd7fe0ca9475582c266795819284086ee4b3960a51a97d22569c767d1cf1a6035c777d497ae4b382b6825916645c9146435a56e600a61e7bf980e37d863e7d1560b4b3ab9e8fa8266795819284086ee7d486660ad82e62bf832a3ca9462519947a51c8e1a3a38a7658252cf099829a17785a67d483ee63d9e56840984e60192ce5f081621999c761bb97e6825917640ea7e60b85c775f08e1a199975aa829872342a05a84c484363d83ee61392c24b182660a685de0a59f5279582b6836a09e064817a844983a608a16e943aa0a617877e24e9c750fbd8f684086660999e5606da1b206883ee3b3a1c221092c64b097c27df8e1a61c8e824b3a1324599146800870e601ab9e60ea3629fb96a5800c26663d884279581a286c92c64b09f7e96652cf)))) (q (q (q (ReplayFast.packedGroup 6 0x63d81864b192c2139982207fa1fe51f83ee613895e61b824e840a0661c097e67c497c2094902a451987261792c24b186662b9855e7ef8eee37d9fe1094c26663d818613998221c097c20d3a0665f9a102199873e191987107fc18663d987263d83ee061984e09487ce2908a36139822e4b192c287f947e0999e5608f824a886975a093985e4af82320588ae615898763428e82a70a1823e6908a216885e2848a162e98dfa413805e01481fd158d8f608b824e061985e2b98a4228d8a4613998224b192c20999e5608f824a886872208ca102199a0661c097e65f086463a2834e1cf902640a8ffe30891463889a0237daab6a82856d0d3c5a616a82a20449631094c18663d84e6608822e4b192c20999e5608f824a886975a093985e0fb984e058a10219982525f9856223d9076421914640e8ff613a98722b986463a29fbe1cf834e37d85a661d8e221c09f06a82456363d818684086660999e5605883ee61392c608b823e09292c2886975a09497e613998220938cf63428d0261d986e1c097c261c855f61792c24b18ae6191855e45198e27ef455f40a873e16985aa8858c5e58c44e706198f608b92c64b0a1fe51f8266795823e092a21a5d68722093985e27c83ee6138232058a10219987c629e895209497e661c86463a2834e61d87025f084e633d8d0261b855e40a873e16aa99e58c455f5f98e8a6178ae64b092c630891466389a01139cb0a23d907a421903a3fd873e13a855e15890a50d3cd0a851425381986e661d97c23428e1a86e88f5061c22e0948fee3f981865fd929e87fabd1061cfe6061ab323fb822e0d39746497a1fe3f6434f3f98186acc87028198fee1b7834e08b824e0fb82667958162840866613992924adab5a810927e4a185de47e856695b89568ec92c93f9c186210c26692044e73fb822e09398f687f84e69909801139c22e87f81861c0a0663fb86de0d382320999e56058a1021998a762b588423f99466518909624d895624f948251c86ce1de8a12422909e3f88ffe40e928213993f54a0e99e0615097061870208ba1fe210946281994663fb8fe61b782320999e56058a102199a56e4328c228d08df63888566aad93f5159d0de40e90c63ff8fe2139c37e16a873e13985ee159484306187023fb8266840866679581621b7834e256a56e0ca97ae08b82324328c228d08df63888842aad961d210d0c63f8837eadba00260241873fb8186604832a2104fef1b781860d3825208b824e08c8266795816284086667eb9fea1b597ce61a982e210976629d8ad62568b2e43190ca3f88c228d08df617682a2044963e0dfab6e61f8f5a3148e791b7c1860d3825208b824e09282320fb8266795a1020ad8b223c486de7eba60a7fa86d64b792da61a982e210a1fe29d8ad6a4c988225685da3149282aaa9f9639ea8b60708a563878df6a75813204d8e0e2858ad22ef90962c082de12d906e61196b22f2c85a9ac46df08b824e1b798023cd98651b7c6de2f28fe708b92924a6a1fe51a4bcb3cd948608b82667979f9e7e6484308b92de4b6a1fe52246df0ca86de33d818607499060d3895a2b58a763c4822e09382320999e560588b226049292acc9746340980a4b38df6285908a41c8e2287e8aaa2af8ac63a48a7238387c22ef8bca23b88d221697f91b7c1861b7832a604ab325d146df0ca834e3c48186094822e08c82667958162840866660497f61c097ae2568e22abc961e0df9b163f98ff23fa8c223de90028d088f637d8a462908e6e169856d061c34e08b824e08f824a0fb8266795816284086de06181d225688423fb929a600a21a5d18d0a7d192a3aaca56d3fbc34e061895a094822e093a1021999fae98286d63fb92a271d981e5ec8a762b5a3393fbcf1a3c4a1021b5a60a7eb8ece0d3822e0928266795816219997eea4c97625f28e8e4a08d0a386963a3fb8ee171de1021b5a60a7eb834e061822e093823e09286660999e5617682a204492a20fa9c754a8ca8e3a397425ea8e1a4a85c77256816271d8a3a3868b2e7e3aa1171dc95a4578ed629d916e5ef975658ba0563429b154aece8e8ce52a32568d0a8608ede2a1a45d210d2921b5ab59061c6de0948266061918a4a4929e176a041061c25208b81864a8a1fe51b41871b7884206192a73c69485210c22e099a04287f85da4a641871b781864ae8ad629d834e840866651a9fae98294625198e1a3a3a706457893671d418708b823e09282667958186886a1fe512418700d929a061918d1b7c34e0948f2a1b78936255893e25688424ae8a762b592a671ddc76969918d4a9cece0fb82667958b720d0833e2df918a4a992ca064810aa32925e35891fa3428c526a05c774ae822e08f824a08c826679581628408666886a1fe512947234286ce1de8a1242290727e28eda3b7960b2a388f91b7cf2a0d3825208b823e09282667958162840832a4aea56e431a9c234286de512925e498a6ae5d252bb08b824e4ae92b687f94791b7cf2a95b90c6) (ReplayFast.packedGroup 6 0x810aa1a96696ae9829602491a5364908c61491c2668e5854e17682a293b80f2810aa1a96696ae98296020d99246490cb5e2d8a736aef9a02490972a5cb524709985daa86a59a8e5a60a82a8f5e5ac9243099a04238696863a09242491924e82e922d490c2668108e1a87f8e82490924a48aa0bb2b7a45582ac5da099a042966a9a639e8e1e95a9b5a383609f09989514a8c95633e92a1821c6ae9c1605b33ea085511c31e5115feb21388521e59ef17f1c3c273c4d1740f8d15786ce2a31585ca39d573b2428d5914dce3214d85955b2cad629f89629afa0b954fc5be896542f7e2907233e895ea4f49cb04490490ded42e442856e0de9f725a49e1a0c7a99a2bd89ca9869fea54f97125c7954297e96fa058967e9a1973954fd10a7dc9692786831e2728af69869fea5b286e654f56cb5a4831e7faa99a54f96fa81696ca7f196b954fc31e54f952d816d6921a0a11aa669f7a59fa4b2ac79d2a63d87197fae11a24da99a15b953a5cd970a5c6a1021b9a5fa5be97c6199816259f8e1aac7a631786e15a50856ff2508ca63a0aa7633e94437d591410dedf720de50b342ca3810ded42e786a99a85696920de942a0c78af65bf95250dec37a85696922bda11a98689365bf9442511970f0c79541510c56e54f943651093de0bf91428e1553f15b831e54faaea54c437b8569692442970e50c831e0de952d786d42e8569692272943e2bd831e54e96ff0ad86620bb56fb0999e1950bdf725a496fe50b9fea0de96f97fac31e54a56ff7de8f565bd96faa6696fe3a0a11a24d856e7fe89aa5ba96ee3299fe9800d11636447071c19ed57faccfa7d591169845fc715b96beaba96cd7efcca677f4567a2980be159422f05a822d3ecc2b23eca9e57e6e3fe8d45f8f0d0833e106456f83c856d7d1caf2a68458b1629f0744ba9e11cec73a7385eeb7ad859979dc26e16686ba7ad5e5f09b82a2ab3a4f173ac26a0a85ccb3898c2a39d5c771b2a4f1421ce263879085680dcee70283c27135087375a2ae374456f15b9085641c2320b858e31df9ce95a1c6ae1a696855cccb6a38f854715185955cae2e25cd57270c894215c1c10a810aaaa0a98262906456f15b96ad2eccbb25b756f30149cc93fdce223118e7515bd6a63fd856e48796f115bcf365a4aa1a15b91ba0c8936a46056f3388856e3c48f365a4aafea86a5da7d796de1b496f219996c67e58cf634a951e5a2968e2ca82b2097967e5a7a30e5a556f33cb96a95b9c9ba23356df388aa928b18f013fdc56e3fd8f2e3cd96921b68e229dc924a4938f093fdc56e3c492424918ff634b96c7388aaba39d4ff749192423fd9692425ce22aeb492f1b6875d15bcf12425856e83c85da5a48ff624b8f365a9492f3889fc624b972954ddc466e384c6724456f425a99a17390961778f1250e856e59f543b2c7a5129ce8a932afa1f915bd09638885de58085a63c4943a19996de9ada9b61bd969233d8ff634a856e3cd892f0c9953d15bd6c654d97160df825e24b84ea3fc8fea3ef8f7a400830215b88fb2a488f95b7c5da17796025a496de3cd96ca5b9837e198a67e71156df58096c60df96925ca96de1918662711543b42585de5808f12af1968e5a2837e1a49c494adcace4a0caaa0bb50ff142a511427c07e1ec50973c49f7a421d6a65ac8f1a5ab507b195a58d09cc6d609c492f058816605c943a5c58d2a9b8892e2b1a839414c28a29c504f5a2825e5474f633d88ced411e67e5a34ff73fd972a3ce97313fdcf325c94fef3fb894a5c14fef5bc893e5ba4fe72eb8d9e3384fdb0238802032a3a62d240cf01280cd3e9d8063c7987528fca0a28f4cb74118cb50e2cbe20e24f9b9d09e760b94ef301da2852a2ca6639a4a47a3e8b4928fcfa608e4953041904923dc26ea42489b38a85ca8a6485f414832d1f3ebce8cb47933d6875d1c0c19283846df84d8a711b3ce2a8249eea39b45671f1885aa2f45630518cb222644e704182050fbc6da9bc422f0978e1a1ac8a8907fe1020999e56199816263d83ee08b824a08f81864b192c2613a21a87f975a51f81fe6019fae9829fea5f097e661d8e1a3a38d0a3b8916e41fa0566c59632175ab7260882531f1895223d41ff06198f608b92c64b0a1fe51f8266795823e092a21a093985e0fb984e08c816284086660ad8b2207f8f12094a0661c09f125f098722b98f3261b8e22a679fe258caa0a37d85aa139856260887c625488ee23d88562168cf660ea5822c08abe3a48ef27c5a91a383456308b98f606182521c098724b18266795823e09292c288681fe3cc986ea67a0667c48f127f89632a2da50e3888c527e5829269e44e741d907a30890020d3ca3e285425307f98f606198763c7987107fc18663d822e4b192c287f947e0999e5608f824a886975a093985e0fb984e84086660ad84e660881fe24d895e251986e60e8b021b387920949876342834e00790fe0bb9872327863e2b98e823b0855f7d88ed90d3d2c20709ef2026a1cd094c22e)) (q (ReplayFast.packedGroup 6 0x962906a30890c6225a9022cb8eae4d551a32de8b6e3d69f5e41e8d61461d1d241bc3264d94bcb4c580d24ac803600a918646881be4698bca950906e7d7832246b506f33d92b2256832247791f247d8f1a3a08a392f2e4b22f2832247491f6368ce223cfa9b52f2cbca0c88e823c6895a2de8b5e47791d228e8d0a46fa46246e8cee32c81466be4bcb256816a95c91de47491f29c18ada47d8f1a3a08da228e8cf691891ba2f28cb2051906e6de91523d6a3624754a3b2b6885a9179f563b490c628e8b2d368c16a47c8f1a95c895a2de8b5e33b8da2918c43614886be46b4da33698da275351a74698b26279802a00d81be4ac91862568b7a2d78cde9189bbea7c8322963d1de32991f1918c16a46bc32a47551a72c989e600a803606f92b2461895a03491a67d791ae05a91de47a9b0747d92ef90791f146bc95a6e551a72d78b7a33793124c891d24c7816a3299bbd468d31646180d200d802a4bba5fa9b8519f4e3a4464ba51870349196468a462469919e7d791ae3d692b224f876e46a86566d68f1a3a0a58e51ea56e4619b0643164634ac91a2034919646aa41e46b9f5e467d19e034919699aa601907cada2168e8291853179079316463641f0c8a41d9cdd11695967073888f3e87b657305aa5719bcccfa3868ed19b8c32a4c265430c891d14c5e5be03492b24c593678ab93094c5cb822e28b5e2c98b7a2dba5424c7a07e975930e252876e6d6931695b90c67e290721f193664b883124c988420c991d10c4c6820c453672e08b8a2d78b262de8b6e950931e81fa5d64c3894a1db9b5a4c5a56e4318ad627e87728b893669b882fe4c966e31db8776975a5a27c8a62e4768a9e02f91b229f894a91a88c643389c641791ea305a0819b0ce2287b66bf176875d9add1f23cd91d599fce2299fa3fa7f666b39ac8f2a3cd93d59acd3563c6935d9a1df8a911667f3888f3e86865bf2de8b5e950a5beae08ce199ac03600aa5fb97e96fa07066437d88ec198dc5bea21663310b837e70e657305b91bd907c1fe47161ab3c9a57142cce8a2c2885a42c537b86aa41e4de65d32bd876e1dd8b7a2d7a5d23376617064ab3d980c3260ca917997dc32647765b3271aa81866c2b286665ab3cfa7b592cc32247c4c2729d8c258cecf461d861c32ba93b9797c5c2ab35b0b96a9b094e9e1c270152ef09993a5034c0d24bb9e5e92ca5b20a193a68ce65b303492ee79785da875a33994ec71e1d364b31769f5a8ced2c6463832247161f71dd89fa7a8c2da7a853a700d802a8ce40d379792ee03492b21db9346467895a87d91d66d6933e29d93a64d561f70c8934583cc112317a5b179dcf5a88c5e5f034a2ae4a653ab98b93aa5f15bdf3d685da38a9f527979e768b953ab3d685da88c8a6e87d53a72b78e8a8b882664b9ab661a6aa594bbc0d27dc9299419ccfa44440d341980d294e8b1696892fd419c0d294ea6026f782b219c92b215390664bb885a2c2876e7de9b5aa668f564e9a5f64f5a75a92c52ef4e29ffa0c791a9419e0f294e40d394e8b169809bde4aca5a203490663cc97c64aae8aa0c79191419c6462c5a5a21db9f7a6d6a99a3d592ee5f193022b9831e5bf91927fe92e9034e53a9809bde4ac80d20c7918e7fe92a9034ce8a0ac8b0a2168aea41989f2034a2724599142911a3867de8f423d593cd419c31e191876e4199f7a3d08f566d68aea4ea96fe4e850673c48f3290793a2a2a9479283caea27c877e29ea272419908a2258eae283653b94e92c5980e53a4b185e297c64c39309ffaa2a938597dce8e3a293d597ccb2227e8af60ad9f7a3d0a7818c3c5aa1cf5dcb3c98f324f55bdf94e91e6ab0803a006802a00d8b1696891ca19a85e298a86468c391e200a8036006803a98a8ae647a91ca2c587224ac876e2de89fa2db8af6a6691f635387129e08cfa7d29dca7668a0a0b69bdd94ec18694e657319da48194ec32647164c346889be46964b382597c6920ce8e33e8ed909fd3be4c0827e906647b3a6a2db2c58af60b0a2d9906ce2a8e563ff0b087118e9cb220b3a2d98e5cb1699a6343104aa0d8cee10279586d6070630f1db9b598b8ce2a2c8827e99a62c708c9f518abc5da4da629b2af8ab229c61d32a78aa22fb60a329fa0a1873c0fa08561c36cf847272561bb320a499861d92e340978d2cdcaf22cd61832d78b7a337617f334a6c1851dea67f351131f1877e44460e3102a6e982edce61309c4182cccea31d8ce22d48bc27f48d5582accf69a75cb32dda70a72c4863386a6a91f2c7c61f28861822c5daad85ff79ba8e6923bc7c61df885aa29a08a23b50a33d69fb9293db1e6cd83c26c345671f189f21df90a2293905641f85655cbdff684652fb09992f95caccd637352430ada315486c37e7125217580856e15382668e59242176a59a3d682a293b921a87f9246485521b580856e48692470df9c59490c2667e78b2217692422d48b6a2db8b72389a5f682c8a023838bee39c5243099a39615385da0a8a4ee) (ReplayFast.packedGroup 6 0x3c0aa922aa8b3e480a2fa35280d23c2834a0d0ab7e4a192c2470927e4b292d21a58f2e7619c721559d75480d26249796dd44be3360ee80b644b51d32fd840671da51d472ce262fd8e7546fce2630d8e7546cc3a216751af2ba887ea2a987e329a11a856893626a982e616885a1f1aba246ad86a29e877e8529f6a08c8c16882963d468cb022bf87bd467c50e92947ab2be87a9465e29275a4ba77139c0a0f29d411e1cba61e143d30f49e2a71083d30f49a960f59cf10f4c3d20f39aa90f7c3de4659bfe0f49c0d0f7dbe271083de71451970f29fc5464cc827cc518724f94d545ecb762d58e0d41bc36a0d98b56003846132dce1a9154b9f2e78cb61e24f5307b9b413b7d41a5038f1a50549cf140a4ad225cf321a2a1951cac9fa9e0456773d872a749454b342868a3b7427f7f68a6e80840d31599f7209f80d215291d215992b2475aac247a889647d8cfa3c9a2da39f91f2273a11a7fea7ca24d91de46e9f56450a361273c54a09f80d247485664acaac222591f647c91ea4758f2645eaaea4778af6ae08b7a2d78ce2970454b1598af6152929aaed8565152c5662c5a5a215980d24ac801a00e803600a854a4b892aa4bd88964c0868e33e8f264bf8e823b69166451831e464a7ca7fe92268d892e9225c5662de8b6e3888f42a6daba6355454b15980d24ac854aa6693224c9867e3c78af60c78b3a7969196273931e7fe930e9169311152c54a15988961bcabc92f2ccfa3c98edd225c89615993d64aca2da7dea11a39f8f123d589367e093c645b8cfa448831e46aa7ca7fe96ae9999389225d2de19f831e9119166451918e2de8b6e1598af67968d4e8b68e823c792b29f29ffa97492522258cfa48fa3629304897778860676f864e488454b498802a2db83ba00d827e073867e1c880d24ac8b8200e8172225854a1c29ba66e085560df9baa1779201225d2b205c867e1c8856691e802a00d827e073871a6e4456715992c509fc566034827e225a66a4c64b330519b71225c27e99aa5f1131cf16aba427f159827e4b180d27fe84c62258b324d7abba4c24b332d78b7a7fea8aa33780d24ac876e2db8f523d7932635393ce4f5a38a4dea0c670d8ca677b48974e38f524cd44c78b89ffaa2a80d24ac8b7a2db8ece35384c64cd93864e293124ba86c23d78cfa3c5a0c677986ae49b44c78b89f7297ca2da856a11a4b9a0c639f932e24da3e249a427f15980d24ac827e131887e225a8aa8b8a5f28b6a7ca856a11a7dea0c639f925224d8f122cc9f56445a6125f192768f893712ccccfa72048974ac80d2159827e1318ece2de8b6e4c686e683192f249c8d623868682342887e3b387222de8b5e4ee8f1e3a0a14e4dba5b64ec8cde3d99fbd131c4c64c6a5be4e044c73b3a8aa7fea2e24c493864e29dca467916e4488af633e9ffa2ce8936959a7ca48d427f159827e13193be7fe938d131c56603488964c69f464c4427f15980d209f889697c931909fc87e15980d24ac8b7a2db8b5e00a93be4c9827ea2a854e4f38d4e83183ba2509dca4f58cde49e9c36329867a77f9df69a29c867788b32131a3a61889cd1159c1861594897831a67d159cbca4c58566225906e0c991a141bd3162f2856622580d241b8b5e2de93162f2856646b918638892b22259f5e33791b2a598cf646f8ca62e08b8a2d78b262de8b6e81f893e1db83266d6933e95ba33243451bf7d791bd46cdf5e4ac803600a81ce8fe91b246fc3264d551b3329832649a81723409bc546bd18622580d24c79f5e0c9934d461c89646183268ab934d469c6be80651872de8b6e4ac893e2258b261db8b822e28b5e81fa2ae0c9935e6d682fe4cf907b431a56d225d1ea03491d247792b241e918647d8e22225a96634091bd461d2ee47a489741e803a006802a00d889647292b2477893e47a80d24748b262de8b6e2d78e22a598cde96391be0ee9df672189da0dfa0f246c507b2e08b8a2d78b262de8b6e47aa07e4ac91de24f80d2474876e33d8d4e3558e9a1bc91f26d6a31a47891ba95b9a86a5748972de8b6e47a92b247780d247488963538b1e96848979fd9b05159cbca4c580d24aca5b64d88896461856647791d236891f634291be96d91da006803a00d802a46991ca46b91d63d6907946bce1a29f8ada3ca86824578e8247c51a796d91da1db91ae4758f2a1739b5a5b291e1159d2b203493162f2a5b6225876e0c991a24698a7e4d9856646b82c29689b5a7c88a9e4cfa58a02fa0ea416d05aa2951af3d685c21ae875d159c32636885668ab935d159e5b60c991a615991a1469e2ae4cb51a38ab9335159e2ae29f83262c2876e4b99b5a0978e1a159933d461e5b64618da246883268ab932e4cd8a7e88d9072431a6b29bf51a396d91de47691f62b6a23641c90c6468a469225e5b603492b233d918622591de4768ada88d9072431a46a9ad9f5e47d91a33c691f1225c8960c991a24cd489796d8ada4ac885a33d93621db8326468932e29fa2366d6907641c933e))) (q (q (ReplayFast.packedGroup 6 0x3c82a5734dfaa092a22172ec106a7f84162ee8421721c9222498cf60589e223b85c8314fa9f637a8e6d3a1c5d290b82a531ace8631a8ec171dc2660a5554b7049c9e11c9b49184c6129c94c4f3139e15240d54a2409c761a486aa56a5c77a4a959d246ca562465c533888f3e8325c4f2958c867fc531f1bd931d32fcd6a32f5c3704c81c13dfc91227841532e683e278040cb0548f7e03259876618f1e6605b132c78b1a3565797a728e695e0db125e097963cc97993becb02833412f2fa8c763548efa3bda4be2ed8a720c1812e22ba4750c1c0aa0c15b776dd81ee6b85b13a658f363ce97a167cc0d2355a3ca353572f2f184a244050833cb908112ac4aa6c4856d5c8c4f208156c33a48e967f0a3d5151e4425b0956d09dce923a68e3a09da8f630083b2008828215156bb76796ba75b570f0d0834614656cf3a48e967eda3d55b0c6961a7973d5aec5f272e508325b90828e0504fa2d904d5adc6d216f875d004c01204551af09ba9b942ddeeea029571343cb923198c1a42d8d0d460c4a68d6856d45fcbce7f94d972c7a9929688d95441e03a0a5504f7ac8bce28a437301e83713fde89233a4d973a48e962af8b1e09b85ce8248ff65b18eca2fb86cd23dda9a0f59d091fcca02ad3430fa66904e441830e1fca8aa0de9ffa5aba11a7de893626a8e5a397968a365a20a8d588f5441c7f25ab9ffa5c491ae7de504f1fc837a1fb872245f9f5123dc10610947f350886fb07f88f50c3c6fa508a11a24da61eab0a99a1fc96020de96ae7fe89aa0c397125cd971e5c88ca62ba8c161f1885a29e877e7da430f84689aaab09ffa24d830e1fc837a5ab8d9715b868287c916e44896025aa856e3058d963668cfa411cca65c046fb1fc96020de80c20c7830e16a87222bd86fa41186626a69ce20a4a3ae54746fb5be951d0c3d04e0c787f241381d2580918209ba99238a85ce9068e7239b830e1be8af21738e2a2c59f527c8910a2cea53693daa9644d99f268183c267a46fb3d5953a07496ae2c58cea54b8ca625d9d4668b91050c3c6fa0c3518354882665be837a5ad87eeabd96ce460aac25f151830de96ae15b8c162608e365ae8af22ce898e5afa27e8164e373298e368e1504f1fc8b161c8904e846824a0de87ee5a2826e38a85ce7c88e7245f839e441aa962ea517f38a85ce7c8913a09ba41aa64a11a08f8af62c5972e80389aa80e866211281421b88aba7c1859d413df0a5aba99aab0a11a7d4837a5b397c65b094267fe89aa5ae90665af47f317787f2881a1ea413917e46082a603fa139413dc4e23dc31e54747f371385de89b9c3623d9c52508854e0de82325ab856e093a11a5c38b0e1a0a1f23869c76459916a308904e5a889f22b98a7a28487f24295c775aa856e1a096ae87c916e44889363668d9633ea3e6263969d714c5de89b9c364bb81068779c1e04182a2098824a7a784160d0a8ed23dd68a177872209b8e2a0e388f616682267c88e2a1778b1644e8af6a44a119713c5de099904a03982660a682660ad830a48781b6034819e7df5c373d5a28d703c4faa805beb20da16d27ec34627f89fa320a0796f1c3b20078d5d6eac9fe27ea2bd653c91236b994d6e9cc0214283b96e0c3f693c5b7b2958e716c1ca5a0a85afb2f38e715b2cbae36d8c61581cbea27f89fa2eba2a9535cc7635545bb40385b94f5c326061951d135cac22a882ed0e0c0961358381120d3d61209b2211f9b39120c4921209c914f5db4a727847a74353cfa1a9cf54e3ccfe84b538b2d48b56354537b27da6d94d9c02a00d81b94d8ca7a80d535f2c0a21d3f4ca663be8921245cb1a29489162b44c6f1c2a7aa1c54be738a8e221c6433731b84ca0488be63f48335188c62296740cb01181f20324e3338c9ef54c9db366ff847272353234c89d5635f9d5d4c8cd6e35d9d514c7c2ce8a849a7269a15d4c6c23285053175ab943e32994314c4ca6eaa3490355289010d6c05a0d64f53016ab2507ec1fa3d4530f26ea1cd4c2ce3aac55203388aafd309cada3094bab28092012cfc0362cf406b2ea80694c0c49a7b452ff2b6a1c13f9cc763f952f796e80d14bbdbea03452eb01ca0e14b8c13e9f34c9704f8c951e9cafa1e952df8b280d14ace59203452ab13c9ec22d9a49949ecafaa34527798ba2f144ecab644e5273323a79949be296a3d526b3cca56548fc16e9ef52279daa75d480ca5a9934ebf2b8a1492cfc0327a2478b1a3a52101ac06a1e2494b52083220f3c1fe56342533b4a026094434b388a5da3d185da0d286da1b49262497a99a5d68b3e5d78c567329f96abbaaba34a83ae581974a5d4894a6809c4e73ba3420f39aa52cfc34a1b6925e49885da8a98df63d18e22abfa5da2c78b3e3bf8abe39f8e923fd9fe65d88e0e5d28bee2b78f2e805826a43291463af863e8f64b3f0d286da2cf8f2e5d851533659a8695b4b3f9768cf60d286da7d797421768c123d19762978967e6248caaa1791510d2cf46388aafea86a5da7d785da) (ReplayFast.packedGroup 6 0x1b3d1ca1b359273229f9a7f251b338f91b1639d8e632a8cae64658e76528cb264558df5fe877e5fd48f305c8d0223c58db32b9df55e1de1e809979154fd8de636aa6263951d3176826e38a953e8feab76474a0915dfd78633f8cfa5df57876498d0a5e165f3a6298c9760c6ae76065e7979975e33e9751979ccfe3429851978d7ae1a697d1974cf5a1d465c71239d6196fd51a1a2954196ec806741659fa5095961a29545964e4f2082658f6a69d061ff9d01961c0d20659f464bd65731ee88d1670c00e67065431a28676553621f2829d0185bcbc691d5f6b335a16e7da59c321ba21d5bfc9429504a3b24f8a39370caea5bf48c33cf8dc11e1ccd62304067019878521ecaba21e513b0a4913932fcb9232f53132969311650d9c265041530138151464c49e46452033d192012cfc01e2cf47cb3478d1234a80d22e343133c983111dac76a1f25a572daaad5694da566944f0b3888f09950cf32a9456ff3c796fd5c1c76e5c156c73cf96c5370dfbe37048c32aa88c17f8cf3e7f86523101aa95937cbaeac1487b2a98879931c2c296164c32c5910aa0b9f050b5c2d621ba01185ce10e4415e8f2719e8d7e7c85a85c51070999f9e44164b77f98f0d80bc7721dda1495b0d6c280b57335cca4f192cc86e936645f03489ae7ef4e0b3828c3e39a617324ea171858cc529174c9b80ea8ed2becafa326a3aa7e659af66ba96a3c799a9791cf3a3cd94ed713cd2a9604e9f3a7a1612ffdc4e7918bfe29c59afa5a99ad92be4ae3ce8f3666264af65f8f3266064a72559831920c92603462f3329a2f191fcf3261c647b332a5c57a9dea633848ef29e893a23b646b33e87cd892c0d28f44b0b2c2a249918c77e740645f04289d22134597180860a165631b3898e1e85f5c43585a09658658bf8c697c1582c5ce38aa972801454b1a28d0a152960a91f58bb62e98bd630d4f63cd94e962ecf1e3ca98b962fd8c23cd98bd681da069ce9c41910ce2aab7642f78f8599906c26a03682a186aeb5255f60032578cfa50ba001862c98e8485e3f29c9e3eaaf5f4f7d3a30d3ffe1aa862a0810d3d02640a8ffe308834d8f5d5f657795128f595d18cae32a28559c393199c18fece2a09b85ceadd8595670e4de3cd8f1e67063e3316a8158f5cc168cf63cb30588198eaccda92d62cb8b28d997c2c94e7c263a7117800e0db638b0269c357f7db8e7f79c918d4c5ce0348f3e3888b1e3148e6243a9fe227f853a89dc022098a275361cd867415fc335280d27f04d97365a1f98ccdfe687e631b16a96318beea065f04bb32c7a092a64a5a21bf8bb2801555785095558bcc96e36462e7352a9658b8e28206b803d7afc6f68ee48f3364911644690724519ebe23c62db042a7e98b2cc127b062bf1af874d8abc9ae9b562ab4359ed18a9c7d635862a301c84a58a5ce2291ba57d821ce1a82162939a789e589fce7a3878e0d721c2b23a386a672156cf35e9d0938bd6ce38b425333e825189be9da87e61eb1b2aae1873c5c23d1a8796f7cf5a6f76007173a005870c0762345e8b3869e89865caaa2b188c585bc9c6335a5b291c8dd5847c10a9795bdf8248c561769cca6f75f6b7da84ad797cf5a79743db0f683dd7c2c1728475bdf6f79f09857c86e0b5817ea4d4cc3330aaa56becbba6be614f96c9eb2a2b614b24c80d1421d08639e612f332843e12c61073888f0d83cc5d61d35e2fa888f69246ce9a0b38b221bda1a22469e2d7b0c10a83459a71419ec14b8d2e2188462ba7686295e4c6a6920559b56699a634097a5566ccfe5e449174b88ad1217c0b22948ad2245959901ac85e01a60e30f783d2832c0727b35c236b19c220f89db981ecf2a3cd988164ce96a64c56635988f1a595607306589ae083605b0a49fd511bdc9a702846e7416037174a205722e426722601b943a4ee0814fdb0248be28ea40530148fd97d1c7767d15fdb2a98aae0505cfb0fe8bf6a2843db70583da9479cfa0f09c597f1dc160f6dab60f69cf97efc7721dd89220345fb77389b361249cf57ecc13208353632b893615c5c3463468d5d3fbcfee5c5970225896ed7d1c7727d180d16cbdb2e7464d1b34c80d23465fab2c2a7a57dac20a2738dcd676da1a676847a67f5f4726b8925474d1d21665f0f01ca6f97c2e2e609b9f527adaae178ec26e78e838e7bde76e16782268305eef0d9a8c273b5ed33c8a40d7a2ce8e10b86a2405a2dd728c69a1ac95716fbc07294da35239e5b0f01c83f60d9437711684562d583753ebdbee780858e3eb9b0d6fbce2a39d5b0f38aa06e16757437059ca211c9b51552cc763679f0d11dd54a11d848e6fb44776c384766c8573f7a297421a6973d7a2c6a21ab97a978ace2a1675e230448c5e1095e172d58b5a8418461780c3fa7a55dff01c836577dc85a3af5def1758425778c9863665dcba2da34239e5dbf2d88b863835d9f01ea7422d69ec9761c986972427709d9fb1545ce223c054fb54594f9218c96e2185d6f81ca12d73ccf2e59e5cef)) (q (ReplayFast.packedGroup 6 0x644427b2c0a5c263a415b05689ee361415b7a689ee7408886741408b7ee9d1a9e0889aa1d889a74682ea09ea7e66ce808a3888d1e34a9d0a9e09a127439a1a05681d27459eb26e39d02047a4966a682e2a2daafa39e415b0ba8d2a3889d0e7428b926c989061fb9c528119b8e7ae8082047846a7408892056489b74682ea09ea7e6022a78242e83be74682ea09ea7e66ce808a3478d2a7439d0a2e48d669e0889a074a3e235b9e9a6e39d02047889201780520539a9a3e39b8243d9c462f88c19226dd1a0ba827a9f99b3a0228e2234a8d129e08c666c99b8e7149f9604792ea32e8ba1022e7e66ce8dd69e09d0e0228786264a21d1e1d98603bc8927ac9d01022e7e63239b3a7439d0a2e48dd6359a7826849a1a0ef808a2c0899226d8d622d48b6a2f68bfa30690f241080ee2298faa5c582c2322a06a1e1937903bdb3a7429d0e740a9b28f09a99022c3be7439d0a2e48dd635999862249d027a6a48a1fba816267808a6a680ee71180466e381d63f640cf643995d022cd660ef9d0a1fb8b4a43e8f862268c020fd83f20ee9a9a8a3a19202291320339bd164fe87a661488764f888692b68bf0f19a9932ec1d66a64ba37439d0a2e49d1a12a82ea6c987ee2e89d022f4a1e62bf8cb9a27c4f61409c466e3838b0258389a1bc1e66e344ab0cf834612a684f35280d20d184fe5b7680b3818e6d9f3cb1e2c08c96116845e23496e63a682c20038bd24de87b99f2df1678d672b2da8bfaae561a72f4a1a563acb022198d3e8a29fe627f98e99acc072a83a6ea39e644b2daab958f0c40a39d54af5389e4652b58eb63a8f012e5cb960e2639b4df994142ecd2e2c090ba3258c8a23450bb0cf8d2a0348d1e34b8b1e2c090b9887cc8e3588b528e9a7562cfcb3e8f0846584dcc8a593545f517945a3c69451811e6ea7145d1734a8e2234b8b1e2738132af0a1160738aa27c54d6f3238d6d735d47e3cd948563ac4fe49cc62249c427b746a7823158c3e9fa40ef323850270d98ea358827a03b8b222fea72a8795933640877e64c58eb140a045633d2ea39a46df2c886dd4b8e6b24ef93ba3c792e10c6e1360c6567359583225425667ade94b128acb8228a52e39ac934542ec3621f29fe627fab8249c491b811891a2734d6f0348b1e0cf89ce9218132845abc20d88aa2073a02a7c54d0f007845d32ecd2a0348d1e34b8b1e1f29fe638b89fe32e4cbf4c288d5162cd2a0348d1e3448b1e1f2a02a7f989fe1624cbb4b89271319c0d20cfa4868e68907071a1a227346c71b1a7e51d9c5121d646c713f87590cec41a300aa250bac2ea97782ea2419d1a9f2a8764df8b0221f9d0e7448d6e0cf93c66508ece87e8e22a6d8e963a4833aa1b904e39a433b3198d6e0ef8eca7428b922f78c1a34390f212f90ba32fa44a11aa9da724842e63a8f3663342eb746a7ca2419f7a7439d1235ba84e5999d0a59c87621709eb274087669f3a21e87e86c62aa8ace3a4853e0ba904e735a8c2745833a377846a3ab8cb9887cd6ea028f1a8879989a02e21e66367cf7ac9d0265fa21f2249b3959cd37ea135667a139d1235b8bba4df9666398a7567459e867ac9bd23aba21e66c56671d8a84d596d65a5998f3659c53c74d393c63cd93b19dad1261664b9f224888e740a76a74149079f28dc6a1e8dc6315a7ca3739d0e7448c667468d6e9da9d022418bba398a7567459bd26ce8eae2e74907ab087623738dc69da9d026849d0e0cf9b3a9f98892661aaba87eaa922de87768528aaa24180d1661d986a02415f1038761055c082234400705580060575ec704c81be9f39ec5a24e89287e54f353c94ee3c694e1a24cace8c568878849941a1bcbba2c0a5c20cfa1fa8cc8c36a1b687b315a8777ac964da1bcb022b1a86d59dd67259d9665a1ac6fe965685f303a2b5a13d942a0ed2b687e68239d5a78d640d90e64059876618f363ca9991a02d91a6478f1a644430704c84fa0c167eb9d582e12e7c8920178a0a2e767e712c848215b49072c684fa2418622a8a67df44d81159f3c0aa06f64fb93e978959dcf1a59d66d72fda6d564fd4ae64589722d1993d9f2e78274667bf13b87599e9c3fe1d8614b1dca1491edc7ee1ed679b2219d019e2c1d206e678312284ba15b413b04ea3159c9c46a3f956f3026a725291ca465bc435314299f1052c3523e3404f013814a054676b20c9e99532da86903518746194c99d7c46a32247832f18c821268ced056c05e05687819d6c07a0b8672708081159b8caa6a1d64972e4889292566db11a8ce99b5ce56a9f65bf59f868696f66b7a3082e19a7cc224d86503adda42d76ecb569d554a7a8e9db9324cc92a8a416f05ba5020598172529416f4f995c205b95519a2cc829cb9f2e119667f0ac90b199acaeaa52664f56f8ca6572660337da7dd56cd5b282595a17cacb5a7ca60272168cfa250a02597ece8e7ea91665e465cf9308599809cb0e42a9076459aae623a57175c58c8e04ea5cd7f2e89e7a95f9b77f836601e82a5) (ReplayFast.packedGroup 6 0x3598b9b6ce990e7119c022e69d09644c2ea740545b02282223208cee2efa226500c15e4a0d90e7ee8885348dff2a69488b500941a3ca940d057c222022888a34899420579bf1348c08a3159bf10cbcf1661d405b7009b826e39d02016832e8d99afd222c88a4a082e20a48761222d9424a0808a0888c820d18db630a89fa6869d06348945a3359bf66619d022229b39516c08a3208bae33b8db67ef8346083a316026a0ed348cc520338bae36d9fbe7fc8c569f7913601b8d22335998625a896264f9665348cdb67ef8bae33b8b023485283516928217584154a0d2825958d85516d9424a0d6560228c5636d9a720858edd132d9ae3c89911088dfba460822213299428d08bfb3888bda102a2112f6c0727fd44cb460822201c833e1328e222fea45eaae8bda1029ff52fece222a4a99e43d44cb46082220229c3613282028d08dd1132c09a4b880720cf82260cc84ca133e31a88c44cb01c809a089840a2fe433301c8bc60cf836e8c69ff5089cc563148115088c08a46082222f1994287e8ace388a31695f4223a0e82e21339c364b891820229bc623d9bd2516835e10885ca0cf83321328786062a8ee064822208987124a0862d133c51a13387850ccc33213287850ccdc36022945a460833e4b8a31a6f188f66f4835e33584221728dd22f184be1468332277a9de24381b6069803e0888c0e1c482267904333022945a460833e4b8a31a6f188f66f48d660cc5c3754d851e1e1545b022945a4605bd32f18886a08a1f96f1c08a4608bc60cf8c5636d8c5230a9fbe8cc80ce9088cd67a6a58d23dc8f67115b83740888a7415b277448d767425af3460808a6b0cbc69fa5a736a69b3a07c9d054ade4220224cc7331a02a4ad8efd516cbc644082e13f4c9223f487de8ad545380aa85d513d44e5148f365165a67175841966bd4f63cb9911658e97e538593f53a8f1e53959172efaaa1644d4ea5388f1653944cb7119c921329d11643dc469149d09595d65671159033cc94e563ad4aa3cb94b143ed0fa67b57a77429ce20f99a995c5dc026a683e274248d723586ba90f44031008761014da9a6e39d020149d0959bd66e6a650fb93a80ba43e56c393a99ee007a9be65050434109f39343cb522d58d0e0ec567782491ca0ee406b700806a740461b186aa49596d65a6a6566fa1b9d0559ac7ee27b566301ca6e9596c1ee6ce4e47391a0a69f75657a2f9c014ebccaa5974c673199af20789a650d9c36a0d98b568c750e32aa90e14d0caae88e50f72c78072811a7dd361d0f659d4d7f3618d7d43cd0f2596517f2139f768a950fb02dab0d43de9ae73c966d43cd0f23cc8f3a59a50f35958f2e59750ef2c0a83d410cc0285d90420ec42771b4827542edf5e430a8f63009bc5410c01e7c08d5d3f6e04a8454c4b3889b1232383462fa8c4a63a8d55246ce222464fcba4c986d3e3cb821dd9fc28524f877cf8e0d375e42a4744dab1b79f19361cd863cc8f3a4ed4d874d08f2e4d44d7f4f093ae3cd934935bc0ae70d4d37aa48885033c0ce6404a472008a452f6c33e2f64d1f3479da62019ab9347c7fa1ff9ac132ecb2a503488722196623cd8f1e59b4c6707681ee69c4c1b0eb83aa2d4800a0db4bfb39ea3560b84bdf4ada7a92f6ce2287e8e7a8638c0e45f4ba343083aa0eb8446a6d8b5291341532f781512e6cbe22e68c1a3f2a4912e7cda2324a1f92d2d37a3834b3f0ea83ae007a54d246cefea6da9d9229cda289b489b73283b9033d90e0338f1e65841532e683e29528151221d66a59e8f2a597478793ea4fe5e68f2a5e944cf1e184ce71884c272d478772b9d9a1329c5d1b1ca922c7a5969ce44cf13684ce70f44ab24c884a27742eb64c877e66b415b81e987103bc4fe5b0408b03b808a74686c60ba40ef056808a74682ea9e09d0e12a87867428d7e6508e223508d4a34e88866cea7e603b84fe2c08f0286999f1221dd0a7438b9235f88850ccc3be74287ee2d28e7643b83f21028fce71183326a64787056808a74682ea9e08bba650a84e9f9415b7ee808a0ba9d1a34ba782743815a2269b3aa1d8785226dd0e7428b92359888712f83bea27a7e509ec0526a6415b9e09d0e36a8c5664f9d067aca799022dfba0229d1a0baa7827439942388815a09e9d0a35f9b3a9f98c8e03b8e6aa2d8b3e7ae40ef03b888509edd1a0baa78202299423888279223cd368a2a07e4f1415b74682ea9e0808a6508e2274384aa0ef9b3a9f98c8e09e9d0a35f8b924f1815a21f8b0222381d2a0fa7ce792846a2f6800630690f63e3488f7428c8e6ce83be3889a1a22387ee2d28e7639a90fa4ba8bce3e19a9a63aa7523199b8d223cb02a458faa3228e6a2888b3d056dd0a2e48d7e0ef815a0748886224888e7409d067a6a48a1fba1526a69e520118fda711488792b9915056dd0a35f8e2205694ae1fb8b4a39d8e6a43e92ea2f38f866a6a1c69d481f202091a26e3891a741427b9f99b3a7439a1a12a8bea2ee9e4a09e8b9e92b99166468f2e))))) (q (q (ReplayFast.packedGroup 6 0x223856e01a8332016808a1d983f6101a35a3748c8227188f76458ced1d9c08a0cc8d660ef81d2082a2ee1d9488f0cc9f460168342022888e10188bf8c68e75223c3320228cd635983be074820a1d9cdb627484267a6805101ac33201a80890ccc05a04b833280ba39a016834202284d62fda211135d9168cc43338e6805a022812e0cc440b0fc91810d4c4f646043333008c76645a4760738d5626588660828926101a18d073cc020d08d4a0d4415f299a46d04bc3fe081405b04b8332057805a34a8d2e073840a460a38a022815e016840a4608d9e64383323698222a6784d5102c1ce04b805a0cc808a0578da64b78c760cf8bc61f2a02a27f90f6022815e01683320cf8da64b78bc6073840a31da02a3678e75135c332057805a34b812e4fc8d2a502940e0228da6135a43278ba3724f644d7335940674141cf022815e0168d9e23d8da669c812e7418cba016a99e0cc412f1358332057805a34a8d2e04b809a1d981ce4604767135876683280891d9c332057805a34a8d2e0228d9e04b8766107918203781cf2738132af081cd1d9c4d6102815e022805a367a2160cc44d7016808a0578da6085412f016808a057806b369820d016c766057808a0169ee631d8bea2eb9fba13580ca35f833222f806a35589122238b8204b96dd22fc22220f8c65135c4d61d9dfba016928243c44d7057808a0169ee631d9efa26e8bea0cc84d6355a0e620e9fd1135cbae01aa84e082a3424604307047804d04bc06a3888c762fa9ee65818d56247a0be04b88460c191820a3a6b1032d4ae63a9e46640405b0cc9fba388815e022805a135806a0328d8a1d994ae69c8e761029182273813249c476713580ca362805a0578766460a48611a8b991d9c4d60329fba022815e0cc805a01a8c762f18ce2337835e1d98d564b891bd1d9ce2235f8d3e2238866854993e4d740cb022815e0cc805a01a9fba3888d7e2c78c762eb8bea5818c5e3559eae2238b825b7876603291820c18a71032c766057808a3f9846a31d9efa21f9fba31784d635f83be4c084121039a7203294ad1d9c3320228bae7ee8d7e0578bea31d805a01a8d562238b827be8c4a104a79101acd4a01a44d701683327ee8e22022815e31d8912034806a3558b522faa71633888ba22d84d627a89063bd9181135ce2235f8b1e080841e0d784d69f282ed01acd4214485021d99181016c332388808a0578c76016a46e338405b01a82220cc9fba3888d7e0ef808a0578c7611a94f252b8d8a9378bea7be8f025e08d5654d8866126805a22f8d853c0c08a0578c7601a9fba08894f252b8d8a7be833252a8bae35f8c5e9378e223c0a84e460840e0d7a80a380904a0a9826a0d59f7d53cc06a0834f032eb8412a13918101ac08a0578c7601a8ce2177991501ac08a0cc9fba8a588b622a88ba21f8e220ef815e31d846a33694f25e095361268d863c08d569ca8a0601a4f0335f8d3e2234d8727f8e923618f0153cc4e60cc8e220578d4aabc89e903bcd4a034834603b5273868a7753bde212102aa35312cc4a460405b0169b39032c332388815e022a4dea029c467249a9a6ce9d063ea8122011809296380c9361cb1e3bd9271346cbc633747873888e691d9cc760cf8bc667c43330cc937e64444cb13294f10ccc08a6588bc61e1808a057833234699121d988f636159636448d1a0cc815e022876666b545b76c9abe2009da11d9c7665524d1b0cc8d1a3614d8b7418d8a74252835168089346c08a4a08bc66588d194a0d9624a059af6438d85658c332022815e31d8bae2fa9ee63539e3233759130cc9941516dac264352e31028215088c2226ce43334288331346d90e23d878701c9ec9133d63a58f8f1a58c4333022815e3698d9e13387863348cd64b89986346945a0cf83328c6840a7e5a48e6334d1b33599863698d9e31d88f645f88861079e9a63347871e1808a057a48664444cf022815e3678d32034996234699ae0cf84ce0cc59af1e1815e1409181346c08a6588cd66618cd20578d320348da636788f6221841e0d7a402346a31a64f87be63359630578786140808a644d9127c39181644c15e0228da669c821665858cf6e09b391e1c08a0578da63678c7652a945a0cf8bc666b849a33595366619ff21e18d1a64fa1e66449f96633885166bc08a5169f0e057808a5168c762f18cee319a2ee658dcd6599545b022815e3678d22516591364480cd64fce0639a54eb0ada3fd52ac7721dda481516c15e0228d9e6438885500c00ea6a415fa0e815d2e7cb9e13eaa91333cdb608342cf7e4a2d69c842236e381de741415f022822205782ce4c0415f333815e6999401333c2ce650461f658a97e52a8f2653a42cf02282220578cce0b38dd227187810b3c15e37482220228cce1268bc63208cee26488ba1268bc6a6a9102002800e7e4a72218781be0b382f1187c52618782f1333c15e3338d231778419333c08a516815e3748992034990e333822232083463488885516d45a11a815e) (ReplayFast.packedGroup 6 0x289675023c3fe0fd8406824833901acb5223d4053319814e023805a022806a011805202d8da2054944e7f78bde43041530d0a02eaaea5d902dcc6680b83423b7945e7f78c822e69a1a5c58bf62eba4ea67b89fa38c80b678f408f053a02e014804601a805a022808e22390ba87e9fde0b39b263199455053c05a0118052944808a0538d9e824414f01180520168c020ec802a944808a31d83423558d52023833249b4053014a02e319804601a805a0d0808a0538e2287ea9b62b18c7a3a48eca4df80ca5138dd27f788a61198cd2335a17e0038c0a12a87be1e18a229e3414f0148c660ef804601a808a132945e3598c567f7814e9c09f923259a1a6849b8e7449d0a054800e1389d0273f8bc24688621053cc661328c5611a849a6e39a9a6ce9d0a0c19c01014cc66011806a016808a31d937e0328d66367814e073856e32fa35a2f18c8a33b887e01441cf319806a4df80ca0538e220228da652a8d9e0168c0231d83423348cd685f8e2e64f81ce10985ca6e9800a02ea64616241cf022806a0328cd652a805a0d083f287983527429d0288394de52e8f36528414f0228da63678c76011917e0339a9a96e9d09014da9a74283be2919d01011c046016805205381ce686835f028a0920ed8b52732a06aa7289050d4d9167fc9f95073c05a0118052053835207399410d4c352aa48e2213b8bda4604353028a09268241cf016814e0288052011a2ea0ed8c062f68919053c3520538052011805a073971646084ee34d41cf011805205381ce0d48dd201a805a0228bc60d7a822a58435f319888a5e9a4222f1a756335849a7ac852215f94ea7b882f22a984a90d4c052073a772011806a0228c663b79ac25c541cf0238c6605380466c9805201a941217697a5053c052011806a01683420228c76300814e3698d2e52a966e073888a5c58bc69d58b8e7fc993e0d48cd62c09e7a9e74353661a1e663341cf016808a8ba83b60029ece5c58edd053c05a13d808a31d806a31991822f181ce1324053022805a0d08052053835280b83fe64583f64608c827fca2310d4c3f60d4414f01680520ff808a0e58342053835e80b84d6650435f64586c5053c05a9e98053016806a15d937e0e38c66014aa921004053319808a016834201183960538576374a02e359937e0e383be13b91822f183f28cc8e7a53a835e8d580520bc88b628692250d7c05a0fc8d660ef83420228cd68c6835e7e5a7c20144577053937e016838e01a808a3698d2e142966e100d66662e9cfe1a098c1053d37e023c06a31980c9011c08a1878d9e80b8bae0168bf601a834201180a29478226173a00601c918232084ee2e38de69104047187808a36d966e367a02e01683421d4aaba31480ce1008bae12f85766e39d126a6a58e7419b3a04788e2023804679e81764608f923208f8a33b887e0534577022861e36d805a0d08d9e80baaba1d48c5203384022fd8cd685fa31a27f891e6868a9239885761608df27c18ac69f44a93a02a7f2963491f033a52a002a2869634753100805a022a2ea94a800a2eb891e0db9a124609a1a13ba6d61d4491f100861e01683420228d9e80ba2ea94a800a2fda17e27f891e4609a1a13ba6d6974491f7b38089221d186538461f022805a2fd8bae0d0861e221a02e8cc9941187c05a0d0808a2eb8bf6100a2ea94a802a187a332947806a223cc66132461f94a802a2fd8bae0d08c76581a4be7fcaa7d100cc56100888e80b805a101808a2eb8bf601a83428cc8c66187488f100805a02288872eb86c731d891d100c402016433317099150b3c3422fd8bae3118c6101ac6c60cc806a016808a0b38a9237489c6221888e2e891824c28b3d2e8cbc63068cee31ea7a90b3c6c60cca02e01a805a0d0808a221a7b622382ce38b84ee460836e00280720eda2ee23dcb6633b42cf2d48bc60ed918200782cd223c6c60cc805a0228cd280b83423318887223806a02288f62e88bfa221a4223124ba323d888e1b1806a02288863338ba2312db1a5c54ba3022805a01a833280b86c633383428c68bda08148f71b1833201a808a2e88bfa37489c64ad918232088f52fec6c633380892e8c6c60cca02e0168342022a31a39d808a1b1888e335998636d820a6fd98cd2a4cbf636da591246e7be46046c70cc806a016888e2a497827f78c4a1b1891a2fe857e2e84bfb01696c2a214a930cc806a0168c4aaa484ee4608cbaa1a8a922c7a6d62fe820532ec08a01683322238c4aaa484ee460a02e01a834243c84d63888bf62f697a5312c88e6504907028ab29223c88e1d8806a24180592e6cc821268bc68e94907170a019223c05a9ef806a6bc47676b091810ccc06a016808a3008332369820a93c84f683291810ccc05a01a87660228c764608bc60cc888e241891f0739941241cc02355a4f2a4b488f1d9a16e460476730084f64104333016806a0228c761d68c0243f850a7b6427b8f682e9054c27a6e3412f76a9c1a76981526ae406b01a812e016406b)) (q (ReplayFast.packedGroup 5 0x18f873e409aa320b3870e943865a521a8c25da9a7a33f960d0b3e21a06d939509edc7608f824a099a1e284693c28b8817a886999e53b97a23429769054cf56a668f1261e98827c8a11a24d863e09e82c219696ae05485a60a98232093959207e9ffa85689aa0b398b662b98aa63698b1054c30684689362bd82ea1cf9ffa85689aa84481510c1c6821a395a1054d02a0548cfa65e995a83a99950bae11a0ba93ee56886821cf902640a9f8a50b906a7e195e22a18a8e263a7b257742eb8468af61a3873e409902a7e282ea3868bca0c794daa0b899a53394be844a0ea51e427b7c8959209e81f90bac31e525427b8469ffa85689aa09e82cf6159842a98982909ed88e62c98ae5e198a907ec31e52141cf257aa31054d02640c90727e29122999997a65598ae1f1831104bccae04b414f294a12104bde1e44aa611048c97632b8b31033c1fa6a981f669840b72ba9835023cae68ca408b07c9aed013c12201340870219b2a0799ae9021c1d607c9b89016d3f25048cfe50640537468047016804602b8052021a50e93aa091021c05a011805202284f21d94053016804602380860ff80ae014814d021c08e3158052016937e02d83f21728152016804614c8dd202b83ba3018c0a2db8b52359834202291822e78d6e86ea4a2264899e11a99860219e920b84087033918204c812e0ba89f636aa6820214153022805a01180520238c5602d83f2172853237480ae0ee8b6e2d98b524df8d660d089c62748cee460846a2e79986054a3da9fc4153033827a04b414f786889902dc08e31580b64df965a1cea21259940cb347945902dc08a01680460238c56645805202b834202d8dd291789c60328cee2d99e1a0ee40cb31588bd02dc05a011814e022408f014805a01180b60fd83fe1d899420238e2287ea9b6324918102dc052016804602b808a02d85d617285320ee8b523019942a24a57d02dc0b61d8965a03240b7022805201181527c980b67c09e6646041531d8805a0fe80b646f808a01680460d0814e6c993c6135414f8a7821502dc7626504053011805a13c814e016804613c840a01680461438506aa4805202d965a1c99665014c05a014804502dc05a01184f202d814f0fd918102dc05a0118506143aa92014819a03480ae0d0814e02d84266508dd227189d26619e9a1c99d028f69931053c05a01184f210240b70e384f273e9181014c5061d64047016805201180b6028a4ea824a4ed02dc05a01180520ff8406) (ReplayFast.packedGroup 2 0x2cfa00958d09ec33e11d41538468af6a668f563c481520999c76875a102878824a08f8e66a7b994e09e99ca4f4a2e205ea21a566976a53d427ba668af6840a9ee71d823e0928266412a1e287582b67c8a11a24d827a0b3a1fe985a60e0d0833e484959a6a042cf05886661698722))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616028681),(1,18427031855117),(4,7048439057683078),(17,17622300164668),(19,1893062915775273481),(20,34418554940),(21,26349742085),(22,2347066086648360751120),(25,8055498508821),(26,31870261420),(33,7330050775458313),(34,9769041796105),(35,1182883855357919393812),(45,14595942300244),(50,4186672297880359484),(51,54595601),(52,105667),(53,7895474917122637),(59,9024754859204267),(61,6837403560780425),(72,8317820650936849),(75,2310319200393269805),(78,27564005003),(82,18491455326733),(83,16383610035917),(84,9057870911961153),(85,8318657665518213),(86,17484845742145),(87,34421983943),(91,3717733470827479055),(94,14388451425937),(97,81505),(113,14179607584911),(114,211743),(115,7444458926604296718),(126,19359891999),(127,159),(136,14318921349137),(137,8495464674823300),(138,31590016667),(139,1172956300338697876497),(148,605636479972145130381838),(156,7507628783387807),(157,4620671320913173672),(158,31720031789),(159,34288006815),(179,16513918623809),(180,6838640511356036),(181,566865534806482019595142283),(184,96404),(189,55933061),(191,7444458926604590623),(192,10066995192540174),(194,21381065870),(195,15485415490092),(197,49888910),(198,1792762621682010100868),(203,8952241020265056),(205,2001149307240847881),(210,66945582),(211,1516951212477033905671188),(213,27971127435),(214,7495393221130),(215,4620181424859860617),(217,11980319314085),(218,30646816933),(219,15691170269828),(220,31316855445),(221,12805221734053),(222,30244114476),(224,10348541979414031),(225,10351222040580135),(226,2021313870263504399),(230,8668436978553479),(231,595737704638642486757102212),(233,586198478063903916389377156),(234,12530342776454),(235,15829952975015),(236,15828877659782),(237,15829951401606),(238,15829952974470),(243,62971934),(244,15967658250281),(246,4618172472159698985),(247,15967658264617),(250,55624285),(251,17555863728303),(268,21043474884114),(275,4511881036793994906),(277,12805221734026),(278,16105367754923),(279,16103756617354),(280,16105367230090),(281,16105367754378),(283,7331291516149805),(285,31720032301),(288,31724753965),(290,31724750893),(305,4477020377225745),(307,17484855968296),(311,20218434833935),(313,44376718),(332,32125832847),(333,8562884265209494),(334,25012299410),(335,32529542323),(336,32528492178),(337,12530340101691),(338,3529349439518312521230),(343,13414058936556606),(344,5985183859569875473),(345,16243346167873),(346,15972897474601),(347,45154860),(353,7825386569814183),(355,13081444705446),(356,8811239547181722),(357,4438204754943628950),(366,53569679912),(388,1182753896725522791618731),(390,13150297347730),(393,13081982624938),(394,2051559161377206654618),(395,615316682265679036411360399),(404,13288006049453),(435,4620144036368175271),(439,2272739524612303164548),(441,49114783),(446,23102511121),(448,24607800977),(449,34271477393),(457,25550745665),(458,8952115813512346),(474,539329260602073164825610),(480,31863166629),(482,6768205724679711),(484,32397163704),(489,60140237),(490,28642191493),(491,15696548434117),(492,14595962014340),(493,15695472822345),(494,15696547383940),(495,15696548432516),(498,8988677405264034),(499,3876132708717076),(506,15833181032070),(508,55407795),(517,1551209557895528753433608),(523,4439755275991609494),(528,66946719),(535,2309849959943228694671),(536,310085905325220370201214007),(540,2226568868008444118170),(541,14252220426886),(542,4313266564174263434),(544,1951464305409727229342733),(545,2217651776130050466320),(549,13449174318350895),(552,16524537594557),(553,4620674626693453995),(555,4511953607518947994),(560,8988608282337442),(562,31730014916),(565,8422353469003431),(570,11759150178276422),(571,2996110820121608),(572,310076349821541448399478303),(574,11759772680074766),(576,6768205737049151),(577,4006597924818603657),(581,2309849960703451027098),(584,16383207118022),(585,14321487285390),(586,16383207117966),(587,17626462253231),(588,16383071587470),(594,32250060897),(596,44379281),(610,31998188233),(617,63292111),(623,63292109),(626,52777622),(627,32126883471),(638,16317849118379),(643,610339731838715503605279),(644,11969020535539732),(645,11970670340647444),(649,32805067465),(650,8635868781840020),(651,32805067412),(654,2310319823034555981),(655,22349551512068),(659,12666706874892),(674,34423820487),(678,295536007888346133676176406),(702,158760206584345153006637188467362),(706,7444245411029359130),(715,12393708111573072),(717,34418827469),(718,59095248),(720,34423030417),(721,67224272),(722,4512236459305571482),(723,3728498226572526126114),(741,2021311739959725574),(745,8177090298945577),(746,14524822417062),(748,34426678959),(761,16999530716318),(763,16042700678294),(767,161289310783706518305835993085078),(775,1035020965675075127821),(776,213845),(777,4511584128113225),(779,4367979984651125922),(784,27835835019),(787,17004499404969),(794,1000368409112365894398933018),(795,2365695228162574212254),(801,8425243860378778),(802,51730597),(805,27291900075),(806,3500961728144151684),(808,3507191623459914697308),(813,1173569987810915810359),(816,4367980190407951522),(826,32274487468),(828,1182882868545022357039),(835,8069201527656615),(837,1182384384255813952801924),(838,16524545464485),(840,31182900388),(841,3357093515296004127),(854,17487022103726),(855,16448965138058),(869,34426707127),(872,34288819387),(880,2292234433139606076),(885,67207863),(896,16040144767620),(898,17625266899669),(907,4620674625356528802),(909,1182847403522725806651),(913,1159132840584402526343812),(929,3501595530026361994),(935,300138674135202012910626620570),(942,13378874294458428),(943,1948551218563944980),(948,13449243308649582),(949,13449243308649534),(950,13449243308645438),(952,13449173917031486),(956,16313948932745),(958,31730015949),(959,17626477227246),(961,2309826278947338313),(962,4600510676511841954),(963,17557085609150),(978,34288812689),(980,14639439373),(984,4349824847988490924),(986,17548748608671),(987,3500820990655270020),(988,8460704588861608),(989,207637),(990,219983),(991,4331879097008464015),(993,16868812359828),(995,8987709141763214),(997,207631),(998,32538457267),(1000,201493),(1001,8952249477036640),(1002,28506688165),(1003,4618383855691061413),(1004,576997368096435623181838),(1007,219935),(1008,221983),(1009,15972892756009),(1010,17487018132080),(1011,199463),(1012,620176422372982130066685602),(1014,25550747314),(1015,8495473414709892),(1016,211759),(1017,32140284588),(1019,4042487292436193836),(1021,4331810448400815276),(1022,199475),(1023,307601746413459170436347400),(1024,215863),(1027,204601),(1028,211771),(1029,6903811391202546714),(1031,1182846133996286138906),(1032,27971632785),(1038,222017),(1039,33603810979),(1041,1903695637205147229228),(1042,44379272),(1043,16868810248357),(1044,8670639495410325),(1046,7497091443880921096),(1047,215881),(1048,7732335187937758230),(1049,2292234433945442889),(1050,213837),(1051,12804953034917),(1052,211791),(1054,28329629755984),(1055,217935),(1056,2255782325351905339),(1057,2365641293271224905890),(1059,174921),(1060,215893),(1061,17549555490466),(1062,219989),(1063,14595962014357),(1064,63275708),(1065,7588219999861902358),(1066,7516303143849202714),(1067,7444245549811274778),(1068,310076349532959159538972186),(1069,12806291751487),(1071,12530075127439),(1072,6556823552086183),(1077,220001),(1078,4241138670512977038),(1080,33750622413),(1081,27295045803),(1082,8988677403673762),(1083,31729752721),(1086,8213242651955367),(1087,16449638322343),(1088,30646815381),(1089,6836922119955601),(1090,59087561),(1091,1016519721563463126084),(1092,2255783218302982729),(1096,217969),(1097,6838365632402564),(1099,2273100234592026713255),(1100,32936921749),(1101,16934842733191),(1102,16929593830025),(1103,29583807109),(1105,213885),(1106,32810037431),(1108,2309826416386288208),(1110,1182883853432964804127),(1111,605636479971047367548990),(1112,13449174318341663),(1118,64345812),(1121,2217327442460668109328),(1124,16868134976171),(1125,9023993152602197),(1127,32122162831),(1128,30659676804),(1129,25953136815),(1130,161254420701863689530069641368134),(1131,27028450961),(1132,8140671397224086),(1138,34420388007),(1140,34415411895),(1152,66964161),(1154,4040372167331069992),(1155,29979920429),(1157,3482842190580051500),(1158,6696446465957417),(1167,2309826275586629137),(1168,53835935),(1169,9018623882190377),(1172,16520106039405),(1178,6633704478086300205),(1181,12667781990545),(1182,1968278032948069999754),(1192,2310319202811289102),(1193,9912952078864),(1194,11842745355919),(1196,34288797329),(1198,605636028695670863459895),(1203,8988814843937954),(1205,17476658461281),(1210,32931924617),(1211,17487018428049),(1213,17487010552974),(1214,54345361),(1215,30115936845),(1216,32274470565),(1219,27567399557),(1220,8107686178672279),(1221,4330645093287745552),(1222,5251280575699529),(1223,17548748612767),(1224,16386971730545),(1225,12667243753517),(1232,31730014875),(1239,7473408101683332),(1240,23380213668425),(1241,13423693340815),(1242,26223145105),(1245,50690177),(1246,17209721459866),(1247,34410428585),(1250,17487022115502),(1251,3396511229592147877393),(1252,16524535235103),(1254,66971841),(1257,13079560617005),(1258,13285579874358),(1259,3464683268278868520),(1267,16242537164845),(1269,23110910508),(1280,31854512779),(1294,9024747194634407),(1296,3516415065864699682381),(1297,4581718845940848671),(1300,620176422481914388625837218),(1318,4582214040905596432),(1319,615297792763613276417637526),(1321,2365369490963500667452),(1330,12991844585877581),(1332,30106263617),(1333,8460705126259886),(1338,17480567057563),(1342,4582213494395928104),(1349,34426713278),(1359,255509836018345198077396676127),(1362,17486887375534),(1365,484393479215914556012903444),(1385,8949636802314815),(1388,3526685210631898724382),(1409,16455825729186),(1410,16799952636087),(1412,3500680253165605508),(1427,31729223868),(1429,6626091433228329),(1432,32927468169),(1434,8459670569164873),(1436,4041992231660310545),(1441,3356812040319299116),(1453,34426684087),(1454,2364612604068494342203),(1457,8988608271315106),(1458,8354738748100776),(1459,8175708781978172),(1463,4620674075600714914),(1465,8318657665536657),(1468,7367300248048260),(1470,49110687),(1471,2255781086921776654),(1473,7085621265375882),(1475,31993716387),(1480,12048903512712),(1481,11839102801951),(1482,9023792647084717),(1483,31859231381),(1484,460271872022596196981351561),(1486,8953355317907118),(1487,12806295977535),(1488,17615046115373),(1499,19094577678),(1500,4041640791935057439),(1503,4330716840452742720),(1508,6886012572810376735),(1509,17625264539859),(1511,2346778138157082770975),(1532,17480550775393),(1570,4583551327031819807),(1572,13378666520409645),(1583,7893828866441785),(1591,7191381593590336),(1592,6908792741859896),(1593,8458293872984109),(1595,49371811),(1597,115359),(1599,3826102565609973824),(1601,96277),(1605,34421983928),(1609,29583825061),(1616,17487018164353),(1619,17693038444175),(1641,15831159361167),(1648,7755158359740555),(1652,15349182435369),(1654,29979923501),(1659,16036111405223),(1661,15349182973993),(1664,7331016101371945),(1665,4005682923912065062),(1674,15972892217385),(1684,2364612392687115467814),(1685,16936051241127),(1692,14318919776273),(1694,15965241806889),(1697,189281),(1699,52242568),(1700,1921998196476869644842),(1708,31711090705),(1718,2365369278208000687145),(1721,25949978257),(1726,33077686437),(1729,55406728),(1730,16243074091053),(1731,23129311881),(1732,32275021486),(1733,5444222898795205134),(1734,49377929),(1739,17617462034477),(1750,109252),(1757,9021511193108497),(1758,32810051256),(1770,8636626584839842),(1776,1126065607756308750810641),(1779,55935647),(1781,8313688345028621),(1783,32397161655),(1786,14596634151561),(1787,17616927279753),(1789,31326309001),(1795,13150429730447),(1799,16937800528041),(1800,2365369207839256508457),(1808,6888057053357604392),(1811,34291180239),(1812,34289607369),(1824,17617198869683),(1825,984165112332262958710294),(1826,12254926890029),(1832,12803062398519),(1836,2245610051154164144804),(1838,12667513556113),(1842,34423033528),(1844,1959109163982594338961),(1850,48304263),(1851,24734933637),(1883,6904026833889040913),(1888,2198591763154854768175),(1889,6867997210084159505),(1895,12805891771029),(1902,31585290901),(1903,64333987),(1906,9019866230368905),(1912,6633810030940439057),(1915,15968867010696),(1917,1948551218833166868),(1919,23129574025),(1920,31317905061),(1921,32528492181),(1922,22280833894933),(1923,31586339477),(1924,49888918),(1925,15761771681963),(1928,27026084516),(1929,2310120247737570400922),(1930,13081444699286),(1932,27836912270),(1933,13353362459780),(1934,6697837263675049),(1936,1088250721305268557792410),(1938,8460704180427947),(1939,595927024403319833947885718),(1940,16524806543015),(1941,41757838),(1942,63292124),(1943,32397160111),(1944,30256763537),(1946,8950049647425088),(1947,8811378329081483),(1948,13449243306257967),(1949,33080836777),(1950,26486067365),(1951,32932193938),(1952,8390129542029886),(1953,64072340),(1954,1182881564452284291610),(1955,8495681051632267),(1957,31317905573),(1958,27432946341),(1959,30646815364),(1960,8811376984816277),(1961,2217886738614036551834),(1962,2217886738614036568218),(1963,32130567823),(1964,51728549),(1965,32932193941),(1966,32928518309),(1967,34274623118),(1968,31192879761),(1969,2272956120432723435663),(1970,30645766788),(1971,31853726340),(1972,12393641540890701),(1973,25547325073),(1975,16524814698668),(1976,26757124263),(1978,2273369605663295614101),(1979,12667513293457),(1980,7085755747341444),(1981,3429292679002672278),(1982,16524545479372),(1983,55933082),(1984,34426681015),(1986,11759356200902175),(1988,25012299413),(1989,16934842736263),(1991,34289602744),(1992,93832),(1993,3321064861379665544),(1994,32677943980),(1995,4511425704497862283),(1996,16868142848172),(1997,16524545476653),(1998,8953355323399339),(1999,55937172),(2000,30248099487),(2002,2292234641039718455),(2003,1182881740580977405481),(2004,93844),(2005,3811562971044052508237),(2006,48316052),(2007,66945723),(2008,196477),(2009,50675348),(2010,1211152478660457082996881),(2011,1876493624525727752),(2012,115393),(2014,131297),(2015,13353360888966),(2016,13449243308617247),(2018,211839),(2019,31186834083),(2020,16309915047562),(2021,17625266885304),(2022,24741236901),(2023,22962928652814),(2024,57768095),(2025,6836921582293638),(2026,14680278366460442),(2027,50687647),(2028,27962188427),(2029,16243077705773),(2030,67207868),(2031,62496963),(2033,9019865685884969),(2034,2217886527369425541274),(2035,16524545479340),(2036,27836909713),(2037,7755226541009033),(2038,29706755211),(2040,8988814832395426),(2041,8989294401258658),(2042,2143576534070954890376),(2043,13484419343480888),(2044,17005177570466),(2045,9024135428655748),(2046,59087505),(2047,14252499099281),(2048,2310319204286102545),(2049,67233975),(2050,8386954333027375),(2051,3970006381315302025),(2052,566865534806481813436712090),(2053,12393710260369481),(2055,25953136823),(2056,34274623126),(2057,605636479794780565183002),(2058,8989020060222626),(2059,62490254),(2060,13449243309403679),(2061,25948399761),(2062,6836920374334601),(2063,7226149638835332),(2064,27026074769),(2067,55931063),(2068,1182847509348702779448),(2069,217903),(2070,7755226541027977),(2071,5588619149530911263),(2072,6696460177407017),(2073,66942623),(2075,34423795863),(2076,32400817809),(2077,8953355324478158),(2079,2236279510273802961521),(2080,5912387943879447048),(2081,2310318100881632815),(2082,4620284279505590857),(2083,16934839594131),(2084,67227831),(2085,26268053304887),(2086,8671323465279125),(2087,44383889),(2088,11547633910583816),(2090,2217651811322215603311),(2091,195413),(2092,8460705111562385),(2093,161567),(2094,6697697375444523),(2096,64843924),(2097,25144671889),(2099,16247379041997),(2100,15970754437768),(2101,4620003840698401357),(2102,53818516),(2103,8671259584467606),(2104,8354663843843113),(2105,27567399560),(2107,3754221039612924550),(2108,25953925289),(2109,54629009),(2110,6836919298231428),(2111,49888922),(2112,97439),(2113,34291178686),(2114,1135576492943257451977882),(2115,23932512403),(2116,109210),(2117,57768123),(2118,115408),(2119,8460291869319817),(2120,16383207119558),(2121,4582213068229726239),(2122,157513921144741622433232223254),(2123,16176641040045),(2124,13449243309435966),(2125,16245360515237),(2126,7929837080611972),(2127,57753236),(2128,4510276845343252),(2129,2217886914535896995994),(2131,8493546444509329),(2133,32405567696),(2134,59085457),(2135,14112637395595),(2136,32399264913),(2137,16868546303148),(2138,16936861813432),(2140,6838022037121169),(2142,14252096446097),(2144,32274487491),(2145,2346454230827637464640),(2146,16385488820934),(2147,34420657848),(2149,33743280836),(2150,2038411621419466262),(2151,17626476149947),(2154,7473132541086238),(2155,59078810),(2156,54345351),(2157,7519755334946429508),(2159,53842577),(2160,8318657665503877),(2162,6836921043587204),(2163,66945719),(2164,31333399190),(2165,48316040),(2166,181071),(2167,64843912),(2168,81550),(2169,28507736741),(2170,13287467605654),(2171,17626476148399),(2172,13449243309407287),(2173,17209716734613),(2174,34426713326),(2175,13353363516049),(2176,15145852569709),(2177,24740440209),(2178,44378257),(2180,34426704056),(2181,34288816312),(2182,3500961729889246852),(2184,7473339381654148),(2186,15696547383957),(2187,3735817411837107844),(2189,22967089928777),(2191,34423001748),(2192,64825480),(2193,33618519730),(2194,3717134510257938052),(2195,27026073745),(2196,8460704180426383),(2197,14664814118033),(2198,48328328),(2199,16383207118025),(2200,17556546616507),(2201,7049541388935300),(2202,16247378249867),(2204,7444350964144305695),(2205,4439649722876661907),(2206,34558257288),(2207,9024204163885240),(2208,27824827531),(2211,17624998441129),(2212,2217904611379554885774),(2213,17626474601164),(2214,33753238678),(2216,12942525928069),(2218,15102838191730765),(2219,16589230005905),(2220,6485973098635911),(2222,13449243306260015),(2223,13288141058223),(2224,3447377582350215823),(2225,93717),(2226,3397936972094343796816),(2227,16937390539448),(2228,1607637500245367379241492),(2229,17626474837679),(2230,7473339247698564),(2231,13449243307570735),(2233,17556538488495),(2236,6633810856246821453),(2237,32399262391),(2238,7893828866432551),(2239,55939717),(2240,48059016),(2241,52784809),(2242,32400839337),(2243,5769115597764849193),(2244,2236207379969595496098),(2245,53835930),(2248,33199580821),(2249,15102904762413136),(2251,23376050819604),(2252,4620674419475448994),(2253,15350127750318),(2254,34276210872),(2255,2039292057778137096),(2256,61164169),(2257,605636407631978352910398),(2258,16589222912648),(2259,15696548432533),(2260,2356309553230627041954),(2261,32928516757),(2262,25277581357),(2263,16588423123601),(2264,6849983639559897645),(2266,4602343499995650238),(2267,55935675),(2269,29577259155),(2270,8672016845613240),(2271,14250881662618),(2272,6849983638351935547),(2273,13378666515169851),(2275,9024755129766063),(2276,6627467174693007),(2277,33076643478),(2279,11759356201950751),(2280,15829952974479),(2282,4367838968524921506),(2283,29577264788),(2284,63279761),(2285,15969947823752),(2286,25550470798),(2287,605636407174237379394619),(2289,1579910274085024945679374),(2290,3027304756852055626248),(2291,6849983638758520891),(2292,3500961728144154244),(2293,581249603883921395452225544),(2294,14663336150150),(2295,15406063711789),(2297,27425563245),(2298,53527133),(2299,9024755128704657),(2300,64072388),(2301,8460704186473646),(2302,34415410359),(2305,3735817413582200452),(2306,12393708110518857),(2307,12393710260367437),(2308,2310247731867973165),(2309,4620674419198098594),(2310,48308871),(2311,4477020381945421),(2312,31854776485),(2313,12254091696683),(2314,55935671),(2315,1163753532888325539057814),(2316,16448965138603),(2317,7894104549644843),(2318,5992621180475940),(2320,25549696690),(2321,26267918565943),(2322,17625266376404),(2325,1173570164832963957310),(2326,1182883430601354148919),(2327,32408962705),(2328,6909067619766844),(2329,12393711870976073),(2330,2291810296529195540),(2332,31328406153),(2334,2189638751896200366218),(2335,15410506547265),(2337,32123213455),(2339,4187376536704610473),(2342,16103487917711),(2343,7259960295104138),(2345,7262014615626316),(2346,7258857692533897),(2348,7224845446749323),(2349,2356399801147989785762),(2350,16455824414833),(2351,32140284639),(2352,8670845655666326),(2353,14458927021755),(2354,2346201817042747686455),(2355,6768202503454263),(2356,2345768479916733255710),(2357,2346201177255962234911),(2358,7119292330482827),(2360,189249),(2361,8459670569719881),(2363,12530342776457),(2364,15828877659785),(2365,7048439326118534),(2368,620133773212522123072458902),(2369,15346766516265),(2370,2346201810574659575327),(2371,12530342776463),(2372,16448428265639),(2373,7894514726371345),(2374,15829951401609),(2375,31320526473),(2376,8212345807249545),(2377,16378768200327),(2379,13288140271279),(2380,1201699009626303624991886),(2381,31317904009),(2382,2346219903741962312862),(2383,17692236808361),(2384,3356811078247153182),(2385,3356741605425482884),(2388,32274501292),(2389,14179607584389),(2390,3356739743401924639),(2391,25953398913),(2392,17475986555409),(2393,6633810856246812717),(2394,32935873173),(2395,24206461151824),(2396,2180830838715845283972),(2397,7931148401453193),(2398,16587342302344),(2400,34291180270),(2401,17480965242513),(2402,3826243522003241536),(2406,50670740),(2407,17478142427711),(2408,58295991),(2409,27970078353),(2410,34288791215),(2411,8953350883729059),(2412,16588959996561),(2413,32399263377),(2415,4581791143125351980),(2416,31733160643),(2417,9023434242935309),(2418,13414054902149200),(2419,2273010163561283806358),(2420,16587347818680),(2421,27567425169),(2422,66965697),(2423,67224269),(2424,6768205724680255),(2425,16520368946799),(2426,32397162680),(2427,50691260),(2428,2347067214203172192314),(2429,7191033435953217),(2430,605636316679137531805210),(2431,15833180768905),(2432,6854100417655374395),(2433,16934843550870),(2434,50689695),(2435,30253334161),(2438,30256766665),(2439,125141),(2440,7929837080617609),(2441,52766855),(2442,2851421384130754590),(2443,48059025),(2444,3068292414222129705),(2445,34288796343),(2446,16589230805679),(2447,15414386244625),(2448,6904026835096483900),(2450,4638192930843599502),(2451,3681703568247914526),(2452,16929735394966),(2453,27827707019),(2454,65910932),(2455,128660),(2456,28641955972),(2458,6849983777409636924),(2459,6556135953077380),(2460,57768075),(2461,34274631341),(2462,7929838288571524),(2463,310076349532959159538972191),(2464,7507624615810182),(2465,28398222344759),(2466,2310120247737564355755),(2467,57767597),(2468,605636407174237379393055),(2469,3064108772310022101001),(2470,5660923447027194394),(2471,28671613377097),(2472,7048441742037636),(2473,16315023723157),(2474,605636534014242895994942),(2475,13838695612049),(2477,25278107813),(2478,13378874284209709),(2479,67207870),(2480,34426681007),(2481,50682516),(2482,9018898761145901),(2483,3735818307338051204),(2484,8386962402400934),(2486,32274487341),(2487,16383071558791),(2488,104124),(2489,38080527),(2490,32927468164),(2491,605380804738976608546262148),(2492,6886012574027259447),(2493,27971640977),(2494,31854774916),(2495,12393708110519885),(2496,16311526185131),(2497,34288793263),(2498,32677944012),(2499,8949634914645544),(2500,2898430944807597129242),(2501,32274501324),(2502,16524543891627),(2503,17549017314986),(2504,16311525660298),(2505,32140284461),(2507,27295046827),(2508,16232312232465),(2509,7426444390664020013),(2510,7825386167160999),(2511,8670639497751687),(2512,32529540757),(2513,34157218490),(2514,4257387167143976493),(2515,31854774933),(2517,30645766805),(2518,49367685),(2519,51726893),(2520,16311526184586),(2521,14595962014396),(2522,1163494810061402775557252),(2523,3429292678999256210),(2524,34288796335),(2525,6132957785691273),(2526,16930540973734),(2527,2217886737373050262694),(2529,4006597716780854406),(2530,6132957650160657),(2533,8811378329097355),(2536,8174822958895239),(2539,8566322521791140),(2542,17557083483823),(2545,6886012574018330143),(2549,4185403733394395180),(2550,7519155002404807706),(2551,2272956120020000248452),(2552,55939746),(2555,49109652),(2557,34288006839),(2558,16383207119502),(2559,17611280678929),(2561,28641956024),(2562,17625267415736),(2563,21915271711),(2564,6839052829267078),(2566,1797563733255189152696380),(2567,1182631125187496283150),(2569,53835963),(2570,30256766669),(2571,59088589),(2572,55941833),(2573,2356327461936969899682),(2575,16247378778769),(2576,32400286350),(2577,5922332856618116),(2578,16593123117201),(2580,32400286344),(2581,8176888847082120),(2582,3753832705847534212),(2584,13414057050945609),(2585,6849983638355867181),(2588,16524543875235),(2591,53838523),(2592,54612625),(2594,2346201392622937601567),(2595,1211282291755597259435166),(2597,1182630912431859719711),(2598,2309826000707673631),(2600,15829951401615),(2601,5911824375046506504),(2602,63292049),(2603,16588957899428),(2604,16589228957329),(2605,32927468181),(2606,25550747299),(2608,23129574037),(2609,14538717854997062),(2610,32400298641),(2611,15764327856301),(2613,16315023723140),(2614,6486523661076616),(2615,27567411857),(2616,11976244269723733),(2617,55931016),(2618,3500961728546807430),(2619,3500961728144150660),(2620,13214978476096),(2623,16593127055053),(2624,23380216818244),(2625,17551303466641),(2627,4511354096650896520),(2629,2217868583338583885968),(2631,9018898761669133),(2632,2226803161016255995053),(2633,14110350187659),(2636,34154283617),(2638,34288793271),(2641,16586134341768),(2642,6849983777409644604),(2643,32946903764),(2644,31317904021),(2645,12942525943940),(2646,2309826278006493737),(2648,34291180207),(2649,17556546614959),(2651,17693313178308),(2653,8669950958203017),(2656,32943220915),(2657,9023792653376197),(2660,93859),(2662,130785),(2663,66970281),(2665,34424344769),(2669,17626476174523),(2673,17557083487415),(2674,64342227),(2676,1182792796278001277466),(2678,17273598859435),(2681,19661703626254),(2682,96389),(2683,8951975018068639),(2686,9023170124243567),(2693,6838434352934031),(2694,66945695),(2695,12942122764932),(2697,4187445528637297316),(2698,16105367754383),(2699,12942525406859),(2703,30115183760),(2704,9018623878515209),(2705,37057473028),(2707,14663329328273),(2709,25953398447),(2711,3970006724915303558),(2714,6633775671874722321),(2715,3970499860182942865),(2718,13766481745545),(2719,4439649722870354087),(2721,4439755275986620583),(2722,8460429710954664),(2724,34426707134),(2726,8246431608559242),(2727,17557205645996),(2730,52785287),(2731,49901215),(2734,8988608281543842),(2736,123617),(2737,1182883748497923013679),(2738,13288259746872),(2740,15830087192743),(2742,50689719),(2744,13288408442006),(2747,8988607604163746),(2752,16656067552917),(2754,109244),(2756,4620674963311515819),(2758,30244110380),(2759,4330715459750747692),(2763,35660303),(2765,57750661),(2766,14522667048075),(2768,7226772412770950),(2769,7048441743351945),(2770,4438591989195034768),(2773,12803046144542),(2775,2310120247737564354731),(2778,12529940123279),(2781,34415406771),(2783,25549696675),(2784,53835437),(2785,8953355317894287),(2786,14663329325700),(2788,6838434348470404),(2792,34553047756),(2794,7331829841435209),(2796,24739391621),(2801,34426682555)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33631,get4 s33631 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33631 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95047532c29089143ce828d8850d162de3aad2440b9518475054c2b297e404f7dc81523d5980a1d9840a3c481527dc8f423d5804e169858915fd93a3a0857d162caf62ce89aa24da15a18fa8e687582a6162823219687525a498e65fe98025fd86232baa32e3af90922a3914e3b0458b2bd8b3a26a89364bba15a18f9f22a3982a60a8825208c82da092875279a857e16295be57095ba9939df5162de6a15f8ae627c825a1628ec245081ca4049f8a18882b289c830217e88be215816210a935a050a1c91d9dffa10247536549936642992a91a9919188d8d6631a5f27d598c915fd93a60d857e648440b102804e169a1d5143e94a2b99835102cf421029f720138152143458b32997f9102df72054946a7dc8f56054840a33a96926399ab115fccfa5108405102df7201381523d0840a169a1d6143d46a19685a68968751102df720548f566029f723c48f560548f422bd8b3a24da82e2c59812603946a5a48caa19882c218f840a1889ab1102ce8232a8786959911644690727e291463b4a94a2908a822b988ea64841935ff8e8210291167e281ce9bc816a567404f3d09f723d5804e0549809013c04e1438f567dc81527fea60e0748af62ce820606482ea356857e196969233a8766757457f08181928409f221c3450f013858a1b9857e0ad8af60b98f567dc8b3a3998e520548b16840a1e27d082661778606653885e1438a72a0a82ea68c458b15f804e0ad8af60b98e667dc81522c5872a16246a3acb976d162e1028789f22177824a08f870e88685060cf9a7a48145831a986a2554453343984622348b5688a444b4f994b652c949251ea0322b985890bad77e861404f15f85ce160865a11a8f567dc8af62ce844a15f8e66054946a26a9ffa0baa71612784a2081804e587a8a269e404f0948712107981214c87866b59b667759c2a0139cc10badf723d58f12054844a160865a51a9ffa2bd8b3a26a92ee856857e39985de0ba961e09487120818162223833e226817e0629f7e0b982960aa825a749a64e0c08fc245d88be6548ca664748bf22fa09680c953d22fd89a625988697e989d226c2521c4ab867a0488f12b888bada9a791e2cbfe146461f04c84f292745833d581527dc844a2bd8b3a1878f560549f721128af62ce96921d9857e39986620b082e6177a8c2160478733e97fd1d9d8e632a89c252c444b7dc844a196857e05485ce1d4475b542a4d659247531c482521b1422f60097d25eb97f65ff8a7a0ac822d1b1db3e07b9a9d160d61e7549aae0f89c11112c1527dc857e3d58e663948af62c5844a95486620b082e69d39f22177ab2e5879a7aa2899dea9f444b2bd8b3a5a481d21129ab26398caa442898e65495ca64a990a17781c63569bc2305965d112c6622bd82c20b996922c59f2209285de0a2a8c28e5ab2e11d8346112a0fa1609b9a6bb848e6df4583a30969242f9f1669e93ae68b457f8759f723d586c6054865a160857e1d6865a18087511d6caf62ce861f1878ce91d4d3ce5a4473b3a390151b1c5827dc9f221c4461f2709469162df62a5245837dc8af60548f562c585820ad9e122968a6e1b1865a5a4858a187873a654461f8468316aab8752628861e5e2ab8633f9d81187e0c6187475319696921ceccaa73d46c71609f720549812aaba5e27394253094a4ca629458b851a16a7a945831609f720548f56162462327d9fc9162caf62ce865a5a482c22bd8b161629ffa26a8cea6399a3e0c493cd187c57e52c458b15f9469160df720548581094c78a094458355d97d260486a6739457f6a581ee6cd4577921a3b9094e4ce567415315da15a0948af60548f563d0987e2ce982e7fe893626a98466168aea329885a1f182ea46a457707f82523d085639589489143e1e2840865a5be8602a308cea94384769f544d741a9146a0644ab5c783f305c96fd0c4c61624542530548f563c4863e094865a0c4a11a7fe89aa24d84d613881fe7c8833a0fca44645984aa451840660c44e35a78dc25a644d77fe8e825aa983e8d891427e2a4467c897c5132d52e37095310c4c1fe7c8831112accfa0bfa735102ccfa257a565101cca699a44030c3967d0c4c25219682c20548f562bd863e0c48b3a986a82e24d82ea0d483fe91191660c7906a547957e86a85610ffc31e55b435351b946251c947a29ea4461dfa1b645943133c482ce0ba8352547956e4f8958232a8682800425307f8312054863e8469f220949ffa26a83320ce83f291191723efa6e6a7943f35ed8dc25ee42530549f220ba83123c4863e3b387221c495a6094a82e0e3957255b83f255f438f0e3831e51894720fce4467d8a3850e3c31e51942533a083524f895820ce956e4428e1a55e825207681e269a43530e38dc20c7835244294710e3c31e51d43530c7946e518947a1f189f229e91590ced582370957d0ccd7de37097d90c4c1523d5a11a7c897c60ba81fe0c1e4464598e8256397ea0b398620ac9ffa26a983e7ea98510bae61e093a279) (ReplayFast.packedGroup 6 0x7fe80f299889363d58f1218f836261898265aa983e32c86210d8cf5661e42cf0c4847504bd5d257895de04b95f507eccaa32c95d9005e0da2b2a0ee005935d069c04e00980678468202878405b3a385f9009c04e00980e607f8f560b38b163d78af63b38066986833a07e824e0c182da1caa82e1988712569a11a016833e12584a28d09f7e9958f7e7a0405b3b382ce07f8b160138f5e2bd8f56019a61a0ce95a61c481fa0a49a1e00980e60b6872aa0b8286198a11a0168a7224388fe2b4a7467aa9b3e7499c063d49b91016ce4e3899f8ea899f7e069843a99540270138af6019a61a07ea4f6029806e84696f2a9e81fe3d582ce2c58f5e3b3833a0938306a0b82da1988712569805a2958e4e38780264368ea61288ad221e9e81016da1e44d40270138af6019a61a07ea4f6029802601ba11a5bcab46a9e81fe3d582ce2c58f5e3b3833a09382da1caa82e427829219887125698a563938e423898e1e4368ea62e38ad22f5887a127a52601641fb18f8f1207f8f560b38b160138f5e2bd8ece019a61a0cea82e95d83060ff829a0278a6a830871219882e60ae82be2b2a11a6fa850e03f836207ea71614581baa89954a24c43632bd833e8d0836284e8a2a39c41fb07e84ae99e838e47145179c2849ea538e72707a51e9df41fb07ea629143c85e3b395a60e3957255b9f4e53f4307846830661e43ff0138b162bd81fe3d58f5e3b3806698682ce0ce87120b98ac239485de9f78072846828e29c890a243890639995a614989190d4c48e701433b38a826ea649f52173891621d82da93d949e1fc88bd0b3caf6019a61aa0b8f5e3b38f5607f8f1218f82c2196a1120ce85161c6830e21782ce32a850e4509f8a91183fe0d4451707f8f561968066a0b82c20ce804e23a828633a86828468ece2bd8b1614584020c382ce33f9d2a687973a3218a723898d51145c85e23882cd0cec04e07f8f563b3806619688ea0a18292a0b8cea2bda61a0b0a11a2c58e2aa64a5a20ce85fe180860616680a26c39f7e21d84769958ad21008f7e0b38cfe68c433b0138af6986839ea648e2a0a1829219682c22c5a442ad2859e182860e0399b0e11d887696f8a19019cf5e3d581fe846804e2c5863e0348516278811203a883620f882a6d6861601982920a182da198878a21783060e383391e2ce2aa648e7229c9f7ea729eb62ae8baa2d4a4420ec99a69364067185a11a0138f5614589e220d9b5a20a883e03a81021fb80d23d78ece07f8b167d495a61c480668308e7276fa139019c28e3948e5e29c9a4e1fc99e66909a3a3778065185e11a0138f5614589e204487ee07f8af62c582c21968cea0de9dfe23a829211d86021828312910868268745173d78ece3d581fe8468af60138b16442861614587161e282920a1824e08f891e2178306198824e0b6829201b81c61d98ece1c580d226480e622a88f6a5d88d221ba72e7df833e12b48f70938e4e7e39f7e21b88f522ac0e60b680d222a849e33281427df8b863a98a1b6878ad1264c7663b38d5a1c58992128a3427a043070c197c5247ce2a910a76e1fca4c11e2d10a0348af601382e60af82ba1e2a61e44f8e5a397a2667e392791e2c1fe3d58f5e3b3861603485161e29f522bd82e62b28ac2442804e2c5891e0a6a0c2027a97623484a226480fe84ea80e470499307187663b38d5a1c5a4ee016db3e6e49d2a7399c0671281da0f08059247c1c61d98ece35687163948e66177890644d811601c891b6cf9b9274a9c067489c4a07683ca016478b3d78661145d10a3d7a11a2bd804e2c58662226806e0a482860b6824e08f858a56987121e2a4b20938292034a5ae7df80a2145852610f8d4e2d48b6a3898bea8de478b44280d22c5a4aa00c843a04d88f6a5d88d23369a1e0348b16930878923dca563898e1e2b4a3aa9d1a571162c2860a4806e0348e2aa64858a23d891692c803d245c0a22ea913523dc06e92a96f214181365278baa22fcad237ba741226d10a0348af63d7804e2c59f520b987122b082be0aea4aa96b889a987913e49e8e429f7489b2bd82e62b2910a034804e96b889a23480761eea13a2d48b560288d4e149489b1278cca94c8521185c0d23d78ece3d581fe8468af62c582c2196889a22f8d5a07188f623a839a1c6891618582cd0e6c04e0a1829284682c2844865a4428af62c58e2aa5d839a17f8606166a5ce9488aba24688d10e6e99238a82c2442a442ad2859e0e6860a930ab3a7df4917100ab1e74a48f73b3a59d22fe11a0b0865a0348af60138b160c388ea23d860218188be245491b7ca88aaa539b7a2b44917245847522fc06e0cf9dfe22f80e6ad0491722a972e2b499fa675847267a48f73d5889a196830e013910a0e781fe84682c21a082ce23a8af62c586172389a1e22a972e2b486164e948eb0b08af60b948e332a9d2522fcc8a9be88d11a0c68e1a0956d0e7ce2a09b9f52173806e0e7489b07f885d223c266280823e29c8e527d6485f07e95911d9c68e)) (q (ReplayFast.packedGroup 6 0x65c2662c882c6843830a14f81962da8dea1e248e78b08205238c20268048bf3a38cb522ace2683748a78a38c56a898bce7a79bee00283ba95e489b519948a520a2ba51241530548a32420427f1bd827d15dcd0a28e43970e584f692d427f09f85763da42eb35982e919dcf2619d48933c892a1223c5de78840b724e80b521ec5ce910485f387a80920aca624c448172d98af90b5cc2a8d4403300c82d5202c5c23eb467719d9f4d1e2ca0289d45c71719e391e1cf3238d476b3899a551d4c6da3c2472b0efa0e1174c5d272e41b706d80d2886444f3a8844d1a0e35a9c8848918acf2e8bc40473c48045188c97a805a4564338e12290905e20546176c899d618a460f6f78f5a1c7a6bd181ccd62719341180e34a8aba8b20668d3204190e67b8851d132ca7a132458b29e86a63a08ae6132458326ba6f5132c25e38689f22c384ca84a457f0f6a51a7f1456711a97429c08563705a5c66d4455f4038f81145c9c63738dd230a8cc1143c51237244e319d8581132c25e27c82b229e87c64298a9a3ed88e6a7944a3a189891127ce2239da24e9978f7287e444b9569525101ca7663f43ff3f984750e7cf2e0cc422f3cb822d0e6c97a305838f1da88090cecf3e90c88a50cce56e6a1a5650c4c956340915105ac2b205a430732a9c9d0b3cb02164a1090a6c9ce12b425b2719729094c9f22b990a908bcade624895697241fb32c8aea3b141a73cb81a5051c6960ac8166051a699073d15625fa325069cade7619891064c42e90e9c8e0f09c3905ac69e9a641532ba90b1051e0b6a7940ff6d480fe75840b71df8ae202d410324d9f6d009c0267de40ff2249d3d02dc7c64434067216893a283404f5698251009cb1618f8f120138f5e2bd802603f8102856a99a846810603c806624d89d626aa662051980a05a815202d857e27c8192647992e99f98d5064c15215f816a0699f5208c97fa329840618891420bf98f9054d952054991905ad5be57395ba57095c641995c9051c2c2196969233a9dfe6398169040cf4203faba284680fe0098af63d7804e3c48b1618f81463d5810227881920ce9812069d7fa603957660284064509f8a80c97ad064c9e20ada1b21ca8305040cf56051a11a03f80262bd8f5e0138f122c5863e044810203aa61a20f882a0348192198831260497fa094815279a980a10187861574153634994a64d992a05495c9064c0d2878888e19881fa886935a466934a4d4933a1319331051c04e84680fe6fa89360098af63d78f1218f865a5a48f56639819226681a605197fa073947a528844a8b18621073c65a5a498e65fe8cea9cc41475a498e633a94b264d990a646877e0519b6d069c65a33aa10286ca9ee180827a06941930098f5e196969203f8f566398cea0b0a11a2bd804e2c589e20449dfe05ada2e0b340ff7fe8f423d580262bd8f5e01383320be80fe44f910a846a61e6d6824e844898e397876e0af82c20aea2660a6866249e825a226934a4c1932a4cea19a49940ff0cc82fa0098af63d7804e84689b226380fe198816a0b6823e064981208b9469064c2860a4898e26c8b16247858a1c5416b3d780fe19880263d58332846898e60282fa7d4889a094871205b8d5a07182ea6ee40ff18f8f123d780263d58332602804e19696920649812846898e05a80fd064e11a26380d226c83320be8f560139f520e781c60e6416b32a82fa064844903fe11a26380d226c89362bd80be52c935264d990a64a8a7a05a8cfa1f1a81e0738c164159116597880e36480fe039877a327a13a89a9f7d0cccf5e009812f07f957502dcae602d40272bd804e3c4863e0098f5604ba15a3d092ee2ce9ffa24d89aa0cc80f2998838e0ff82326118ca660b862261a43ff4b6a6210e3e15a03ca6624bb80be65a93ca66d998e668a6222b9877e29e8232284908ea2943334bba15a02f833265b93d2664a6220418232093967a66e8c167db436399496129da401783680162b2800a4d743333d099c904bcf4204b431309ba9927d485ce78d87890c1e1e284089e206981b6a64870d07ee1e2026826684082b61c39f521738789069c266278a13e8a09f7d04bc1fe1588027009804e03c8ece3d592ee0698f1218f812e07e83068569ffa03ca66284689aa24d810602f83320d88dc2329981a4ab984a0c486210d8d836589981660c8c1629e8ffd0c1ce828569ffa998a11a26a83067d48232563986260997ea60f985227c8ae68cb82b21d441fb8569ffa03ca66284689aa3b392ee02f81fa0d897ee619984205498550d8e15a7fe80f2998810602f95e647ba3d60c4c23298841fb63c95f6662999e65999b23a382b229e877e7ea905904bcf56009a11a26a804e7fe81060698af618f82c219682e633a9dfe0a4836204b81fa1a384e211d860223841fb18f84ca11d81fa180856504bc04e00981061969dfe3d59ffa33a82c284689aa069a15a2bd8f122c596ae04b84761a3860268783110d8c04e009a11a2bd82c20b98232196a15a) (ReplayFast.packedGroup 6 0x7f951d2f5e99a5a94bcb1b482052e6c26e16f9e292c2ce22a594a9b2b7a6a928cc026ac24a1b8039f21283eaaa8938c427df49cb2659cd125ac3468c4491738f8b6a167859a17fa741241e9fa75942c70b19d427548d7275542c70b18d8235e9d5d0b1c2c6751486b21a88cd171c6ca171465f09b973219748f71249d61226e5522eba11d223ccaaa56482f181a31500bcb9a00b465f09b9ef6163402f197802d1b3ce2a09b86ce7baa0050b4c3da93b9fc5059cc02467a4f2081402f07f802e05998ee9b1a9ea08f82d21b488990b4c166176a41a63ba6c64da9f7e99c8aa2a7a9e368c5874e1d88f467dc871e38a826e46ba62e20ba2c2083402f059a68e2bf8aa6a1f85da46998ee1d88f469b19f72a7a936a08fa41a00b9f7e0b4aa2e060888e27648ab91e84b9226c166176874e1398652081482f17689da2c6a42eac09d9e9eb46d3066a24900bd8ee241821600f8106110802d0b4d2f600f82d22f6465363ba95610e84fa13fa02e80e44c79758a990d8c76e7f480d106ed1ca0eb41677dc84c606e81661319fae0d895ee7eb91f219785da90a9f522fea52e5798232577aada850882e5744363176865e97a81661319fae197836219495ea3c586d257c465319784c60d881667eb86d2245436305984c67eb865e17683624fa95ea3758bfa3d1a52e57595f2558aada2f295ad0d8c4c619785da94b8a0e1319fae28c81661948bfe2868e2a19785da2c2826ea64a42a7d49f22ab6823208f874e565882e27b83622e79f7e99c8a9e2a88a7222a889a56348ab5569556557489b33f9b4275281da7ab9b950d8c4c619785daa9e8362ac09d9e72c482f7d4a99209b8e2a8c1aaaa7dfa6722a78aa220b88f5194c4c619785da2fe86d294baada2264167131816606ecf123754167131865e176a52e19785da97a89ca19494e61318bfa6608166657896a27b995e660865e90aa766aea99a9059c652272979a19784c61b499c653981664ed93ba8bd99be33f84c68bd865e1b49fae176826e7d4a306aaa9f7e06ea6727f69b9e67899de22a9f39194c4c619785da94b86512f2e2ba33f9d6d194c9ca2f78bca2f58bfe5f9865e176a5ea5d6986e8ae916e44886512ffc4c62fece2a1979f527c8913a8c54bdf27284c619786d261d4bdb11081412f5d47e272c32228384c619785da94b84c6a64865e1768bca97a89ca226e42a51e8a76522948222694728aa9171272c65e0b8a3162ad8ac22c0a6721319fae176a5ea28c8e2a2724bcbab684c52cfce2a09ba42a7c88b331678afb1daa4f1283c4c619786d317686d23d18755227c32261c44c77dc84c5218d9068cb44c707f84c65f084c655b832251846af25ba56d131c6ae1319871194d83a4e3986d131c1fe19785da97a86ae2f588622838b3256285da19486b251f8afa61ba1f2459916e45c906a4488fbe60e97e62ba8976329a9e605881da2278856131984e82aaa692cccb324798bdd2cccb022f793929704a0f21886ae2f58a0e51f975a2cf865e176a55e61ba1f245b912233faa6a60e4a0f2f5865e176ab8294e48632f598761abc1fe2f688622f5865e17695fe4fba5ea57d8a0e26186ae56c9172435a56e2f295e51abce1a176a36eae086525798b325598a7633f86ae8d14bdb19785da97a81862f688624f88e823868f1a2b7865e176874e199a1f245c90d647091c65638986915a56e55e95862a49efd2f7c65e2c0a31684ba6720b898ee2b08ab62b2a8ce7fc89c92f6c8622f581865654b9b19790a1272c5da2c29f7e44dab91218ca8e19785da97a89ca2f58afa0c8865e176949a2e6886229d947a6d69efea01876e4628a912e6cade1978b028c582e22b28232093947a29d948a3868e8287c915e4598936308a2d1272cb9a0c88bd9223cc5e272888e044a1e68ed4bdb1978bda7ee486321894812f6cbd63d694860be865e176a53a8dbab8251e8a7651294821aa8f12218cade522886251c4bd7176865e8ce4bcb197ab092eacb6a30d8e268de4ba389f8e752e7c0e673a4b9b17686512e1ce7a0f496620f74b3f2cf86ae1ac95612cfd79e57c432f0cb986d243c90e39e8e6e8d0a1dd2cccada2b598352c2c65ea7a4a93093a2fe2a44afb3f28f163cb98752a6cb0226eaa6d2a4e62678d4a8f0c8948514edf128dd8539286c9722864a8775d85ee73144d371290c2944a50e7259d2a1349b912a0c3ae67ba73a2d48e265e54a476adaa42705499322d84b906eea2e06e402f8a8a955003c036007800e00b899128ec6aa4864a334d992f5264e8ba9bb429f034819a26440137ad9e7e004829d0a6ccd6271a5b2096a842a209eb20a64a2b46ca835288c26e87a40130088011286c9865764a0f24595fe3c895f5273d5923c69f5e565499b7d7a931264cb5e3e3491f78ca2d9246cf5a8b38c5242149173cb8f1a57e490fa2d96620a9490b37f8ca1241cb6e2de8d527ef40c3030a3c923fc9629194197065910523de09a90b48eb4a994891e2d2d64b442c735a9d49))) (q (q (ReplayFast.packedGroup 6 0x29e91727199dc2418837e1fd920a6b248933a093b921cc7fa6b447770348b1a1db87768fc8df63ad8e7e3a2937a0b092891d5c02e030801a2d79e9e11d466f7a79b09102e91e6d442272d7866e00b801a7a7876e6d685da0348b1a2de8b8200a8e0e4e688721028ba281b82267f38756966440b00b80c20068b7a00e80362d7802a3d68ce212c865610248732d78b821db9b5a383939a00b801a7a785da0348b1a2de82a60a8a1de81b8e723d69fce1d5c4b21958ea687d466f07f866d1cdc02686b44b312280c1120c48212c80c11bed1c60c992c51b0c736011466f463929a0c791c515fd2f238693bd12dc4b66c280c1068c1a2553977a1a39775068c1a21a1a509068d5b61a295a905ec67219b9569030c0c25ac81a25a48f467d78e22488921e05e81fe176939a9769202425a1ce54796de0c89422906a9ca15f85d230d912d15bc5caa3642130bdab89030c1a25a480c25a8817a6f382120c8951d084c1a25a480c25a8a36e90a82123499422068969203096a20939b5a15ba0365809e7a48784030939b5a1dba61e2bfa2569f8ab8aa019fd60bd874a1d08e626b6421303096a206896926f3951d068d3d605e40c32f680c25a4832605e40c3030969606891ae10081a27eb951d068c2124319f8a5a281a2195856e5aba1f2199a5ed084c56e05ea56e06880c208487561b086f91d5c56e05ea56e29da40e2558756a1f96e91d5c6560b08a068c594320c597011bec65605e8a76281856e5bd943ea1f83165c2a6fe5c646c3068844b19590a10c5e9ea8b6421305e83222618972256a60a0b0953246d952a46e953a21c952d068c1a20c5968a08496aa38680c205e8a762b58a0627c8b0615b968e825869a45ca3be0de951e48586c25a54213030817a29d8ad615b82122cb90c67e2a09611296e1084c0c205e8ad627c8b0615b893608496f65b8971a82587d245981ae408953906bce8e38681ad084c9360308a065ab844a084951e48586c240896ed1b0e35e316810e77ba0e6879421315ba09645c8fbe4598e8224d8e1a05e8a762b589f22c98b0609782b2456a9e642a87c20588856a108212721810a3fb444b8ec96d1068c17a068942a0c881fe54941a305e8ad629d968a386856e1a6a3be0c581a225694210decfbe09782b20c088de41841a3068942106bc25e0aca7da72141a305e832206881fe54c41a305e8ad629d8e1a15b869a8ef89720c880c21b08b02112837a78c924a493953a06b81a2a97444b54a922e48a84491b0d23248d952e112e1b2099a282a04437b05e8ad629d8e1a15b869a8ef81ea0c8a09645ba0562628cf698ea30a07f96026c595190c5d68a030817a29d8ad615b8e1a0c596d25ab8e820de942a11295261ac915e24da0f5112c0c20c596d2386817a29d8ad615b9ae64859686043915e839896e5b5437b3a08316386817a29d8ad615b89860c88b2e2a6952643196860ad9f8a8dfa6f25b643173868d66030817a29d8ad615b869a8ef898625b8956508969a5a7969626290ee7ffa0b1030c17a2b5856e0dea0164319f8a11280c25a3a0965a240c3112875605e8ad615b837a80590c67e286565ab86c283c96020c5a03298280c10c5c17a112875650983160c895210c5c37a05e8ad615ba0164319f8a11296ae1be897e1b082c20c5a37e05888925af46fb98286f925fc56e5a0a03298295191b0c56e19986c21afa1f21be9681112eada7eb844a54740c34f7817a2b5856e80590d244890ce417897a35987ee29d8b2630580c2778877a1df8c9e54b8b02a45444b0de817a2b5856e80590c61d59fae112897a1fb8a7625f83229a4941e38486ca17685c6ad2497f9568179112df8a05e856e8ae84491d5c17a2b5856e0dea0164319f8a5ab87567eb85c2807897e59f91628ae952525fc17a2b5837a5ab8756170a01e7eb8e8215ba01643291464319f8a94b863e3b08c9e5a3951e8f9979243b969d1d5d6ae05e8ad615b837a80590c67e281fe5a2a03254746fb15b916279c952115fc56e58083aa0b49e962e1437b5aa8ece0de82fa176857e183d0a2195860d15fd6aa1be96ae3a0837a1fb817a29d8ad628189f22c9856e4da91a615f854e1ac8e1a456860245787c648e80163fb457f15b8f5a4ea9e5e7329eee15f96011bec37a100d72605e437b0de81fe1fb8a0605e856e4f791b646e801654b89623098df63d6a089005cb02271a85267080da7df80150dec17a29d8ad615b897e2cb90c67e281fe0c39522386a09654986563d685da1d596ae1998a990c3c5be6f786561aea5d105ed6a6ac6817a2f696a65abaac20c39ffa846837a24d89aa100868e3a0856eac78eda45b907e44886fa5c2a2365c646fb15b9f0a4118d910c3d6a60c3a11912acd46862430f24d96a605e8bdaab096ae15b837a1be943e0c3967e33f889645b907e4489f0a50d8d92263931505ecbd65a98af60098bde2f594462f596a6ab097360c3967e846925649696ae7fe817a26a971212a95412f7dfa25504bdb) (ReplayFast.packedGroup 6 0x61e81fe56383165fa8e8a0ac802e03092ca27c8a7604f983e904a9d260998521768a0d04fc01a00b80c207f958e0c5813e61f92ca2c085da3d1939a42583628d5856504fc326602801a0c597ea1a9802e03092ca61e894a176a41a127975e11796367e6840261889f229d84ca5f18e2a8969f5246baa561b28a22a5d82327df98260b793a69d0813e8509f2a234983d132cade0c597ea1a98b0680c8e1a456916645ca3be1f089360de81ae614449f00683165fa86a661e85da252802e030864a0ac92ca12f9e8a40797c64ea983e90aa25a7d491d22cf8b021d1a00d0c5c49e6028322520899a61e8656a1fa36e60f98627d785da61fa2be0b88e825d782321adaac685098520c59825127c7220c99809117c01a17781068828b9ea3a820510bc01a0d18f6d102c3de5988e710eae422120435b00680da0d64363006a41a0a9835b7e982e50a7e33e89a98390a4c6427d3422700692d203f980e07f9592089987a0c998720099ffa8469f7aa66a15a26a82126108f12620982a61598661a38cfa91687ce8b197c909dc01a00987360b8824a78d422703f980e07f9592a2a832661c41bb19680c1046e7ee03040ff176802e03f9f9a00e976207f959208997ca58e811a90683aa0df802e0308a4e6f882d228e84861d19c45046c01a09d803a5d880fe58e82265f2837e00b80c27e692d20748f127de9872266a9325fb8b1e4e6a5da480937612781ba10ba41aa729f7e0b682de046a1461859be20d69c5509dc01a08980fe00b80c200e81fe7e692d209d8f121d8875e195871e976833a0ffaab909dc03a03f963a089802e7e68f5a0b4422700e81fe089a63618342277d4801a03f963a46b982a61e8c160a4a04e00e976207f95924b482320929e361cd98720898f1209da931089d86660aa142a26822661042930369f21089e22261540ff04182267c880fd089c10600ba03603491022d4803a0899f220ee422780d802e04180d202b84e503fc10600e9f2613940d3108a952105403b006803aa9597ca4b4821207f95921d3876246986661b68f125fb98820348f5e61c40d3825917245a91663868e8e097986627c8b120fa8a7645790a624d837a1f081ae615403b00681fe009865661c95924b497ee034803a03f98660fa8a7608997ca46b826e16f86ca60a875e3c490969669e5e7c88a22620987a02f9eb63a386a61884227006802661c80d24b4803a03f83ea619865607f959200b822608f824a8f482060838292042893660a87525fb86961538a766208e8e386915e132a9321809855089c1fe56486565fb8696153802661c80d24b4803a03f83ea619802e08986da1d098828938e8e386982a132a456615860261e422700681fe56486565fb8696009987203492d200e80fe0fa85da425a24e1e4988260a88be61e40ff006963a19597ee4b481fe564802e030a42a9878afe0939926ae297ca73b913e1a58742398820622293a5034d48607f9592009889d00ec01a80d810608f824aa3b4037532862900ac40a746401b1d5929a00688421dc86f9006c2260348b1a968801a498875615f8b7a2db8d52961871a00a88921a2a00a0c991e900ac7724b1401b2e282260a7801a1d583621dc857e0348b1a1db8b7a2e08b5e00a8cde3d999423a9a1f67cf8e0e03f919660d402b2e282260a7801a1d583621dc857e2de8b5e1968cde262401b006822615f8362860401b08980d200a898e006402b089866e0d8877215f93b24e08ca64ee401b19b897e0c989a61dd822611782e208c84ba0d8801a00e803600aa6621cca84682791de85091e1269c22603492fa476497f1d582260d8857e4d39336329935519bc77608982e208c8756034897e19b932e263c9a2969466f1dc82260d887564cd92fe2db8b8a2e08b5e2de857e4d3a07e4d1a01685090ca4cf914619b477711782e212e8b5e177a75519bc7764d5445f1d582260d8877215f8b7a2e2803619b845e0a7898b4948f666509d6119bc0c20068b5e19b497f743872e73d47331d582260d8877215f876e2de8b822e28b6e2d7a07e011934e4e193724e88732638475715f82260d88b7a2d7802e339801a00e8b8a00d802a1d5845e95186d246986566c68205237c80274e477315f822603489aa4bb8f422d1457f03489a615f87720348226a2c92b296188de1839345237c8de15f87720348226a2c92624aca58626b8b1a1db83629689b5a183871a4b99336962896277086aa47548df15f87720348226a2c92b2961a5b6183932d15fc2261dc80d2a2c92b2961a5b615f936e0c991d915fc7720348226a2c92b2961857e4ef88930c991f515fc7221dc80d2089a8b2498868a15f88921dc80d2a2c92b2961836297d48931c887720348226a2c92621a2857e3ca8a7e9178cf64aca5862c692fe25883268d18e1a96891cd1fdca7e902457f2c387720348226a2c92629178cf64aca58626b8b1a1db803a00d8b6e00a91e69689b5a0d888924bc857e0ee871a4e793820978ee227c877e)) (q (ReplayFast.packedGroup 6 0x21e97a903dc02e7ca80420008b023e680c67f38c823f9874609e80260b982b617080f65f995720c8836251940f700b80c24e982e60af82ba0ad8ac2185827a03d851a14880ae00682e60a9835a948a0ed03dc01a09e85461638e8643e40c700683ce27d80f600b80c20c1932601087464e99f2a0008b021958f9a722855209e80c68598f4631e8c7e09caae229882824de9ea21ea9e3509cc01a09e97aa5f386a65cf827255b40c704f83ce03d802e03083064c980421d193a67ca80022c086563e69c8a15483860318a2645297ca5ea97b22b784a10f3c0f600b80c20c1932601087464e99f2a0008b021958f9a72285520e1a552a53813e0f383e6452802e030aa265f297aa5ef8a763d181a65f394621a99ed655b43e7452961694683dd0f3c02e7caa94e8778e710e1c30600b804203d874603093a60e0cf460ddc65600997e661d86a61a6958a7eb97c10c1c02e17040f7010802e7ca8002320a1663d18c8200b8b021958ea639c8a562978611010c01a031802e7ca8002030827a010a166a538c7631e8c822059741010c02e01080c603097423209fce39e4043031802e0008c8a9be972e010887e6f69d6a74f8a3e78240c700b8f1264580c60f3406b00b80c28d687420fb874611d974200980f601a83060858db61ca84cd0c1c01a00b80c211da35a03d806a1d083ee1d199165d0827a0c189c6a10891a144851621780150c1c01a02f802e030a35a09e802611d8cee31f8c768ab851e949816205f82022468ef20c1a3f213388e22ca9822617983a23b984d0c1c01a2dd827aa53a682024406b1418206a10806a94640f7006802e030a35a1d1874211d991609e8c568a3854e8ac841a04380f6141a8429238cee0248b7631fa94e050a68108ec106a208db610940ff6f7a33603f823a38881fe1c7423b006802e093824a6f78f5a73288a609e80c28b38e7639ba56a30fa9ca3838b7611684765b29f320d580169f7ab9103fc02e6f78f5a0309f66830a65e1c78e7687e833a0ff40c7006a5523388b7e31da331024cb763e1405f00b84e692685d1000c062228813e00085da0f3866e0098f1200b80c21d786da0dd80fe3cb98425d8a74a5fb4003228806200b813e8f98c8a1c8823a1d2874673d9d2674e805e75480026c39dfe71583be2f8855a16c90063f383820e19b9a13084da727a48675740031c89ab20009aad017db4a00b8c8a74e805e73d87228d09e027a59ab26ab9c560ef809215680c615785ad08ec02e8f99d61000c3e6200800216e8f8103fd87290d8305018c8a200b80c211d806219b83ce3c485da388892eac4406319685da04f88a200b80c211d842a158802618f865607f806260e98725f9958a2ba82b23a2a8663d1914261d90129c4406300b80c207f865609e863e018957255f9592904908255e8a769f89585018c02e030a3ea195847610a863e0c8873203f80625f682b23a29892450915640490d617ea0161a5981646b97b5018c02e03086560c8873203fa3ea1be84768f9863e018823a893868aa5697d508ec232092824e08f97e285097d6042aaaa10b8205018c01a00b80c211d842a09e87220ac8e8a624a41242081524508a76404a41a17e869616d900a3e88062188824e7df984a310981d018c06208e4733006827a18f948651c9466904908251b8a7651e8afe0938a920b946fb00ba3e6704468b00b80c203f8656009a24e80d962258c9626904961919bdf5e0f3465b176813e22886590f3c0260f3465b00ba3e673d46236f59b01185ca9e2ad82e5183c02e11d80c1170d72eaeca6f9035c0d6170860e251895a65f460f22180d7035860e255895e531460f03594c22619971170d99a461897265d454f175a94509ec19209e929112bc4ae030427b09e81fe15345bfae080c115fc68a7fb8895153c32647044cb3a6903d100caf6009a11509ed2c200983460cf98ee8d680c1064cb7e0648b6200b84ca00b80c20d18279064c57e47e8192100802e15380c1100d2d210080264b0802e03083460d0878a3cb813e1709f5e9dc927e4a1a632497419315f91fa4b4840200992c200b80c20d1833e0d085be0f6878a3cb813e7d7a77206445bf00b80c20d1833e0d0ab7e1b286ba064d25e064928515fc40200992c24b48ade00b80c20cf8342175841a3048c56317813e4a78f2e32a8f05153c3460cf9741132cf5a338449f00b80c22df83460cf8b626c28f62338440300b80c20d1833e8d643cfa4c832e61c413f0f3801a100987e04f986e00992ca127980a2bda11a7de8f120c79482798821226a9826618987a6148a7a27c87c645697c62869f51127c13e7dc986d100c13ea66986d0c5cb528fd416b99d80c104fc13e60281fe0c9958d04fc94a006813e3c4802e03092ca61e899aa4c8ade5fa96b6a86939a4258e8a19297c65638df65d7816a40690123ef9142a798ec607e8172327983e43b985104fc94a006987a00b80c24b281fe56383165fa813e618a2569f8983e904982504fc01a) (ReplayFast.packedGroup 6 0x3445c311a85c1030c82e030468311a8681194c652030466f19b80c122ac8aa03049cb8e480c10a6c29a030499326480c1239c8e6030400f00380c100bc02e030433b11a8339181c606030425b09680c1269c46a954453311a8531235c46a235499b11aa6b5263c46a7ca498b7da80c1156c55a030497f11a9ea525cc46a7e4496b84b80c1257e14e030480b11a8809256c46a6fb494b11aab5d251c46a7f3492f11a9c0d246c46a9c848ef11aa145238c46a82c48bf11aa8c1229c46a7a548a396c80c1227c46a7ae489b11aaa9d225c46aa7648939b480c1222e2c2030488711a8c95218e8ae030485fa4880c1210c46a9d348179a380c11fac46a99b47cf11aa5350e9c3a603047ab11aa4851e4c46a908478b11aa3551ddc46a42f477311a91011dbc46a79e475733280c11d4c46a7a7449b12680c1125c496030443f10f80c1111c446030443b10e80c10dac46a0da436f11a836d115c46a115473333580c11bec46a33b446311a84611b7ccda03046cf33480c1129c4a6030466311a866110dc436030444311080c11a6c4327a1459309b89521739f5281086cd053cb0243b8996219814e31e8ff5053cb0243b8996164a0b2053460f0a982e209e80020318b020b98aca87080690d4db3e0d49d25171c00200b8b0217680c63d18f5e005860e1a690e67c88b9a17188d223388369a8469b6228322526445b176801600ba5ee00080c62c0845a183868ba3091023229afa313a915116c27a093824aa76845a43984a22d588d223388361ee43ab09e83ad0e1c46a0e143670d983a9084ccb2564401b006821119bc01a25a465b00689c9188c01a9b34617006a171184c01a90146030068a29065c01a0654397006839517cc01aa1645d3006945116ec01a3f445b7006a41516cc01a1b7431b006831916bc01a8cc458f0068e9d157c01a326455b006a3a9154c01a7fc454f0068e2d148c01a5b7451f00696c5145c01aae44507006a22d139c01a4b344e30069fe1136c01a42544cf006aab9130c01aabb44bb0068d1512cc01a9ab44a3006a90d127c01aa85448f0068c2d122c01aa934473006a011114c01a895444b006a1c910cc01a9a0442700691250ffc01a8f643ef006a1fd0f9c01a83e43cf006a0390ebc01a7df430700690e908ec01a80a422f0069fe501ac01a78d40630069e41017c01a2e3403f006803d00ec2e29d3a135007cc222184017176801a00b806a08f824a09e80169069e368c5806233a802e0f380c1005e41a006806a009827a87f824e0c1801e00b80c27df8016000a3b2017887604d84e600e405f006806a09e80160009f7e0b6a1fe092823e0c1801e00b805e170823a08b86d2083814236e8db64648e7908bc02e17080029c0822e03f875d08bc02e03087463d394fa4e9405f006806a09e9f7e092802e030805e139813211d83ae440405f006806a09e8016000a3b2009a1fe092824e08f8306007802e030a8c211d842e08389ae00ec22658c961a53f962e588962a58980669044017006806a09e9f7e093886e00ea3b2005403b01a82de009824a0938306007802e03080c643b96e62348faa1ee84762d5805e116803a58c961a58b813e58a8a7608b406b00682a60369cee01a8026127a13901ac01a0a980da8309cee80d8306007802e030827a7e6a03e0b880023d69bde1e480fe39b806a0fb919213385610c1c6560f982e1018c74e1d8802e0c1a6fa7839f9a120806213943e7195876208fa9eaa1f802e0308f5a33aa41a0f3c48a1209f9a10b84e50ebcb52041a25a006a20608f810600b80d2139a8ee8e8435b2d8a8710c3c02e9ad401f17683be00b9f9a007406304caa99015dd5274284926d140433bb9389007c01e00b80c212280560ef802e954804201883deab483ad018ccea954889a2eba0e6318404300b805633aa552007874e0ef86ca90683b60f79fce2268bae3f98c622df8c820a8851e4c38359007c01a007874609e83be00b9eee0158062030a87e8958b0201084764399c0e23496e608180f291c87ba0f784ee343401f006827a0ef802e7bb805601880c2031830e0f7a87e8958b0211d90e64aa88d25b9820603680f280f87ba0a1801e785aae10c3c056031827a0ef802e7bb8062006802e030a87e8958b0211d90e623496e6380824a0d840570c38055007cb522d5846200783b50e1d06e0ea435b09886d1015cf5a9af844a015421b4c983c2293847270e405700683be1768f5a243a41a73283b60f78c5230f99f609e90a200b80c203f9c82180806a1fa9c0e081820e03c8fde36d9e360158a4e1239cf60f09c55015c02e43985da6ff99ea6fe835a96680569979bca81baa460868b4a3e78dda3fe84321559be10d6c01a7df9ea20a184527fca2990c1c74600b80c28d6848a3208dba7ecaa990a0c4ba12c40330068b0200c42731fb8c6103dc4e2a2295cd031c65600b80c67f38c8201087467ca80020308b023e680f65cb82da4c993a6722855209c85f267f99fa8514273)))) (q (q (q (ReplayFast.packedGroup 6 0xb5c2d208481a60008f5a03f82fa0b59bde1c742d700b880a1519d2d0b4c00203f8f5a00b81a60849e5e0b482d60c4834e1758c561d7895a371850a95e434f00b889e2299d2e1d08e790c4c2d600080fe3d6856200b42d708481a60009e5e0b480fe3d6802e32782d61e483120d39d2e1d084ee0f6434f3d6974200b42d700b85d617082d50c4c63e58f963a9c39c422b7a6410b5cf5a00b85d6315841a1d784ee5d042d31a586a65f340ff0008f5a00b81a609e832203f801623a4003069813e00580023cb8a8d000c2d600580022c0802e00985da03182d21a285610b5c0160008b0200b81a600987461d280c60b4845a1a2835209285c50b4e59a09a860d084c1665f481a607ec0160c89465073c52a37d84e1059c1660be81a5059c32605941a707f816709e802656281ce07e81a609b816619882c238a85ce16582d637da61e56182124f88952906a0427c89f5255e80f208c83ae85082d10b5c1ce09b8e2a069816619885ce16582c207e8026562aa3e173826e09e848a254a41a8109f227d4958655e80f20eb8c260b4d57e1c396f2a4941670698026a8f81ce1738e2a059959609b81a607e9592009958a09e863e122a0427c89f52561957aa5d823229d808e8508df655fa0065828f65059d59206e95723a281ce09b81fa009958a2b7827a18f82124f8848a5618a76059813e420957e19e90ca4339146417a3ce3b08df632785ce7c890ee452a04202f9582304a0a255e416708493e2073826e09e848a38ea99e173851e3cfa5aa059ab7616642130699576009a63d004ce3a2c7826e09ea99e173851e3cfa5aa8858d128019f966ea801290b41a756481ce009958a195957200ba42a00595864f88a760699bde04f41fb56481ce009958a3cd8f1a55da1ce56541cf0848026562827a0738f1207e95922738f2e3c6813e56580ffa67a77297685da480939a22780fe14841fb009958a55d8f3656441cf009958a18f831200595924f88ade19595720b5959607e82d2987a83237d957a8f38a7e07342d30b595960848312564802656280164f8865655c958629d81a604f8f4e9dca5daa6785da22982d253f42d70c4865655c8212564956e3869ca284c916645c9146435a6ba0b5957d0c4d56e009958a09e9576a8f8312114a7e2844957e07e957a0b08ada5658a7e258957242d92b90c4d576084802656295860c4813e0d3959607e959219882c20539582255839e33d8d022c29545053e906053434f15395910c4c02656295862b5957655b863e0c48df60d395967d295910d3c31207e89c6a2094fe55d956e16a81fa37d802656295862b5821218f86620b08e223cfa706836a19e5518232199837e0d3a30d0c4d57609e8312564854e5658e223cfa19e17f84e1153c21255ba4463a09166451a362153957d0c4c662084d56e009958a18f802e55d81ba564957242d8ade3cd8e8a084957e2c0854e565867a43290de451903a8f38ec237d8c9e9878e22534a83e560831204f88a2271a3b23cf8faa26243139879586009958a09e863e8c394fe177845e39c9546304831119ec02600b827a19e9586114aa3d19ec02e55d8b02009958a5648f3609ea56e24d94d219e934283388ce836958221b823e25583cea14813d19ec02e55d8026534958a5648f362b7873286f813e80595790b5cb023a280265628ade18f8c22451a3ce3b08df6327a61e0b59585153cb02009958a3cd8ade18fa4467d2916645c8df63089146435a61ea52958632782d729da56e24d9342232a8e20b9421300b9576564956e21f821207e90c69a1959507ec026562957e2b6827a18f81fa00b957606e959255c8f3608490ca451a3ce8e08df604f8e223cf8e6a1398e6e34a82d5084c026562802e55d95923cd827a23f957a084a7e28ec95861ab813d084c02600baa3d07ec21219581f9084d57e19e8212153467b55b813e3888026562896e55d8f3a2268b1e18f9592198832a0b093e22938a5e560a2e6551867a1cf903684490d695b9585297c026562896e3ce863e2979546a598cf600d926a28da8c64454a5f19e8d021cfa4e249a4a4f009958a09e85a616a94fe041a1128819b0690695861179ea20e7954621d8d02560454f55d889a55f956e3cf9516713a582199958233d959215385aaa6794fd153c0265628f3618fa0521cf8df64099c5241ca23655e41fb55c95923a2800255f863e388939a37d81fa455909a15395864d8957a176a2cd153ce223d3827a3828e0615383061d0a21128fdb960759b41118cc8e1184a3b2f19f3528ac55a2344a272f1882d288c5529814a1b303805d283cc8e3584a071e488c918ec0263e998710fac3ea5d197f660497ae33c97fd143c9c6085a84223290e291c8dca143850218e866212b9eb2a378fa91c3c4522c0826e7c885ce7d4a04203699c20eb41af42987c206b446b0ada0fe878a3ae1c381aa0eb414f11a814d1a2c46a1a2436711a836509fc46a09f482f11a9edd0d6c46a0d6403b11a8039034c46a) (ReplayFast.packedGroup 6 0xc088fa817412b0008036051813e18e8e223c481fe09e8012a238ace3a4853e0c184e204a8d2e371a112a53412b00081fe00d8f12051813e18e8012a67870a04a4013a678e222c7827a2ec8d9609b85ce824a0060048d121229baa9404147000802600d80c791f980502de23602d90763aba69d00dc036009800200b9872051813e32a8166069aaca16980c675841a7059800200981fe56286565f986960dd96b65f0416700b8026000814604f987232a87461d280c60e09d25051cf5a176875e009800205198760dd81fe56286560059bde059871d051c00200981fe56286565f9801651f803600b987298d8f4e5f08696051975a1b69d2d00dc036069412b00080265f097e65d686928be84d100dc6560058026000803600b98720cb97e651f812a5d681466f797c104ac026000803661d98720cb83763c4812a059c7427978026000947e5f99c821d0800200997c209782b218f8166016901a3ef83020769b226cd9b3213b85566c741670599cca00080265f0802e10a84764c9a426645855608496320a68db6033a51a0869be10a6c166a69856a1ca835e8774213315a23e0938ba1059c02e243895a8779e7504acf129af4037873800200997e600b987209e97c2005947e05184da5d640030698002059802618f82fa195aa3e60381ba2b7803660497f23a0812a084829a5eb86b27e09166451a94a3278cb232a97fa04fa84a9d783510a6c27a0b0a1120099f5221ea3fa08f824a1828f661b4a649084c12a00082c2844821238a85ce7c8826e98b8b31084c16660398123a097f200082c2844980229d89f22b781ba18f97ae7e0915a45987c2451a94a3278cb232a97fa04f8b02a3fa1620fa412b059980e5fc80020b0a1122b781ba17f812a1b88e2a1739f2209ba62e2be859904ad80e6048e820be863e5eb871a7e09166451a94a3278cb232a97fa143813d00dc16600082fa1958026a8f980e06e812a00d86ea084403738882c28449802af1a2623cf8cf604f8a76603833200d89565fe814e5ff421300081ba226816660382c28448ade18f86f25d1821204f8caa0a682ce9b6814e5ff895623c42cf00081ba32a81660b0a1126008a7618f82ce34097fe43b97fa903896e43290d213591228b298dd0b3ccaa29d833200d9a5a25597fa93197fd0a6c13e6038caa3888b1e6008a7633d8eee91288e200d9a5e0b397f9084c16600086f25d197ae3cfa99e587943a491412b3888f123cb8b2a9b09f02af1a9b604f97465eb866633d8d2aa67825e5ff961e05c9b163fc8fbe3dea3c503fe75e2344003059827a009821206982fa00080fe60486a604a98022bfaa3e093a61e114a7e284483627d4a20a381904e816980e53a8e5e398961e5fc9ad904ac002059821206980fe604812a5fe829a04f8a7627c8e8e0ac82fa009aa3e06b97fe0b5a9d106bcad629d89f260482fa2c189ae16097461c582d25eb8e1a06ba2de0b5d7f260341af386825e45981ae45a42d31739f527c8a62e08f865d0a6cad629d89f21a98e8e0ac8b067b48f220c8896e80990c651aa3be5ff9f8a42b8e1a8ae88565eb974685e9f524c697f504ac166000812a60341cf3c889560bf907904acb0200081a60be827a0098662a8f812a04f8732a10a8521819e8e02683ae0b9412b06982fa00980020848ad605980fe60497f2a8f8b0229d89f21a98e8e2c18d660a682d23d9877a1648a125eb82320979f82386915a83691722a687c22b2837a24d9c865ff40ff00081a60be8212059802618f80fe3c48f3e04f980e2b781ce60089f229d90825fe8b02a8f829a0b4877a284812aa4042d3059863e29d90825fe8b0227c8e8a2b79fd25ff895695b90c6432a27245188568808ec10a6ce8a2b7816618f908a308909289c90ca45388568058ec25fd8c9e5b9412b37e8dfe059863e29d90825fe8b0227c8e8a2b78f124a382b209e82322829f520d8a0da88297ae39982ba0af961e1a583ce6a3a8565fda01643190ce072901289c905ea7985fa31c812a0e641cf2b7816609e863e9878df68f39156435a0169f897f503fce22000816609e80fe6038f2e04f81ce6008e0a2bf824e9878e061f2a65a96041cf00080fe059980e3cb813e198821206982fa09e8026a8f829a8ec97fa5fd80665ff815334a84ce8fb40ff073813e03f80020698212059980e19882d2997951638882b2059863e9978efe1448d4a5ff8322054946a5fe820683680f2036a8f10b4c16609e863e0b6823e092824e6008a760c8908251a97fa1b4855e10ea925073c0fe09e8d2ea5884ce3a48dc6139a94e093a65d03fc0fe08481a605980025d1869e0ac82fa09e802618faa3e60386622b78e8a8ec829a5fd97fa23f90c6432901245185f6073a3cd03fce2200081a60be8212059827a009863e04faa3e164870a603aa925458aaa2b38e96997ab36844823e600a44a29d8d564208506247a2225fe40030b4800203f821200ba7720ce8f5a9b283490b4c00203f82d23d682d6159802d)) (q (ReplayFast.packedGroup 6 0x9e8f2e90390c64329072007835255d97f68e797fe00d89a28a5a0d50d4ca7604f8f2e90390d24488ca600090ca007896e07f829a3648d9a3408c120c9957a7b095810a6c29a51280165d181fe55183520c997590d4c27a0a6944a000801a5d5a8aa7fea11aa66a15a04f974e26a97665d297625d4a5e6444429b0d4829a5d643537dc974663d831e551429b0a681fe5d18326551429b0a681fe551429b0c88016512415f7138ac63cf8d2a23089220578299004e93a004434f3c7857d024cb56024429319a82910d2cf1a2a6433ba8782fd0ccc10aa15432f235802d0c4c47612b42ff8d684a50bec57a8c842df03c80da0b6c06a0bb419712c83ee7d68266784861615c82e217f81950b3c91a14c429f2c48fb10a6c5ba16d41bb1df81b9097c3ca6a2425312088428d6424f84599c21a0876e28141432bba15504dc09a10b408b0229aa60509a6d022c136022422f2468499086cb920e24213819a1ee95541bb24e9de9069c3d66a741676919a4a16141531778e71053c22e3c341470ef9a7a68a99ce16141430779a6104dc1e628f408b0229b9504ac24a0eb9136145412722e9e25040c2068a440d32e9820269e408f08ea965016cf3e054403704289a21f49ec231088463999705000c026000803660181fe534805a16980020098036601827a90680d262f826e38aa25a8139f5281080be61782320b783ae608a976040808e3048c3e2eb829e04f408f000802601685a69068126034812a0ec803660198be813985e09ba0426088a7a61c8ae67d4823238a863e39c8e7637d8f120238a1661d909296a86fe453813e21e8eba7ad8caa06e4103000802601685a69068126034812a0ec803660198be813985e09ba0426088a7a7d4823238a987218f810239c8e7637d8e0ea608f120238de221e9876142a7b9040c002009805a169803660180d262fa25a03c9f5208f827a906812604a83b21b4826e810982208ca04e61780be3048c62a10820e040983904ac126009800200d980601680d262f9f5208f85a689680f209ba0428138e2a07f827a166859eadd85fe7ada7424528b5a318801236f85f21c541270008026016803660180d262f9f52169a04e09b876a24540d301685a6882824e0348b522ea40d38828126041805a169827a117a62e90683ba0344127009800200d980609e805a169a41a88283ae0b7824a093a62e5f089520988a6e117975a04181fe56281ba49d82065f99afa058850604d8baaa79984e1288fba3f0822e41f917661d863a152405b000802607f958a00d980609e81465f9867201694d2198812658c845e25485de88292762e7975a1c28a6e0939afa1258baa72a83ba82e4127009800200d980607f863e56281465f9867204a812604f873e000802600d980607f863e56281465f986720ac812a01697c253498723a2827a409902a07290127e29146a7985f680c816214a9876a1084e29809839049c026000803660181fe18f958a05197e619c82b204a805a5f094d261c8e8a2c492be09ea30e409902a40b81ca4049146417a9e617d85fa8e0812614b983a2c0845261789f22b982522428c6a3b0885632788ce5b988d224d98221de8c1629e838d016c00200981fe5628036601805a0c7947d016c05a04f800200985ce38a826e07f958a00d980605197e619c812a09e863e98b848a8109f227d49632617982202fa97608c8a7a305a33e1cf983a40b870e7f4905e24da082613405b000802605180120169875004cf3e004405b04a863e000802600d980607f958a05197e619c873e4099f8a40481ca40a85ce0ac8b1209e8e8e3b5805a5348a4a10a9f52813a41a0c083ae0b6985e61c81620508856094414704a800200981fe5628036601863e06e82c261c814609b85ce053975a1a1873e409902a7e29146059813ea4e98760c78e8251fa3629f1a112810983a196984d059c00200981fe5628036601814e5d6868605185ce61c81ba04a863e32a857e814987637d86ea9fd914a9c99d7d053c002009814609b8e2a173859600d980606e81fe562827a1b88536053868e61d86026be9325053c1461b885ce7394147009800200d980661c812a07f958a09e863e5f0867e051814e04fa70661da44645d903a534a30e1179631053c146000802607f958a5f08036601867e61c82c206e812a09e863e32a873e534902640c9f8a448a03261d8e228b9a9666138cf69598d8e24d89422538c1260e9822857a0da042823e7fa4147000802607f958a5f0825e00d980619f98720b081ba04a827a18f975a0c7947e1cfa112409902a61781ca3f89f8a4518ae680c98762c78e9a051813e32a8ec22a5830205c984e053a6da0599632254a20a296826a21d9ea1059c3be0df9a0668b858671541473a6800200981fe5628036601867e368a99e7138cf658c984e05c9b1504ac00200981fe5628036601814604f863aa67963204aa93a3a68da29c197c27138cf65dc975a097984e8be817213a8ff23fa8fbe3de9002) (ReplayFast.packedGroup 6 0x51da7a051858694381e26774037009823606b85de00d43cb394a1dd08dcaf6796a6da09e802608d836603982750f1c3ae09a80e641242d70b59b410c2c6229b7803d0b2e9ea096419f0b2819e0c243b30c79511023c6f20b0844e023425f0979c6a0f19ad1097c3e2097439b0e69c250e7c31e0ca950d0e6dbe60f59a7d0e3d9460c895cd0e2d9d6684848667a4383000a3150dfc722056437b2b0913601a437700080450dbd9d6684849268b42f300082f10d8d9fa675847a684435f00b8353004a6d90d2c00200b82520c1c0020b842d774184867024193064825903fcaf60b5873503cc88603c80fd0c0cb028c582d784582be11542d33209f350abe75a0db42a30b8a31601b8069096cb020b642372bd80262c5a11612d82ee2b081cb22188967cb845500dcaf60bba1160af803506bc27a057c2a2046c26a09d40fb2bc8b39004c30600440f35008971030c05223d9b51019e3de5f9404b21082e100dc3861a040130308012ab09805004c0120748159004c0c20d7812e030835e0d89806004835209e80365ff89ae05782d500dc0c20d7836260180123c48352000827a60397f201297fa006980200da2d68ec97d201997f5012c0c20d7836260180125fc80020118f120d489c62c0a8265f4864a0968d2e21740130d780c2603801203c835e0d480c2000804a6048f4a60182d26008036a0997f9012c0f20a6835e0d480c23a0804a27589ae27198065ff85765fe404b0d78352030800209e804a0069801012c35e0308e8203c829a0d8980606b95761ad80020d48012a0997faab197fe2c6827a0dd97ae38a804a314a0d203e8c421f480e2109a08e00f404b030835e3a0836260181ae55d8002004a8265fe8a7603c829a1adaac65ff92964a397f663787f6258a14230990c6433834a08c81ca7e2905e2928a423858eda2038cf6341804a0468b4e0588f760c082ae08d437729d89f203c829a1ad8ade3a0835e0d480c2386915a45787c2258a1625fd41af00480f20a6835e0d480c200086e681c92425eb97fe82197f9004c35e0d480c2004a8aa6014013030835e5f480f20a681fe55d869e06b98123cf8012a6797ae1c2961e0df9a5106bc35e03082d26008a7606b42d30d4800209e801906bc35e03c80c25f481fe3b3871655d835227c8ad606b82d25ff83765eb40f3030835e0d898060d4800209e80f25eb837a0b0a0c69c1a31655d98125fe86b2386801a8ec97f610189620d2980d0dec0c20d797d203c97ae0d898060d4800209e81fe006858255d98025ff89f229d8ad60dd981234b84e63cfa9621338de2a53a38d0ddc6962c18e1a825a6920de917103cc0c20d783626018352000827a96a8702604957603c97d23a382b200685827c898025ff82de27c8a762c0a9d25fe40f30d4800209e86e27c89f520b780f2036823e2aa84b90d8e8aa0d4435f0058353030946a0c1c002428429f04c89710a4d85619197dd09bc1fe564415b2c98159030c0c2ab0824f1c8815b07faa3d046c2c224a8aa60bc40c3000815a0b0a31609e801aa2a81fe0308722093826e617983a61ca3b29d9811a608864e918426f0c9826d046c2c209e811a205824a08f8a9e2a88aaa0ce84420f385160eb9f220819f160be862d09bc00205682c28c5827a006a8aa07f80c2565958a561957e09ba3b255e426f3ca87f685090c608c9f8a7d4956e9119591093c00207f80c209e81061c8845e1779f221c68725056c1fe030800209e815a1c8845e17782131c58725056eac2084815a0938326030800209e963261d801a61798720a782925f0826e1739f227d4a0420b782326088b0260ea6ba82ba32d0a7c212093832661c864609e8002006985e19c81fe0308722257a3b20b8983a9d99822092823e1df9d8e1c58652239424f084815a07f80c2000827a56594feab0801a5629586093895e8ec82e255f931a55e424f000827a0a4956e09b85ce7c8a0420b7959255e8b02904957d056c0c20008f122d080461918159084c1fe55caac205cc3265f940c30308172ab0987105cc012a6680c2a678f3e38880021b08172af1a9b69c190fe0a6a2fa7164173000a99a1b081fe1c8aa3e030a99e58c8f3e388827aa2397e62aa8ace3a48646acd82de0c19ff670840c307f80c1034c64e19097ed030c0c22c994d1030c1fe05c800209e80d20c980c105cc00209e87060c98212030d57e05c80c1084c0022c987061b0832609e801a5618d2e8ec957a3098df613941730068b0227184c6a32824d034cb26000827a0c9801a00d958502dcace2aa805b00082ed00dcb1e0a6827a00581fe00d835255d80b638880123cf805aa6797ae2a097fe58786aa0df817224f9c7271f9b861c284c20848e6a9ba80d102dc0160d480360a68002011980e3c4801607f95762b889f209e8eaa388801201697ae5ff8172216829e5f4a9b633d80b68ec97f50d4c03600083261b081fe2c7829a0048f3ea67956e2a0924653f4037089813e07f801629d887e0a68002))) (q (q (ReplayFast.packedGroup 6 0x846d120c002593447f000888911ec0029d94477000872511ac00248343ff00083fd018c00201844670009dad117c002740445b0009bad115c00274444530009a11113c002764442b0009a0d102c00218c44070009d09100c00271143fb0009d050fdc0026d543ef0009abd0fac0026ce43d30009a990e1c00218d4367000862509bc00272441fb0009a15019c00276d40530009ac5011c002746402f000802e1af85d60d94017000802e00580660118052000802e0109b2d014c3d20e140170108002005802e07e864a01441fb07e81fe55c401709b80162a3413b00081390f8c00228e930231e8c7e67683622b4413b04e89190a9c2a66ab43db0009d061249b410dbc0020db421b4c882190f5da9273343d3010937d0f3c86e9e541af1d6a12606b4263098803d0bfc0020bf43b309e82cb00082c90e6c0026cb42ef32086f90b8c0020b882ee2a89051030c002030436b000965500dc00200d8dce371848e277434f000ab09096c002096434b1fba5690cbc002641430f0009d0d0c0c002490427f000827d0b5c0021d842c700082d509dca5609d41cb2ab8ac20b081c90acc19230f8c560da4283000a759094e1da1fd421b0869d5908dc18a026a5067b1421b7588d6a7594193000828105ddd065b39d1105cc722009411f05c957103fc00201440c703f8f3a03141037dc802503fd80e3cb9805025d7d2192980d015c0566b39dc22009dcd015c0566b2880677140571ff8871010c04200082520c38281010c5d60ef81020d28002094802e1d382b21f383f601084be13e84fe0649f72037810e047802e04087ce0948002015809603f84926bb821a6c74097000802e04087ce09480560839b9a715809604f89c67a68b9674e411f074803635982c601582366d29b9a7159d5e04780961378fd63e5817623682a22764193000874e0d2804213f86ca13e86be04082b20fd802e1f382527ed80560b89f120648302057823735a823674443036e69b4a73781da525855671542371248235064c00200b815e32a9d0e6e69b4a7159cde19281da155948d03fdc466e3821a743404304082b201c802e1f3800204480e606487523d6800200b834a00580fe1d3825227b80420b1813d0acc0020948281040c002094828200b800204085d6266410300581010a9c4926984103040802e2ee87720a9410304080021d386660d2842a00b8f1210883d20c086da13e86ca1b586be1a893fe50593da50693fa19282b21cea0950c0c02e0abc0020d9410300b80020408bba0fe82ad040c34a000874e13b802e0c0834a000874e13b802e03f834a000874e094832e04082eb0b18dca04f41030d280021d382ea00b84ee221832e3d681010bac02e24b86ba1dd42e7726847e7414253000835e00b82e28c58b020b08ac22ad8ace25282510b3dc9a11e9b410a5cb020bba1160af822d09dca5227f8a19097c32a57b423735a9b4d084c1060f2815106be4d254141a70b08b02163419f2ed9e4d05bc06a0b941670bea241057c01204f41470008481046c666a71890102ec4a69a2828100dc33e0d184b5009df7a846a99a2bd80262c59e5a00d827a28c815e17785ce3998e52397823605980ba100853a01387120bb82e29b882762b08ace0af82ba092828a891855e29c9ee27bc87e606b811a0b3855a2349eb205b8146597416f0978399046c0260ce40bb2bd802684580ba0af873502ec27a046815e1738166a66871201380ba09e823600d8296092823e15786c651a416705785ce09e8036a668af60099f42099819e11a40bb05785cea6680ba53a873502ec736057827a7de8e5208d8e5e39985ce177a99a2bd9e5a04f82c201382760ae82be0b08ac209e8a32a6680262c5800a09a8a721f880ba7bc816e059959653f957255bab5619d4167059825e3059c267659dda7b38eb2774416758f961658b961a1629629057e99a2bd9e5a09e813e7de80262c5a1160bb98f60b882762b082be09a8b9eaaaa41a04a849e38a8e4e53a804e05981a6084815e30593f60c794fd084c04e51a961e3059b620769bb5069d7f605bd6225f5982e5ec864619d416760a804e603815e3059639057c026765872e75e41470ec941500dc0362bd9e5a7dea99a009813e63d815e05981a600280e6028814638a8e4e2f9961e1ca83de7b2938a7a0a1162404147a668af6796827a057816600982de06980e602880ea02998f605180362c591362ae99de05b89324e28f72102961d069c27a09d415f09e8036057416763d8036a6680261cd82c208441472bd802699ca77500dc146a6685de1739f7a00d82363998b1607f871a9679d220699a1e1619c49051c5de2bd9e5a04f8036169963aa668af60a6963e0d3864e19188165864037177961e7de8236a668af6796813e39985ce177a11a051946a26a9ffa63d8d5a0ba80361c6881601381667759ad60f59c6d08dc0266c641477de85de39985ce2bd80262c581469d69eca99c8b5684584660ce41af00887e27bc89e1) (ReplayFast.packedGroup 6 0x2b3897d01bc84a00940530c1810201483760308192025878a22f87720f282121039c1d014c05201282fd014c176014806e0328bc20b4406f01493020258052036806e065845211a851204e81273a682c20494197014a6d9036c05202580fe01bc9c29b6405305d809601b819627480da27580260dd839a7a68051065c20a1ea8dd101bc1760258dba03281ce01b417702582163208db625140970f4809605c40db22d8db636e80d9042c9b600940db26d89be06e8025035cee614440d30348455025c1ee0fa406f08280962f082ed00dc01200d827a01b80da0a8810a06580d604083061448e2206d8e720dc81767be819106de8b604dc1922ef837d01bc33a0c1803601b810208f828604d9e5615841b30048511065c33a05980d60c180360659dca064991609e8c82154806e0a18e6e39da9ca68d8e45065c0d600d83067728192645827a0ce8c82154806e04280da0b7823e0a18e7610ba1d20834167040802d035c4ce00dc10209e830608181662c882b601683822a885960ce813208f824a84083ae06d8612186847e7c5829e1218e1e3898e521118a0e19b8036065817100dc1d200d802e27980d66dd40371b38035059c59608d820609e83060ce813205981b20eb4237165820602d810209e830608f824a0a2833a04c861e10b80b205984fa140855e05c86c60e782e208d82fa7c88e2201342fb3c385a2013423718782fa1fc9d9e08d42e30c1848e0b084ca2a782fa0b84167081830608f824a0ce842e02c829e128848e0b08a9e0b8816615984c9128c4a276eaa290abcdba144429f0ab829e064447f24b847d166ce7a7c78511165c33a081813209e830673a83ad148e1061444207081852115fd72213c85231a88171139ce221444407109aa850e7c39e15f405301484e5034cd6a10140cb21480ca009401703480150dfc1929c682fd05cc52205c837e51f45933cc815d0dfc37e148458f1f48025162c1ce1cc425b32a825913ac93625984e9161c5020bf45832c793421d5823a29c43c376283c271e409737287aa05140170058095046c016046457f00596710e3c0160e340f700580f5068c016068404f005804d06bc01606b457b005a64d15dc01663945730058c6d159c0162f94563005aa3d156c01694f455700597f9153c016648454b00597fd151c01664b453f005993914ec01664d4537005961d14cc016542452f005965114ac0165f445230059469147c01660045170059805144c0163d9450f0059951136c0161c544c700595c511ec01656a43f300595750ccc0161c2432f00587110a6c016604424f005978d089c01665141cf0e08aae2b08ab62b381ce9d782fe0b08949073e75e06441bb0dd84c5056c10a009412f7de812e06e81ce0c981fe55f8b021238159073c1ba7de812e60e8b0212397e661c864603f41bb0d39f7a06e81ce613887e04b824e00b985e136a2da009847a1df9d3d073c1ba7de812e093802e0c981fe057896e21f834e073a56e4329582136a2da0078025073c1fe56141bb05788da21f9f7a04b824e004827a073830607f801a136822608f958a61781ba0428bca0fc8299096c64e0c341cf04b83267de81ce0168aaa2bf81fe04b832605789427de802e5649586907a56e56590d287e912233d8629073c2b60b0815bad580fd04bc016056812d06ec02e00989da11e81b9056c0167de9806056802e09e801a136980209697fa07397fe8b680260cba141073c0167de9806056827a006980229d802e057825a5fea40e43190722b589f221681ce8e798120a6a6c2603a2725f4425b0059f7a601815a136827a0e0825a2b08ab60ae82be09aa41a1439ef229c8e560cc450f0059f7a601827a0568b020b7802e136825a09a904a58783820af82ba006815e009a22225e8c165ff87c6a25855e0a6450b2148025044c112009450721984eb8978025139c4c636e80c9138c14634682fd137c27a06544d70058d663d980fd009c01600984d613744ab1f784a9137c0165fd44db0928305135d8220c9837e09e819655e405336c8db6014446701c8191019c43a0bf405311980521ff80650cec33a0a082fd0c6c2b60c643730dc8305018c2c2018420f5b2820d0f6c0160f6802659143db00596420f6832654043db005964247f832a06593f90d7c3da75142d7005a515031cafe1234043792831100bc016031815d005c0429af82d67dc8016a1f835e00b819105dcb56aa240030008175032c002032429700082950b9c0020b942f700082f502ec00202e438b00083890d8c0020d844d300099d90b6c0020b6408f000808d0a8c0020a844cf0009b190b7c0020b744cb0008fd9012c002012403b0008039131c00252944c3000a67112fc00221844bb00084c9007c002007401b000801912dc0029b844b3000868112bc00222a44a7000a71d128c002272449f0008991003c00200342230008221125c00269c402b0008029124c00225a448f000a1150cec0020ce448b00096b9121c0024c7446f)) (q (ReplayFast.packedGroup 6 0x8c08202b80ca0538022146970e149843a091818a064830601f84329a9a47215781e905bd1a205b42470538022224824602b8396125811e0bb8535091c08206482460538022224851a10e852602b80ca0d3856291c855e0a5873201f8a662fc813e09ca65e3c3898215b804e7474297158855e848800a06f424784080230538022075c08209781ce02082fe0d180ae032807691c87be0ba82761cca11a0ba8076032802e0918552144837a2c78eea22b402307380762bf8082019825e09e802200f80a602780ae032827a8448ab628841cf02082fe02b84fa022414f02080ae05381af01d81ab0bf84f2022414f0d080ae032808246882fe13c814e05b80a2022414f02080660d080360e483ad034c23a05340cb2f08bb60ba40af02082f612184a202b82fe15f860502bc0ae2bd84c202085fa123a7620bf40af17e82f602b84ae22d8bc2020837d02bc2f6121845203288b60858dba128808203482fe04c81c202b8605034c02e9ff40cb0bd84a2121808218380ca13c8605032c60e0d1843a0bd848602084a2034a7a210f841e03280da0f283e5036c34607340cb18382f612184a202080d210784f612780ca114842e004821624c86122f0851208640d3020849e03484520048215034c08203282f611481d6183843612780da0a5811e12884ae04f81aa14d80d106ac2f6020849e11481d618380da10e834613f8319036c02e12183ca064a7fe36e837d032c2f612880821218452075860e10e8436132847e036834603282160c28afe0b940cb0bd847e13283ee18381d611484a210b84860208d6610f843a10d80da0d1802e2bf81920088dba00f85fe174a7fe9e881aa13e81ae03240db00b84f6140841e0368dae9ff40db04782163528536036431b0c6839d0b9c2e698746132b28aa68d382f1183c0820bf460b997852117fc2fe13ca7fd16dc57e0bf44530bd8452121808213785fe16d82fd17fc2f61288486020860514dc5fe14d46071078035180c1922f0837d14cc07e22c8a1e14c45ff19196390c2caca0ae830915ccace0b082b615c42f717e8bc222d87b60bd856117ec0820644247a61890604f4023008824605b45f71549f1517ac5520de45e70378171020cbd202091a27ac833e13083c60c145cb1bd811d122c3c2017436739c844629c40c315c80c10d6c81228d8819075c3be00d406372683fa736806217240c312285e60d940876a980c207585ea02143130cf835a0c4450b13c81450a2c28a14245e72a185ea1799ca5032db6a70b9de63079ddd015c05603243f70dc83f601b45b71878205129e06604743d710d811d09ac26a16d41eb1168171077c1ea07d9aed075c1de0754057142805626084a60f545f30dc80250a2c9820a245db2fa8271175c10e05c44a719985ea129811d173cdb226f82a5172c5ee04745c79fd811d0d9c36604742fb2bd82f9073c23a073411f04781025f9452b26f813d045d13629c8116112411f047832a14a45c31cc813d11ecade223411f17084de040811e11e45c304097e60c9852916ec18a08145b70dd8a71047d7e6047832a13745ab172810689645a727d80fd0eac58e00941e786c83a9074c1e62ce41170748115168c1d259a45670748565085c1d227941bf07481bd070c1d207041c707481c505cc21605c445b1168171114c45205c410f0438171038c0e205c415b0568171167c9c605c45972708171152c99605c42030808171066c19a05c40df0378171062c18a05c418f0638171060c18205c417f05f8171137c4de05c437b2ad83790a4c29215240972aa80950f3cb020f3408f12e808d072cab607241171fb8115159c7ee27a45631fb87ad157c7ee1ee45331fb87b1009c84e00944cb1e7802512bc99e00944a320c8025121c836009447f1e3802511ac796009445b26e8025114c9a2009444b2098025111c822009442f2078025103cc52009410f04380250fdcc3a00943ef1e680250f2c7a200943c330c80250e5c83a009438720f8025038c0e200940eb03a80250ddc7da00943731f580250cec4b212b41cf0d081cd006c01a05c431f129817a1ba9e050a2c28a6b842fb0099e6205c42ef3178025041c10605c40435358041079c9b200941df0799a6a0779a75079c1e607c9af5075dbb26d781d66b342e744c82f1022c08a082c20a05c42e3051842e08142df0f09c310b6db5223d80450b3c2ce0fe42d70a083090a9c02e0e6417721480260a982d605d9aa50b5c7fa2019aa10a9c8520099d426aa87fe74d429f0a980510a5c8b6a3540e703982c90a2ddf22009de908dc23661342870b99d45097c43e0bf411b04680f508dc15e25ba4a5086c21a05742130b5831e09741a3112a73e0f9417b0b08385015c05614240f705e80f6068417b1d9817a068420f19a869614c40d3034830d073c4ee0e541272c7812506ec33e2c082820b641b70a58029065c4b6231417774c880275040ff7c58431030c3ee0308459036c51203f40c307981d60fd40972af8ab2) (ReplayFast.packedGroup 6 0x688826211b82860cf8bba07581ea0694263012800a0d7816f2eb8261047c37601b40ab02a811d04fc16e04f40433598041053cd6605342d3173813d030c0c204f40d735980d5017c5e201740c7031811d0b2cd66166427335982710b0cd6616842b3359a4e50abcd660c4421735982150a5cd6614842930c7811d0a3c58a04f417b05e811d04dcd6604d40973598095069c1a60474283359837d09fcd6613842770ac813d098cd660b440171788015097cd660c5422f178822d091cd669b6424312e811d08ecd6620b422b1788339003c00e047421f09f811d07acd6626941d7359898d073cd6615d41cb359a251070c48e04741bb3599b1106dcd667aa41af35988ed06acd667be419f359a715065cd668da418b359a70905ac16a04741731788229059cd6679441571788d5d052ce9a047413b3598d55049cd66353411b36c813d042c40a04740f70b0811d03ccd6614440eb1bc811d037c6ee04740db178833102ae0227af80aa070400b0408009032dba20769b5102ec0060c081c5012c5be047400b09e82ca04b804a02b800a023837601b8b02042804a02b84e614483c22c7826a27f8aba28a408f03a83b1002cb0201280ae001808e159886623486de1d5827a0e082ca00285ea2c0804a02b8006023856621988d209e82ca00283820ae8ac213080b612383021d586de00b80ca0ab80ba244862204685721b140cb00285662c6823a06840bb9ff8005023c04a02b8732120404b01281920518b020e08aca0af82c205587e9012c166040808e02e82ae01282fe0e2812604e40bb0e68bc6032408f26f8dba00b81b60e6406b192804d019df7a00b404f0408211001c00600ec3820af8b02123803a12c400700d827a05c804e00d800616e81ba16d841d013c06602b84821d586de0e08ab62b080b62c0848e02e803609e828201a80de03d4007001808e052400700d818a0ef80f202380660bf843606484de165802e21f80da0ab856e013832e6da800670b418b09e817303782a1036c08e03c81920bf8c3627e84922eb827a154818a2c785ae0368171062c08e03c81922eb80660bf849209e854a167845a81d960692f80ee13d85da08e8173399841644d82a103cc08e03c814b2ee833e01980ae00d83820a084821048ac22ad806a1d580f717d820503ccb0202383822b08ab62b382c202e408f019859e165808e03c82fe0a985122c78b02072838a23b819103cc7ce014808e019859e2c080f20f882c200540f32c080f2051408f019859600b859e116814a2ee8b020238a2617680f6051836e15680d679b84620b087720bc408f1f380522ee801600b82c202383e214482d9052c14a064416f1cc8141053c2c64c082cd052cbae17382d20bf414317e88c9045cb0206540f70b68a260e640d3000872a1068535032c2d200a40c336c85faa5b40b3110811d01dc7e20638925019c27a00d817217982a1001c14a001405f030811d00ccb029fea1222198a5202c87de9e2805e04c82be0f3803237b8e9201d811e03d8065028cb021d5886901dcad211c8eea136406775c844e17b9cbd008cc160b7401b02b8082008803e006807606b9a79006c0ae00f8022032808205b801a2c58b1e15a8fc600b827a02880fe397851212f87be0198699006c0ae00f80ca020825e050801a09e8275006c0ae020825e00680ca09e8551006c14e00880ae05b80ca0ef80d20458a722dc8372006855d053c08200f802205083de0a3816d050c0ae05b80ca00880820628b6a0e882fe0ef8142028a7860d0814d062c0ae03280220ef816e020825e0d0855206280a201783b627f8a720198425062ca6a2948c0a034416f02b803e008808206a9a79053c3a6087816d050c08228083a60bf40ff2418dd204f40d329c8116112a5fe1ed819a9fe403f05380ae0328082097827a00f89f627f855e122403f050802e020802202b80ca053818a00f819e2918e5a941825e09e85520bf843a034855e7a180fe02240d302b80ca053818a09e8082097819e008814200f802e29183c2103847e14481d6034419f02b80ca0088142053818a00f8082097827a15482fe10e802e0ef839691c89f6067805e07391360988bed073d9f63999a35067cb6a12f827100fc082097827a0bf843a02b8bf613c805e02280a291c803e0908e0628b418b05380ae032814200b80220ef80820979bf61ef87b627d83c2103818a0d085520178e060738e6620a9a3606741cf0d083be02099d20d98066101418b05380ae03287be6fd814200b8022020a5062918e4e396827a7a180661698089053c14200b802202b808201d807e06b81920738a4636c8609050c02202b80ca020825e053807606b81920bf836a10d814211a80130048cdd050c18a1808142158418b0ef89be2cd813e09c8e6612a9a022538291053c0ae032814e03e87b5053c446020825e02b80ca00883be09e85522c583c201789fe29c8396a6682fe10e843616c8406109832e013a061008c14e00880360208d21))))) (q (q (q (ReplayFast.packedGroup 6 0x182ee01a402b2f180b9003c02aa66800e145402b003806e0698225003c00e00a830602a8126090814a0a480b200fc3c600d402b0c18042003802a08c8b2600b806e07081b22bf81aa035853e850805600cc2ee00d402b01b802a2c9838d00ac0420038c9e2c9802e01b84de84080de09380be00c8545003cb2600a800e0c1807600c803d01dc4a6038802900fc06e0e3400f010802a2c9802e02080f605b832200f9dfa06c80420469b7203a81da00381c66ef402b2c9808e00a8e220708aa22a78306056823e09a824a0b8402b00a801f0108ada2c9802e027801e432402b00a8b2600b807601e80c614e8106026852e05a80fd01dc0422b68b2600b809e432808203d8322001803e77e801e06c84a684484c500ac0422b68b2600b809e4349122432906a020802a0c8800600f81226b781ee9a5403f010806e0258116129850d00ac07a090803e00a84b60c1820a01d81820eb402b00f820a0108ada2c9802e02790ca308816200a81c20c18afe08ca32e153403f00f807b0108ada2c9802e02790ca01b801e0d3853d00fce220908b2605f8b1a00f81c20c181460648aa201e80b2068403f03e80422b68b2600b809e434912200f81c214c830500fc0422c9802e0209aae237803d042c30609e83ae04185b903bc00605740eb05283d603a8109009c112009406f3b38102023402700980ae01b405701b8a8a015a18d023c1b204b404b064814e0308baea8940430128102010404b03b84de012808d03fce222c7830609e80b60708aa204a80b20a48b7605040ef0ca808d012c32601240e707f80e30c883f1026c5de00d4067038811d015c0663928e6239780560498bbe02880fe02b9a36024cbbe00480aaa53a9ca09e80922bf825603982be0de85a6081405706483064ba8bce3978e62026a8b605d9f7a015814501ac006067405708680562448205015cc8e05f83f601580ee01a4067397806506ac10600d41a72bd81c1067c16e02b858e01b415f163816d014c05205740d3034815d065c2ca057418b09c815d001c0060b0815d05fc15e00182b1000c002057416f0578006085416b11e815d059c2960574137057800604d415713a815d053c15e0018281050c00609f815d04fc4d6057413b0018235049c0060d44123778815d046c1220574117001857a05740fb057800607340f31e1815d039c15e00181b5035c0069a940cb00181aa05740c3057800606740bf48f815d02ec15e001819502ac006062815d029e38605740a3057800692e409f805815d026c00644c4097329815d004c006004408f0018555021c942057408325b815d01fc976057406b04e815d015c126057404b001957d010c00660e403f366815d00ec00605782460964033099a282079400f08785ca052800e02a402b0949f9d008c30616e817e0eb401b1758035002c0060b382c61e0835d001c00a03e8032002800600b80222c0801a12d88c60208586032402300f8022014801b00e80320068049008c03e03c8e22008803200e800a006a1963c3402300f80f200c803a002816a02f8032161800a022803e00c80f2352827a388808e133802a039802100ac03e05982fd008c03e00189820c0800a008a77a0f68536083844d008c03e001898200a800a008403f00e826100cc03a098800a001803e00c8982077850602e403300280066d080320769b9500cc006002802a750803e7528d76a7e9a2600e81421d586de09e80ba0c0803100fc03a00281421b7827a01a803e03c80420a8838202780a62b0858100fc06a00f404301580420c1405701a802e00e802a002800602081d60a280f20148055010c02a002807e0ea85f2010407f021800a025807e1578bc23be825d021c0860d28095021c006260827a1e989f601a81ba00e802a0028006028855239a80d601483ce03185a60558085025c02a002817501ac00a03e40533bb80f1012c00a045402b00aa5de00a803f00b800a0019d4e07d9b5100ac05200a80c200f8b02001804a01a8982074406b05b80060028069012c0c200a803e05b8052001800a012806b11b9b961f381e26a9404b00a805200f804a0028006261a3de088405300a806a030803e05b8362014406b2c58b1e03c4053030802a2eb803e025823a2c0804a002800606b83ce0ad80521418982053405300181be026806a014403f002803e0bf80bf020811500fc10202f800a2c084b623180c200a804a03c811a00f808a2fa8d4a072411b1268b02130822902fc00a2c084b6231877a0308c9e3c4802a304800602f8396260835a417911e36640c3002814100ac04a03081f214a802e002828e07a85c20d5822e00a404b012800a04f804a069811a09d41a703d852a0a981a614a802e0b64263002813d07cc52a00b800a0b6813d07ac2d217041a7210a0d9012c1a601241d7002808212688c9069c262069816e001898200288ca11fa472001800a0a7808a07c87aa6d28d726d341a70ab81462eb81d607a836213481a5098c00a0129a26) (ReplayFast.packedGroup 4 0x3c83d2115826e17183ba10083360fa4057010801e02580160c380260048c82030804a081819a05f8031012c3860bf8412062401f007800a0108096005830e009801200e809a2df80ae06580660ff9179007c04202580160c380260048c7e2df80a205f802a0ff917a007402b063a6dd009c04202580160c38bbe2eb801f0268195005c00a00e864604b81b202680fd003c0ee0018025002c04aa668516039800a012a99a0168afe0038516007851d003c00e00d804a00a809a388a99a2c7801a0bb810e02b819608184220248509002c02a00282be0428035003c016003400b2b38aca012a99a00a805600280ee05b8d4a24c84fa841400b015804a00a827a388800a140808a01880720de4063010802a015800a140822213d807e0128e22003813605381922eb8ba60548535002c042015802a01f800a10f8ace012827a388800e84184fa13b808a133837a119807203280d1015c04201f827a00381422d58b6605c806200a804aa66814234e827a0bf82ba0af8aca0b5816d00ac02a012c06e0a6402ba668516061800e00a801704980fa005830d00ac03600a80e2041402b0c1823e092803638885dea66800e01585aa036804a2e7802a0b8405700d80ce)) (q (ReplayFast.packedGroup 3 0x6820202d8306137827a00ba302008823e150817a01780da059400307f8001007c0360448205005c27a04c803e0c140030008211004e142010400f0009871002c00261940070138003001a11a00040070008af6070800a000803a02b8736002804202991423a286462ba82aa010845e10a81fa22083e9000c04202580160c380020328c7e2eb80a200183fa021815604e4003002859202680060058002011805211d4007002801200e80060038035001c0120018031004c03600280420078016025830e03080260048c82012813e0158c1231f80a224d803a0ef82ee05f802a) (ReplayFast.packedGroup 1 0x1020d3802e0008306002800e08c8011000c0020be98f60014003007801600081460508c7600d80aa))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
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
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  intro h16 h24 h26 h70 h76 h78 h88 h90 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u108 := (R u124 (R u107 (R u76 (zu 43 1 [42,59,11] (by decide)) 76) 107) 124)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33631 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1024,(zp true [7,19,31] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1853,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u76 Z182 76),(zb 53 0 (by decide)),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1190,(zp true [14,19,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2025,(zp true [31,35,47] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2797,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z386,(zp true [19,28] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1494,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1494,Z1494⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26) u60 60)⟩,⟨⟨Z750,(zp true [26,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1617,(zp true [21,37,38] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 1 (by decide)),Z35,Z35⟩,⟨Z1076,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z1076,Z1076⟩,⟨(R Z1884 u108 108),(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2666,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z244 u70 70),(zb 61 0 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1304 u90 90),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2052,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z2052,Z2052⟩,⟨Z2831,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z489 76),(zp true [21,47] [16] 1 0 (by decide)),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1521,(zp true [19,26,31] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.1.2.1.2.2.2,(zp false [30,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u124 (zu 59 1 [58,57,63] (by decide)) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1652,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1652,Z1652⟩,⟨(R Z2485 u80 80),(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1105,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1105,Z1105⟩,⟨Z1950,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1950,Z1950⟩,⟨bk113.2.2.1.1.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z330,(zp true [7,21] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1394,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1394,Z1394⟩,⟨Z2068,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2068,Z2068⟩,⟨Z2852,(zp false [27,30,54] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1579,(zp true [21,22,26] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z957,(zp true [37,47] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1754,(zp true [22,31,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 4 (by decide)),Z160,Z160⟩,⟨Z1159,(zp true [7,37,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1990,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1990,Z1990⟩,⟨Z2763,(zp false [20,30,54] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z349,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),Z349,Z349⟩,⟨(R u124 Z1446 124),(zp true [14,31,38] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2090,(zp true [47,55,62] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2887,(zp false [30,33,39] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1601,(zp true [21,26,41] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z991,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1784,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z1784,Z1784⟩,⟨bk113.1.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1031,(zp true [7,19,55] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1860,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),Z1860,Z1860⟩,⟨Z2628,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z187 76),(m.conC 3 (by decide)),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1194,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1194,Z1194⟩,⟨Z2032,(zp true [31,37,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2815,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1500,(zp true [19,22,62] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨Z2177,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [28,37] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,(zp true [21,37,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1084,(zp true [7,22,47] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨(R Z1889 u108 108),(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2671 124),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z270,(zb 61 3 (by decide)),Z270,Z270⟩,⟨Z1361,(zp true [14,22,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2056,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2056,Z2056⟩,⟨Z2835,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z500 76),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1547,(zp true [19,31,41] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u124 (zu 59 1 [58,63,27] (by decide)) 124)⟩,⟨⟨(R Z904 u26 26),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1673 u88 88),(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.1.1.1.2.1,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1115,(zp true [7,26,31] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1962,(zp true [26,28,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z334,(zp true [7,26] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1408,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1408,Z1408⟩,⟨Z2078,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2078,Z2078⟩,⟨(R Z2864 u24 24),(zp false [29,30,39] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u76 Z605 76),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1583,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1583,Z1583⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z968,(zp true [38,47] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1769,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u12 12),(zb 47 3 (by decide)),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,(zp true [7,38,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2773,(zp false [20,53,54] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z353,(zp true [14,28] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u76 Z1456 76),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2094,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,⟨(R Z2891 u88 88),(zp false [30,51,53] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1605,(zp true [21,28,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 Z2328 109),(zp false [3,30,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z998,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z998,Z998⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1040 u88 88),(R (R (zp true [7,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1866,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1866,Z1866⟩,⟨(R Z2653 u60 60),(zp false [17,29,63] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 55 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1198 u88 88),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(zp true [31,38,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2819,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1507,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1507,Z1507⟩,⟨Z2201,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨(R u16 Z786 16),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1625,(zp true [21,41,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 0 [62,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 36 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1093,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1093,Z1093⟩,⟨Z1913,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z1913,Z1913⟩,⟨Z2677,(zp false [18,29,54] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z300,(m.conC 6 (by decide)),Z300,Z300⟩,⟨Z1369,(zp true [14,22,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨Z2060,(zp true [35,47,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2839,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk107.2.1.1.1.2.1,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u124 (zu 59 1 [57,51,27] (by decide)) 124)⟩,⟨⟨Z922,(zp true [35,37] [32] 0 1 (by decide)),Z922,Z922⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1139,(zp true [7,31,35] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1969,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1969,Z1969⟩,⟨Z2745,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z341,(zp true [7,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1412,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1412,Z1412⟩,⟨Z2082,(zp true [38,55,62] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2868,(zp false [29,33,39] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1587,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1587,Z1587⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z980,(zp true [41,55] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1773,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1773,Z1773⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 48 0 (by decide)),Z174,Z174⟩,⟨Z1168,(zp true [7,47,55] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2006,(zp true [28,38,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1466,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨Z2098,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2098,Z2098⟩,⟨bk113.2.2.2.2.1.1,(zp false [30,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [26,28] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1609,(zp true [21,28,55] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk45.2.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1065,(zp true [7,21,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1875,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90),Z1875,Z1875⟩,⟨(R u124 Z2662 124),(zp false [17,39,51] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1278 u26 26),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,(zp true [31,41,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2823,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),Z2823,Z2823⟩⟩,⟨⟨Z459,(zp true [21,37] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1516,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1516,Z1516⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,37] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1638,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1638,Z1638⟩,⟨Z2475,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2475,Z2475⟩,(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1101,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 62 4 (by decide)),Z320,Z320⟩,⟨Z1387,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1387,Z1387⟩,⟨Z2064,(zp true [37,38,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2843,(zp false [24,30,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1575,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨(R (R u107 Z2241 107) u108 108),(zp false [3,6,29] [] 0 0 (by decide)),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u108 108) 124)⟩,⟨⟨(R Z933 u90 90),(zp true [35,55] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,26,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1980,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1980,Z1980⟩,⟨Z2754,(zp false [20,29,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z345,(zp true [14,19] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R (R Z1435 u26 26) u60 60),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2086,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2086,Z2086⟩,⟨Z2877,(zp false [29,39,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1591,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1591,Z1591⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z985,(zp true [47,55] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1779,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Z178 76),(zb 51 1 (by decide)),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1186,(zp true [7,55,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2020,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R Z2786 u126 126),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z366,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z366,Z366⟩,⟨Z1477,(zp true [14,47,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2942,(zp false [39,51,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1613,(zp true [21,35,47] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z1017,(zp true [7,19,22] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1840,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 27 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1025,(zp true [7,19,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1856,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u76 Z184 76),(zb 53 1 (by decide)),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1191,(zp true [14,19,28] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2026,(zp true [31,35,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2802,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [19,31] [16] 1 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1496,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1496,Z1496⟩,⟨Z2155,(R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88),Z2155,Z2155⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124)⟩,⟨⟨Z767,(zp true [28,31] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1618,(zp true [21,37,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1077,(zp true [7,21,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R Z1885 u108 108),(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2668 124),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z263,(zb 61 1 (by decide)),Z263,Z263⟩,⟨(R Z1305 u90 90),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,(zp true [31,47,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2832,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,47] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1523,(zp true [19,26,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk43.1.2.1.2.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u124 (zu 59 1 [58,57,51] (by decide)) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1655,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1655,Z1655⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R u124 (zu 63 1 [62,59,31] (by decide)) 124)⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 5 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1112,(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1955,(zp true [26,28,31] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.2.1.1,(zp false [18,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z331,(zp true [7,22] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1395,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1395,Z1395⟩,⟨Z2069,(zp true [37,47,62] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2854,(zp false [27,30,63] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z593 76),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1580,(zp true [21,22,28] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨Z958,(zp true [37,55] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1755,(zp true [22,31,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R Z162 u12 12),(zb 47 0 (by decide)),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1160,(zp true [7,37,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1991 u70 70),(zp true [28,31,37] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2764,(zp false [20,30,63] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z350,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),Z350,Z350⟩,⟨(R u76 Z1447 76),(zp true [14,31,41] [] 0 0 (by decide)),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2091,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2091,Z2091⟩,⟨(R Z2888 u88 88),(zp false [30,33,51] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1602,(zp true [21,26,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.1.2.1.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z992,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z992,Z992⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 28 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1036 u88 88),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1862,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90),Z1862,Z1862⟩,⟨Z2647,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z190,(zb 55 0 (by decide)),Z190,Z190⟩,⟨(R Z1195 u88 88),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,(zp true [31,37,55] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2816,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [21,22] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1501,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1501,Z1501⟩,⟨Z2178,(R (R (zp false [23,29] [46] 0 0 (by decide)) u24 24) u88 88),Z2178,Z2178⟩,bk43.2.2.2.2.2.2⟩,⟨⟨(R Z775 u80 80),(zp true [28,41] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1622,(zp true [21,38,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1089,(zp true [7,22,55] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1890,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1890,Z1890⟩,⟨(R u124 Z2672 124),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z271 u14 14),(zb 61 4 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1362,(zp true [14,22,35] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2057,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2057,Z2057⟩,⟨Z2836,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,62] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1548 78),(zp true [19,31,47] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u124 (zu 59 1 [58,51,27] (by decide)) 124)⟩,⟨⟨Z906,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z906,Z906⟩,⟨(R Z1674 u80 80),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1126,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1126,Z1126⟩,⟨Z1964,(zp true [26,31,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z335,(zp true [7,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1409,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1409,Z1409⟩,⟨Z2079,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z2079,Z2079⟩,⟨(R Z2865 u24 24),(zp false [29,30,51] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (zp true [25,31] [32] 0 0 (by decide)) u26 26) u90 90),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1584,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1584,Z1584⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z969,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z969,Z969⟩,⟨Z1770,(zp true [22,47,55] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u12 12),(zb 47 4 (by decide)),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1165,(zp true [7,38,55] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z1995 u70 70),(zp true [28,31,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2776,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z354,(zp true [14,31] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u124 Z1457 124),(zp true [14,37,47] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2095,(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),Z2095,Z2095⟩,⟨(R Z2892 u88 88),(zp false [30,51,54] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u26 26) u90 90) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1606,(zp true [21,28,37] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z999,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2574,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2574,Z2574⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 31 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1041 u88 88),(zp true [7,21,26] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1867,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),Z1867,Z1867⟩,⟨(R Z2654 u60 60),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 9 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1199 u88 88),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,(zp true [31,38,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2820,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,26] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1513,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1513,Z1513⟩,⟨(R Z2202 u108 108),(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨(R u16 Z787 16),(zp true [28,62] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1628 16),(zp true [21,47,55] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2435,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩,(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1094,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1094,Z1094⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,30,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z308,(zb 62 1 (by decide)),Z308,Z308⟩,⟨Z1381,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1381,Z1381⟩,⟨Z2061,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨Z2840,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [22,31] [16] 1 0 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1572,(zp true [19,47,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u124 (zu 59 1 [63,51,27] (by decide)) 124)⟩,⟨⟨(R Z930 u90 90),(zp true [35,38] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [7,31,38] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1970,(zp true [26,31,62] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2748,(zp false [20,24,63] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z342,(zp true [7,55] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1413,(zp true [14,26,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2083,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2083,Z2083⟩,⟨Z2869,(zp false [29,33,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1588,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1588,Z1588⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z981,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z981,Z981⟩,⟨Z1774,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,24,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R u76 Z175 76),(zb 48 2 (by decide)),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1169 u24 24),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2012,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2012,Z2012⟩,⟨Z2783,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z360,(zp true [14,47] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1467,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨Z2099,(zp false [9,30] [40] 1 0 (by decide)),Z2099,Z2099⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,54,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [26,31] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1610,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1610,Z1610⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z1009,(zp true [7,14,31] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1070,(zp true [7,21,38] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1876,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),Z1876,Z1876⟩,⟨(R u124 Z2663 124),(zp false [17,51,54] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 8 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1293,(zp true [14,21,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2049,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2827,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(zp true [21,37] [32] 0 1 (by decide)),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1517,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1517,Z1517⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u16 Z1641 16),(zp true [21,55,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2482 u108 108),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(zu 63 0 [61,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1102,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [18,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z323,(zb 62 5 (by decide)),Z323,Z323⟩,⟨Z1388,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1388,Z1388⟩,⟨Z2065,(zp true [37,38,55] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2845,(zp false [24,30,63] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,55] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1576,(zp true [19,55,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u108 108) 124)⟩,⟨⟨(R Z934 u90 90),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1146 u70 70),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1981,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨Z2755,(zp false [20,29,54] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨Z346,(zp true [14,21] [16] 1 0 (by decide)),Z346,Z346⟩,⟨(R (R (R Z1436 u12 12) u26 26) u60 60),(zp true [14,28,62] [] 0 0 (by decide)),(R (R (R Z1436 u12 12) u26 26) u60 60),(R (R (R Z1436 u12 12) u26 26) u60 60)⟩,⟨Z2087,(zp true [41,55,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2878,(zp false [29,39,63] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1592,(zp true [21,26,28] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z986,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z986,Z986⟩,⟨Z1780,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 51 2 (by decide)),Z179,Z179⟩,⟨Z1187,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨Z2021,(zp true [28,55,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2787,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z368 16),(zp true [14,62] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1489,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1489,Z1489⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2946,(zp false [39,53,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [26,55] [16] 1 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1614,(zp true [21,35,55] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z1018,(R (R (zp true [7,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1018,Z1018⟩,⟨Z1844,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),Z1844,Z1844⟩,⟨bk113.2.1.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 27 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1029,(zp true [7,19,38] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1858,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u76 Z185 76),(zb 53 2 (by decide)),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1192,(zp true [14,19,31] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2028,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨Z2807,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [19,47] [16] 1 0 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1497,(zp true [19,22,28] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨Z2175,(R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88),Z2175,Z2175⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨(R Z772 u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1619,(zp true [21,37,55] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1082,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z1887 u108 108),(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2669 124),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z268 u14 14),(m.conC 7 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1306,(zp true [14,22,26] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2054,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨Z2833,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(zp true [21,55] [16] 1 0 (by decide)),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1528,(zp true [19,28,31] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk43.2.1.1.2.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u124 (zu 59 1 [58,57,27] (by decide)) 124)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,55] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1664,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1664,Z1664⟩,⟨bk49.1.1.1.1.2.2,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 41 0 (by decide)),Z88,Z88⟩,⟨Z1113,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1113,Z1113⟩,⟨Z1956,(zp true [26,28,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z332,(R (R (zp true [7,25] [16] 1 0 (by decide)) u26 26) u90 90),Z332,Z332⟩,⟨Z1403,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1403,Z1403⟩,⟨Z2076,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨Z2857,(zp false [27,39,51] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z594 76),(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1581,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1581,Z1581⟩,⟨bk45.1.2.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z959,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z959,Z959⟩,⟨Z1756,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 47 1 (by decide)),Z164,Z164⟩,⟨Z1161,(zp true [7,37,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z1992 u70 70),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,(zp false [20,33,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z351,(zp true [14,26] [16] 1 0 (by decide)),Z351,Z351⟩,⟨(R u124 Z1448 124),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2092,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2092,Z2092⟩,⟨(R Z2889 u88 88),(zp false [30,33,54] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1603,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1603,Z1603⟩,⟨bk109.1.2.1.1.2,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z993,(zp true [55,62] [16] 1 0 (by decide)),Z993,Z993⟩,⟨bk43.1.1.2.2.1.2,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1037 u88 88),(zp true [7,19,62] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),Z1863,Z1863⟩,⟨(R Z2650 u60 60),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,(zb 55 1 (by decide)),Z194,Z194⟩,⟨(R Z1196 u88 88),(zp true [14,21,22] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2038,Z2038⟩,⟨Z2817,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,22] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1503,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1503,Z1503⟩,⟨Z2198,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z2198,Z2198⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z776,(zp true [28,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1623,(zp true [21,38,55] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1090,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1090,Z1090⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2673,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R Z272 u14 14),(zb 61 5 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1365,(zp true [14,22,37] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2058,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z2058,Z2058⟩,⟨Z2837,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z512,(zp true [21,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u78 Z1553 78),(zp true [19,31,55] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk107.1.2.2.1.1,(zp false [53,54] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u124 (zu 59 1 [57,63,51] (by decide)) 124)⟩,⟨⟨(R Z908 u26 26),(zp true [31,62] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1128,(zp true [7,26,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1966,(zp true [26,31,38] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2731,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z336,(zp true [7,31] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1410,(zp true [14,26,28] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2080,(zp true [38,47,55] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z2866 u24 24),(zp false [29,30,54] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1585,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨Z970,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z970,Z970⟩,⟨Z1771,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨(R u76 Z172 76),(m.conC 10 (by decide)),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1166,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1166,Z1166⟩,⟨Z1996,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨Z2779,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z355 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u124 (R u76 Z1458 76) 124),(zp true [14,37,55] [] 0 0 (by decide)),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2096,(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),Z2096,Z2096⟩,⟨Z2893,(zp false [30,51,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1607,(zp true [21,28,38] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk45.2.2.1.1.1,(zp false [3,30,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z1003,(zp true [7,14,19] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2575,Z2575⟩,(zb 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1042,(zp true [7,21,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1870,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1870,Z1870⟩,⟨(R u124 Z2659 124),(zp false [17,30,54] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 55 4 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1254,(zp true [14,21,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2046,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨Z2821,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,35] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1514,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1514,Z1514⟩,⟨(R Z2203 u108 108),(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨(R u16 Z797 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1631 16),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2455 16),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1095,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1095,Z1095⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.1,(zp false [18,30,51] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z309,(zb 62 2 (by decide)),Z309,Z309⟩,⟨Z1382,(zp true [14,22,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2062,(zp true [35,55,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2841,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [22,31] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1573,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1573,Z1573⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u124 (R (zl 59 1 [58,57,63,51,43] (by decide)) u108 108) 124)⟩,⟨⟨(R Z931 u90 90),(zp true [35,41] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,26,28] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1143 u88 88),(zp true [7,31,47] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1972,Z1972⟩,⟨Z2749,(zp false [20,27,30] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z343,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z343,Z343⟩,⟨Z1418,(zp true [14,28,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2084,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2084,Z2084⟩,⟨Z2872,(zp false [29,33,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z618,(R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90),Z618,Z618⟩,⟨Z1589,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1589,Z1589⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 0 [60,63,29] (by decide))⟩,⟨⟨Z983,(zp true [41,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1775,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,27,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(zb 48 4 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1173 u24 24),(zp true [7,47,62] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2017,(zp true [28,47,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2784 u126 126),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z362 16),(zp true [14,55] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1468,(zp true [14,47,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2100,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2100,Z2100⟩,⟨bk113.2.2.2.2.1.2,(zp false [33,39,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [26,37] [32] 0 1 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1611,(zp true [21,35,37] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R Z1010 u24 24),(zp true [7,14,47] [] 0 0 (by decide)),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 31 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1071,(zp true [7,21,47] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1879,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),Z1879,Z1879⟩,⟨Z2664,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1301 u90 90),(zp true [14,21,55] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2050,(zp true [31,41,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2828,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(zp true [21,38] [16] 1 0 (by decide)),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1518,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1518,Z1518⟩,⟨bk43.2.1.1.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,38] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1644 16),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1103,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1103,Z1103⟩,⟨Z1939,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1939,Z1939⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z328,(zp true [7,14] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1390,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1390,Z1390⟩,⟨Z2066,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2846,(zp false [27,30,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1577,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u108 108) 124)⟩,⟨⟨Z936,(zp true [35,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1731,(zp true [22,28,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [7,35,47] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1983,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1983,Z1983⟩,⟨Z2756,(zp false [20,29,63] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z347,(zp true [14,21] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R (R (R Z1439 u12 12) u26 26) u60 60),(zp true [14,31,35] [] 0 0 (by decide)),(R (R (R Z1439 u12 12) u26 26) u60 60),(R (R (R Z1439 u12 12) u26 26) u60 60)⟩,⟨Z2088,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2088,Z2088⟩,⟨Z2880,(zp false [29,51,63] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,(zp true [21,26,37] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z988,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z988,Z988⟩,⟨Z1781,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 51 4 (by decide)),Z180,Z180⟩,⟨Z1188,(zp true [14,19,22] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2022,(zp true [31,35,38] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2795,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1490,(zp true [14,55,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2952,(zp false [39,53,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z724,(zp true [26,55] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1615,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1615,Z1615⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z1019,(zp true [7,19,26] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1849,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 27 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1030,(zp true [7,19,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1859,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨Z2626,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z186,(zb 54 0 (by decide)),Z186,Z186⟩,⟨Z1193,(zp true [14,19,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2029,(zp true [31,35,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2809,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [19,47] [32] 0 1 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1499,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨Z2176,(R (R (zp false [23,29] [40] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R Z773 u80 80),(zp true [28,35] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1620,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1620,Z1620⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1083,(zp true [7,22,31] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R Z1888 u108 108),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2670,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R Z269 u14 14),(zb 61 2 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,(zp true [14,22,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2055,(zp true [31,55,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2834,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(zp true [21,55] [32] 0 1 (by decide)),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1534,(zp true [19,28,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u43 Z2225 43),(zp false [30,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (zu 59 1 [58,63,51] (by decide)) 124)⟩,⟨⟨Z883,(zp true [31,55] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1114,(zp true [7,26,28] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1959,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z333,(R (R (zp true [7,25] [32] 0 1 (by decide)) u26 26) u90 90),Z333,Z333⟩,⟨Z1407,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1407,Z1407⟩,⟨Z2077,(zp true [37,55,62] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2862 u24 24),(zp false [29,30,33] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u76 Z599 76),(R (R (zp true [25,31] [16] 0 0 (by decide)) u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1582,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z967,(zp true [37,62] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1768,(zp true [22,31,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 47 2 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1163,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z1163,Z1163⟩,⟨(R Z1993 u70 70),(zp true [28,31,55] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2772,(zp false [20,39,51] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z352,(zp true [14,26] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R u124 (R u76 Z1449 76) 124),(zp true [14,31,62] [] 0 0 (by decide)),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨Z2093,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2093,Z2093⟩,⟨(R Z2890 u88 88),(zp false [30,39,51] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1604,(zp true [21,26,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk109.2.1.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z997,(zp true [55,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1038 u88 88),(zp true [7,21,22] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1864,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z1864,Z1864⟩,⟨Z2651,(zp false [17,29,53] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 55 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1197 u88 88),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(zp true [31,37,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2818,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1506,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1506,Z1506⟩,⟨Z2199,(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),Z2199,Z2199⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨(R u16 Z785 16),(zp true [28,55] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1624,(zp true [21,38,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1091,(zp true [7,22,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u124 Z2674 124),(zp false [18,29,30] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z273 u14 14),(zb 62 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1368,(zp true [14,22,41] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨Z2059,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2059,Z2059⟩,⟨Z2838,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),Z2838,Z2838⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u78 Z1559 78),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk107.2.1.1.2.1.1,(zp false [53,63] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u124 (zu 59 1 [57,63,27] (by decide)) 124)⟩,⟨⟨Z921,(zp true [31,62] [32] 0 1 (by decide)),Z921,Z921⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u124 (zu 63 1 [59,47,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1130,(zp true [7,28,62] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1967,(zp true [26,31,41] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2734,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z340,(zp true [7,31] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1411,(zp true [14,26,31] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2081,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z2081,Z2081⟩,⟨Z2867,(zp false [29,30,63] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1586,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1586,Z1586⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z979,(zp true [41,47] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1772,(zp true [22,47,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [6,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 47 5 (by decide)),Z173,Z173⟩,⟨Z1167,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨Z2003,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2003,Z2003⟩,⟨(R Z2781 u126 126),(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z357,(zp true [14,37] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u124 (R u76 Z1459 76) 124),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨Z2097,(R (R (zp false [6,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2097,Z2097⟩,⟨bk49.2.2.2.1.1,(zp false [30,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1608,(zp true [21,28,47] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z1004,(zp true [7,14,21] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1044,(zp true [7,21,35] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1873,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),Z1873,Z1873⟩,⟨Z2660,(zp false [17,30,63] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1267,(zp true [14,21,37] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2047,(zp true [31,38,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2822,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z455,(zp true [21,35] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1515,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1515,Z1515⟩,⟨(R Z2204 u108 108),(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),(R Z2204 u108 108),(R Z2204 u108 108)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1637 16),(zp true [21,47,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2456,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2456,Z2456⟩,(zu 63 0 [61,55,47] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1100,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1100,Z1100⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.2.1.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z310,(zb 62 3 (by decide)),Z310,Z310⟩,⟨Z1385,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1385,Z1385⟩,⟨Z2063,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2063,Z2063⟩,⟨Z2842,(zp false [24,29,63] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(zp true [22,37] [32] 0 1 (by decide)),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1574,(zp true [19,47,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u124 (R (zl 59 1 [58,57,63,43,27] (by decide)) u108 108) 124)⟩,⟨⟨Z932,(zp true [35,47] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,26,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [7,31,55] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1975,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨Z2750,(zp false [20,29,30] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z344,(zp true [7,62] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R (R Z1434 u12 12) u26 26),(zp true [14,28,47] [] 0 0 (by decide)),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2085,(zp true [41,47,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2874,(zp false [29,33,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1590,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1590,Z1590⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z984,(zp true [47,55] [16] 1 0 (by decide)),Z984,Z984⟩,⟨Z1778,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 51 0 (by decide)),Z177,Z177⟩,⟨Z1185,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1185,Z1185⟩,⟨Z2018,(zp true [28,47,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1471,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨Z2101,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2101,Z2101⟩,⟨bk113.2.2.2.2.2.2,(zp false [33,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [26,41] [32] 0 1 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1612,(zp true [21,35,38] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk109.2.2.1.1.1,(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R Z1014 u24 24),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(m.conC 11 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(zp true [7,21,55] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1882,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90),Z1882,Z1882⟩,⟨(R u124 Z2665 124),(zp false [18,20,29] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1302 u90 90),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2051,(zp true [31,47,55] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2830,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(zp true [21,38] [32] 0 1 (by decide)),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1519,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1519,Z1519⟩,⟨bk43.1.2.2.2.1.1,(zp false [27,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1647 u24 24),(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1104,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1104,Z1104⟩,⟨Z1943,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),Z1943,Z1943⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,39,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z329,(zp true [7,21] [16] 1 0 (by decide)),Z329,Z329⟩,⟨Z1391,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1391,Z1391⟩,⟨Z2067,(zp true [37,47,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2851,(zp false [27,30,53] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1578,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1578,Z1578⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z941,(zp true [37,38] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1742,(zp true [22,31,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 44 4 (by decide)),Z141,Z141⟩,⟨Z1148,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨Z1986,(zp true [26,47,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2757,(zp false [20,30,39] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z348,(zp true [14,22] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u76 Z1445 76),(zp true [14,31,37] [] 0 0 (by decide)),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2089,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2089,Z2089⟩,⟨Z2883,(zp false [29,53,54] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1600,(zp true [21,26,38] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk109.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z989,(zp true [47,62] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1782,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z181 76),(zb 51 5 (by decide)),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1189,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1189,Z1189⟩,⟨Z2023,(zp true [31,35,41] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2796,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z376 u24 24),(zp true [19,26] [16] 1 0 (by decide)),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1493,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1493,Z1493⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2963,(zp false [53,54,63] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1616,(zp true [21,35,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1023,(zp true [7,19,28] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1850,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
