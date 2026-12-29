import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33306 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 65662142) (lf 16379155083314) (lf 3589)) (node (lf 7614993) (lf 5921439209238544) (lf 7614993) (lf 7614993)) (node (lf 8739122713) (lf 8878440194268190) (lf 8739122713) (lf 8739122713)) (node (lf 63059) (lf 15971283161130) (lf 63059) (lf 63059))) (node (node (lf 20573393543) (lf 207147) (lf 20573393543) (lf 20573393543)) (node (lf 7661177353) (lf 8742236311314448) (lf 7661177353) (lf 7661177353)) (node (lf 8740697647) (lf 8740315387177000) (lf 8740697647) (lf 8740697647)) (node (lf 29150759) (lf 12937530990600) (lf 29150759) (lf 29150759))) (node (node (lf 23526186631) (lf 217429) (lf 23526186631) (lf 23526186631)) (node (lf 14910510631) (lf 17062862812184) (lf 14910510631) (lf 14910510631)) (node (lf 52792967) (lf 8881053681887278) (lf 52792967) (lf 52792967)) (node (lf 66445997) (lf 5992633124538388) (lf 66445997) (lf 66445997))) (node (node (lf 7471476828873860) (lf 26219669532) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8202250803) (lf 17066620905500) (lf 8202250803) (lf 8202250803)) (node (lf 32132402831) (lf 14521856968712) (lf 32132402831) (lf 32132402831)) (node (lf 34022484661) (lf 6274522836128806) (lf 34022484661) (lf 34022484661)))) (node (node (node (lf 99987) (lf 205711) (lf 8176268602279996) (lf 99987)) (node (lf 5263725831013024772) (lf 16512031143952) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5624718865319612440) (lf 13215362741278) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 58043085) (lf 28374557746) (lf 58043085) (lf 58043085))) (node (node (lf 7048439728771718) (lf 219445) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 87595) (lf 17062862796824) (lf 87595) (lf 87595)) (node (lf 50159263) (lf 7049267027929132) (lf 50159263) (lf 50159263)) (node (lf 15194165801) (lf 16795505321992) (lf 15194165801) (lf 15194165801))) (node (node (lf 4464141) (lf 200035) (lf 4464141) (lf 4464141)) (node (lf 32123997839) (lf 12390725860380) (lf 32123997839) (lf 32123997839)) (node (lf 28104297097) (lf 8740316997789748) (lf 28104297097) (lf 28104297097)) (node (lf 12885191691914286) (lf 12939141603348) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 6414433838244998) (lf 13424767036446) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8201194005) (lf 33855403036) (lf 8201194005) (lf 8201194005)) (node (lf 16520780028104) (lf 14522663851022) (lf 16520780028104) (lf 16520780028104)) (node (lf 31254071) (lf 6909078489036838) (lf 31254071) (lf 31254071)))) (node (node (node (lf 51712645) (lf 206095) (lf 51712645) (lf 51712645)) (node (lf 7394316839) (lf 6415119933788176) (lf 7394316839) (lf 7394316839)) (node (lf 8740173357) (lf 8458289310373918) (lf 8740173357) (lf 8740173357)) (node (lf 120549) (lf 14526166108222) (lf 120549) (lf 120549))) (node (node (lf 72205) (lf 220475) (lf 72205) (lf 72205)) (node (lf 8200149547) (lf 6415121007530008) (lf 8200149547) (lf 8200149547)) (node (lf 50691260) (lf 17065547166764) (lf 50691260) (lf 50691260)) (node (lf 33481411241) (lf 11701116228620) (lf 33481411241) (lf 33481411241))) (node (node (lf 27955371148) (lf 205173) (lf 27955371148) (lf 27955371148)) (node (lf 15179472401) (lf 14178781253660) (lf 15179472401) (lf 15179472401)) (node (lf 54368971) (lf 17068231524410) (lf 54368971) (lf 54368971)) (node (lf 29679209) (lf 11429459545124) (lf 29679209) (lf 29679209))) (node (node (lf 8141339) (lf 13770112929836) (lf 8141339) (lf 8141339)) (node (lf 32930876053) (lf 17344989535260) (lf 32930876053) (lf 32930876053)) (node (lf 32940337813) (lf 15971277393940) (lf 32940337813) (lf 32940337813)) (node (lf 13237654830239800) (lf 8597241703982122) (lf 13237654830239800) (lf 13237654830239800)))) (node (node (node (lf 52236935) (lf 198949) (lf 52236935) (lf 52236935)) (node (lf 15829951401606) (lf 6767788291024912) (lf 15829951401606) (lf 15829951401606)) (node (lf 16793229853) (lf 11979752758312) (lf 16793229853) (lf 16793229853)) (node (lf 26511909) (lf 6694807132445704) (lf 26511909) (lf 26511909))) (node (node (lf 7189451020506244) (lf 216393) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 45435533) (lf 8878301950007320) (lf 45435533) (lf 45435533)) (node (lf 5840189336398889988) (lf 8883527314632748) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120491) (lf 14318920824844) (lf 120491) (lf 120491))) (node (node (lf 11415071237) (lf 13426105548816) (lf 11415071237) (lf 11415071237)) (node (lf 91699) (lf 12392873352220) (lf 91699) (lf 91699)) (node (lf 54893197) (lf 8458843629594688) (lf 54893197) (lf 54893197)) (node (lf 16808995413) (lf 16789594464292) (lf 16808995413) (lf 16808995413))) (node (node (lf 10066995192540174) (lf 14182435036224) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 5588619561984091174) (lf 8878027877404702) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 111255) (lf 28363485222) (lf 111255) (lf 111255)) (node (lf 128755) (lf 16791473513520) (lf 128755) (lf 128755))))) (node (node (node (node (lf 34315) (lf 64121) (lf 8386823738390578) (lf 34315)) (node (lf 17052177) (lf 8454714018508816) (lf 17052177) (lf 17052177)) (node (lf 16255315481) (lf 7049265148880926) (lf 16255315481) (lf 16255315481)) (node (lf 23793335047194) (lf 55341104) (lf 23793335047194) (lf 23793335047194))) (node (node (lf 22720877189) (lf 220463) (lf 22720877189) (lf 22720877189)) (node (lf 14107828777) (lf 11565283686424) (lf 14107828777) (lf 14107828777)) (node (lf 8471207455) (lf 8883526777761832) (lf 8471207455) (lf 8471207455)) (node (lf 64869095) (lf 14317577593864) (lf 64869095) (lf 64869095))) (node (node (lf 27829019279) (lf 213335) (lf 27829019279) (lf 27829019279)) (node (lf 14914706983) (lf 7261195211407384) (lf 14914706983) (lf 14914706983)) (node (lf 102985) (lf 6767930561817652) (lf 102985) (lf 102985)) (node (lf 60136109) (lf 6625951826855956) (lf 60136109) (lf 60136109))) (node (node (lf 14430743) (lf 25787400220) (lf 14430743) (lf 14430743)) (node (lf 8201201189) (lf 13768341875740) (lf 8201201189) (lf 8201201189)) (node (lf 16383207115918) (lf 14523736024072) (lf 16383207115918) (lf 16383207115918)) (node (lf 34021427925) (lf 12254360133670) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 5509637) (lf 220075) (lf 8389848737566780) (lf 5509637)) (node (lf 23264053893) (lf 6062589015505936) (lf 23264053893) (lf 23264053893)) (node (lf 8202774043) (lf 17063668118558) (lf 8202774043) (lf 8202774043)) (node (lf 52837) (lf 28369254456) (lf 52837) (lf 52837))) (node (node (lf 11278859) (lf 214327) (lf 11278859) (lf 11278859)) (node (lf 5370334616419582986) (lf 6132958833949720) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740698673) (lf 8738116900775980) (lf 8740698673) (lf 8740698673)) (node (lf 6489412817325690920) (lf 10189287729164) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 12853775) (lf 199017) (lf 12853775) (lf 12853775)) (node (lf 16378768215182) (lf 13765120637980) (lf 16378768215182) (lf 16378768215182)) (node (lf 31327621769) (lf 7050093003833398) (lf 31327621769) (lf 31327621769)) (node (lf 63299303) (lf 14317580739604) (lf 63299303) (lf 63299303))) (node (node (lf 7656974857) (lf 14182426123294) (lf 7656974857) (lf 7656974857)) (node (lf 5550549658663143444) (lf 14594320924700) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 16520779501712) (lf 14525348215822) (lf 16520779501712) (lf 16520779501712)) (node (lf 65400551) (lf 8597928361883686) (lf 65400551) (lf 65400551)))) (node (node (node (lf 43330181) (lf 206101) (lf 43330181) (lf 43330181)) (node (lf 5299825134215644166) (lf 8737288508952592) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8202775069) (lf 8739901728136222) (lf 8202775069) (lf 8202775069)) (node (lf 124647) (lf 15971289976900) (lf 124647) (lf 124647))) (node (node (lf 10346576397) (lf 207165) (lf 10346576397) (lf 10346576397)) (node (lf 8199099917) (lf 7470652178059288) (lf 8199099917) (lf 8199099917)) (node (lf 99004) (lf 7472304129867820) (lf 99004) (lf 99004)) (node (lf 33481396905) (lf 8596687921632268) (lf 33481396905) (lf 33481396905))) (node (node (lf 13380115) (lf 211321) (lf 13380115) (lf 13380115)) (node (lf 15183667757) (lf 17339889242140) (lf 15183667757) (lf 15183667757)) (node (lf 105037) (lf 7261750335934528) (lf 105037) (lf 105037)) (node (lf 63299305) (lf 11704335356964) (lf 63299305) (lf 63299305))) (node (node (lf 41760395) (lf 17343525746732) (lf 41760395) (lf 41760395)) (node (lf 16791892478100) (lf 17074673999900) (lf 16791892478100) (lf 16791892478100)) (node (lf 7755433910044820) (lf 14522669618212) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484826856) (lf 27961880618) (lf 33484826856) (lf 33484826856)))) (node (node (node (lf 43855495) (lf 207141) (lf 43855495) (lf 43855495)) (node (lf 7661178405) (lf 17061789070352) (lf 7661178405) (lf 7661178405)) (node (lf 25953659565) (lf 8737704047041576) (lf 25953659565) (lf 25953659565)) (node (lf 61196965) (lf 6625950216243208) (lf 61196965) (lf 61196965))) (node (node (lf 73231) (lf 215373) (lf 73231) (lf 73231)) (node (lf 6589011495) (lf 6767789364766744) (lf 6589011495) (lf 6589011495)) (node (lf 28641168005) (lf 8738254608165934) (lf 28641168005) (lf 28641168005)) (node (lf 65918635) (lf 8600948529221644) (lf 65918635) (lf 65918635))) (node (node (lf 4973805503337735172) (lf 13421544225816) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5516420955310679586) (lf 14042147085340) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 7754883078391948) (lf 8882980243169344) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 6705727369736931380) (lf 8597240898675748) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 25543128214) (lf 17068231525952) (lf 25543128214) (lf 25543128214)) (node (lf 25683650199) (lf 11840971626526) (lf 25683650199) (lf 25683650199)) (node (lf 126663) (lf 15971282112550) (lf 126663) (lf 126663)) (node (lf 32827965) (lf 32779563056) (lf 32827965) (lf 32827965))))) (node (node (node (node (lf 71301) (lf 62017) (lf 15968178829368) (lf 71301)) (node (lf 18979) (lf 11839088900112) (lf 18979) (lf 18979)) (node (lf 16255314473) (lf 8738115021727774) (lf 16255314473) (lf 16255314473)) (node (lf 113307) (lf 31193878576) (lf 113307) (lf 113307))) (node (node (lf 22722978441) (lf 207153) (lf 22722978441) (lf 22722978441)) (node (lf 31317118629) (lf 12527360030744) (lf 31317118629) (lf 31317118629)) (node (lf 25954184863) (lf 6767379732257836) (lf 25954184863) (lf 25954184863)) (node (lf 62770887) (lf 16785836371976) (lf 62770887) (lf 62770887))) (node (node (lf 6132957785691270) (lf 210267) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25681548967) (lf 8879676339552280) (lf 25681548967) (lf 25681548967)) (node (lf 22549804648456) (lf 7050092735397940) (lf 22549804648456) (lf 22549804648456)) (node (lf 16524141238444) (lf 6626089265810452) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 41759383) (lf 28505319452) (lf 41759383) (lf 41759383)) (node (lf 15717393957) (lf 16517131430940) (lf 15717393957) (lf 15717393957)) (node (lf 28105874065) (lf 14526151952392) (lf 28105874065) (lf 28105874065)) (node (lf 8883537143515348) (lf 15965226033190) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 9705989) (lf 206089) (lf 9705989) (lf 9705989)) (node (lf 24338844293) (lf 10877019896848) (lf 24338844293) (lf 24338844293)) (node (lf 8471209515) (lf 7261196016713758) (lf 8471209515) (lf 8471209515)) (node (lf 51747) (lf 31193878584) (lf 51747) (lf 51747))) (node (node (lf 44898955) (lf 202041) (lf 44898955) (lf 44898955)) (node (lf 23533541003) (lf 6766277536267288) (lf 23533541003) (lf 23533541003)) (node (lf 17070649) (lf 7049404466883628) (lf 17070649) (lf 17070649)) (node (lf 32407670473) (lf 6274107029604364) (lf 32407670473) (lf 32407670473))) (node (node (lf 12853769) (lf 209257) (lf 12853769) (lf 12853769)) (node (lf 8737021485) (lf 17063668104220) (lf 8737021485) (lf 8737021485)) (node (lf 8177095005538440) (lf 8738942876680246) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32409231023) (lf 27956113428) (lf 32409231023) (lf 32409231023))) (node (node (lf 29165431433) (lf 17343522076702) (lf 29165431433) (lf 29165431433)) (node (lf 25414690453) (lf 17069305270300) (lf 25414690453) (lf 25414690453)) (node (lf 108227) (lf 14522665423892) (lf 108227) (lf 108227)) (node (lf 126695) (lf 12942094393386) (lf 126695) (lf 126695)))) (node (node (node (lf 69127) (lf 217373) (lf 69127) (lf 69127)) (node (lf 31050257063) (lf 6415394811697168) (lf 31050257063) (lf 31050257063)) (node (lf 16793237021) (lf 8881051534403614) (lf 16793237021) (lf 16793237021)) (node (lf 124611) (lf 16386429344872) (lf 124611) (lf 124611))) (node (node (lf 4830535840238408708) (lf 198981) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8199096845) (lf 6415395885439000) (lf 8199096845) (lf 8199096845)) (node (lf 102083) (lf 7472853885685804) (lf 102083) (lf 102083)) (node (lf 8741766846058664) (lf 15961736372236) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 40708755) (lf 201607) (lf 40708755) (lf 40708755)) (node (lf 15179469329) (lf 23100676124) (lf 15179469329) (lf 15179469329)) (node (lf 44580508684) (lf 7262025213843520) (lf 44580508684) (lf 44580508684)) (node (lf 32408981712) (lf 14316511188004) (lf 32408981712) (lf 32408981712))) (node (node (lf 8194897421) (lf 16518894116916) (lf 8194897421) (lf 8194897421)) (node (lf 7664854567) (lf 6133646834028574) (lf 7664854567) (lf 7664854567)) (node (lf 42567) (lf 14525353983012) (lf 42567) (lf 42567)) (node (lf 33484296408) (lf 14318928689194) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 5509485063) (lf 202023) (lf 5509485063) (lf 5509485063)) (node (lf 6587436553) (lf 7261194137665552) (lf 6587436553) (lf 6587436553)) (node (lf 25819441324) (lf 12529508576296) (lf 25819441324) (lf 25819441324)) (node (lf 64342725) (lf 14315966974984) (lf 64342725) (lf 64342725))) (node (node (lf 10615528971) (lf 213327) (lf 10615528971) (lf 10615528971)) (node (lf 8468586023) (lf 8878851705825304) (lf 8468586023) (lf 8468586023)) (node (lf 7473132551373956) (lf 7190829419495470) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 63297197) (lf 6626363338413070) (lf 63297197) (lf 63297197))) (node (node (lf 24333593235) (lf 26212332568) (lf 24333593235) (lf 24333593235)) (node (lf 32662447763) (lf 17340694551580) (lf 32662447763) (lf 32662447763)) (node (lf 22962927864846) (lf 8742244632813646) (lf 22962927864846) (lf 22962927864846)) (node (lf 34022484723) (lf 16789594468388) (lf 34022484723) (lf 34022484723))) (node (node (lf 8141337) (lf 16520106008652) (lf 8141337) (lf 8141337)) (node (lf 16930540709030) (lf 8456090287101982) (lf 16930540709030) (lf 16930540709030)) (node (lf 56994505) (lf 14523744937002) (lf 56994505) (lf 56994505)) (node (lf 66448061) (lf 15968178829360) (lf 66448061) (lf 66448061))))) (node (node (node (node (lf 75399) (lf 199939) (lf 32803711032) (lf 75399)) (node (lf 84517) (lf 19342571536) (lf 84517) (lf 84517)) (node (lf 16257413657) (lf 7471615056047134) (lf 16257413657) (lf 16257413657)) (node (lf 128715) (lf 14525089216562) (lf 128715) (lf 128715))) (node (node (lf 5921439234722948) (lf 205107) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31182900388) (lf 14039194286104) (lf 31182900388) (lf 31182900388)) (node (lf 50691743) (lf 8878442073316396) (lf 50691743) (lf 50691743)) (node (lf 8671741968485542) (lf 14319188212744) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7259959083474566) (lf 221531) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32128196267) (lf 8883524630278168) (lf 32128196267) (lf 32128196267)) (node (lf 31327621831) (lf 8457467629436980) (lf 31327621831) (lf 31327621831)) (node (lf 122479) (lf 6626364143719444) (lf 122479) (lf 122479))) (node (node (lf 48049811) (lf 13422887981086) (lf 48049811) (lf 48049811)) (node (lf 15719494197) (lf 27400369180) (lf 15719494197) (lf 15719494197)) (node (lf 32401365705) (lf 14522663326732) (lf 32401365705) (lf 32401365705)) (node (lf 8883330578753716) (lf 27960832038) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 18106885) (lf 204045) (lf 18106885) (lf 18106885)) (node (lf 15691170269828) (lf 8736601314180112) (lf 15691170269828) (lf 15691170269828)) (node (lf 5660817894048289818) (lf 8879677144858654) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58987) (lf 28374562876) (lf 58987) (lf 58987))) (node (node (lf 53288587) (lf 212283) (lf 53288587) (lf 53288587)) (node (lf 31452124810) (lf 8877339877325848) (lf 31452124810) (lf 31452124810)) (node (lf 17068593) (lf 8738254339730476) (lf 17068593) (lf 17068593)) (node (lf 33483510501) (lf 8596275604768780) (lf 33483510501) (lf 33483510501))) (node (node (lf 28089588361) (lf 218023) (lf 28089588361) (lf 28089588361)) (node (lf 6589010449) (lf 12392068042780) (lf 6589010449) (lf 6589010449)) (node (lf 104011) (lf 14044563013690) (lf 104011) (lf 104011)) (node (lf 62770863) (lf 16795508467732) (lf 62770863) (lf 62770863))) (node (node (lf 14863981684872) (lf 13423696960556) (lf 14863981684872) (lf 14863981684872)) (node (lf 32930883221) (lf 17069842143260) (lf 32930883221) (lf 32930883221)) (node (lf 15725791765) (lf 14525081352212) (lf 15725791765) (lf 15725791765)) (node (lf 31779433) (lf 16790399770666) (lf 31779433) (lf 31779433)))) (node (node (node (lf 4722237929827078151) (lf 215327) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 31052353159) (lf 6767375974161424) (lf 31052353159) (lf 31052353159)) (node (lf 16794286637) (lf 6767241756432424) (lf 16794286637) (lf 16794286637)) (node (lf 27576901) (lf 14312477300744) (lf 27576901) (lf 27576901))) (node (node (lf 27552717445) (lf 209221) (lf 27552717445) (lf 27552717445)) (node (lf 49633963) (lf 7259820821862424) (lf 49633963) (lf 49633963)) (node (lf 13576213061) (lf 8740315924047916) (lf 13576213061) (lf 13576213061)) (node (lf 29152811) (lf 12938067865612) (lf 29152811) (lf 29152811))) (node (node (lf 76309) (lf 211867) (lf 76309) (lf 76309)) (node (lf 5480321169996402704) (lf 14591636559900) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 53843597) (lf 8880506341988416) (lf 53843597) (lf 53843597)) (node (lf 64874163) (lf 22026412068) (lf 64874163) (lf 64874163))) (node (node (lf 8194894349) (lf 32263430202) (lf 8194894349) (lf 8194894349)) (node (lf 7664848407) (lf 6766965536346142) (lf 7664848407) (lf 7664848407)) (node (lf 23517920267286) (lf 16795915315236) (lf 23517920267286) (lf 23517920267286)) (node (lf 32298555) (lf 14320002435114) (lf 32298555) (lf 32298555)))) (node (node (node (lf 4758336132710927364) (lf 197931) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14103629321) (lf 8879675265810448) (lf 14103629321) (lf 14103629321)) (node (lf 33872505004) (lf 8457466018824232) (lf 33872505004) (lf 33872505004)) (node (lf 29151847) (lf 6626362533106696) (lf 29151847) (lf 29151847))) (node (node (lf 21378702987) (lf 221519) (lf 21378702987) (lf 21378702987)) (node (lf 14914708015) (lf 8878989144779800) (lf 14914708015) (lf 14914708015)) (node (lf 20746823) (lf 8738941802938414) (lf 20746823) (lf 20746823)) (node (lf 66446053) (lf 6909075267811342) (lf 66446053) (lf 66446053))) (node (node (lf 28635902613) (lf 26213891100) (lf 28635902613) (lf 28635902613)) (node (lf 16654588274322) (lf 14042952394780) (lf 16654588274322) (lf 16654588274322)) (node (lf 32132931271) (lf 8883532683341908) (lf 32132931271) (lf 32132931271)) (node (lf 34021435061) (lf 8597928093448228) (lf 34021435061) (lf 34021435061))) (node (node (lf 8139281) (lf 17349571573872) (lf 8139281) (lf 8139281)) (node (lf 8739122741) (lf 11978410581022) (lf 8739122741) (lf 8739122741)) (node (lf 56988313) (lf 14525355555882) (lf 56988313) (lf 56988313)) (node (lf 65924799) (lf 16798721298480) (lf 65924799) (lf 65924799)))))) (node (node (node (node (node (lf 5639) (lf 65658046) (lf 16791473516594) (lf 5639)) (node (lf 14873) (lf 6132545443344400) (lf 14873) (lf 14873)) (node (lf 16257413687) (lf 6415946446563358) (lf 16257413687) (lf 16257413687)) (node (lf 42523) (lf 16383600024618) (lf 42523) (lf 42523))) (node (node (lf 22720877191) (lf 208171) (lf 22720877191) (lf 22720877191)) (node (lf 14107824677) (lf 8882973800718352) (lf 14107824677) (lf 14107824677)) (node (lf 8740695599) (lf 8881052876580904) (lf 8740695599) (lf 8740695599)) (node (lf 31247911) (lf 13074970468360) (lf 31247911) (lf 31247911))) (node (node (lf 27821153927) (lf 218453) (lf 27821153927) (lf 27821153927)) (node (lf 8468059663) (lf 17337741767704) (lf 8468059663) (lf 8468059663)) (node (lf 60661447) (lf 8742240337846318) (lf 60661447) (lf 60661447)) (node (lf 63281837) (lf 11289871009812) (lf 63281837) (lf 63281837))) (node (node (lf 14592727393412) (lf 26220194844) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664330277) (lf 17341499861020) (lf 7664330277) (lf 7664330277)) (node (lf 16383207118022) (lf 14522125405192) (lf 16383207118022) (lf 16383207118022)) (node (lf 33484557013) (lf 11704605889574) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 13351210519684) (lf 206083) (lf 8387374836385852) (lf 13351210519684)) (node (lf 5263726380768838660) (lf 17061789054992) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471737907) (lf 14039999607838) (lf 8471737907) (lf 8471737907)) (node (lf 66435797) (lf 15971285258290) (lf 66435797) (lf 66435797))) (node (node (lf 7048439728771716) (lf 220469) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 7931189803) (lf 17337741752344) (lf 7931189803) (lf 7931189803)) (node (lf 13219822918814) (lf 7260373262034988) (lf 13219822918814) (lf 13219822918814)) (node (lf 16267907625) (lf 6624438924614668) (lf 16267907625) (lf 16267907625))) (node (node (lf 6581132813) (lf 202083) (lf 6581132813) (lf 6581132813)) (node (lf 32128196239) (lf 12528165338140) (lf 32128196239) (lf 32128196239)) (node (lf 31329718981) (lf 8881054487193652) (lf 31329718981) (lf 31329718981)) (node (lf 12885122300288046) (lf 16787446980628) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 78361) (lf 26213905438) (lf 78361) (lf 78361)) (node (lf 15719492133) (lf 13769684058140) (lf 15719492133) (lf 15719492133)) (node (lf 14390073069712) (lf 14523737596942) (lf 14390073069712) (lf 14390073069712)) (node (lf 31247927) (lf 14318927640614) (lf 31247927) (lf 31247927)))) (node (node (node (lf 39131781) (lf 198933) (lf 39131781) (lf 39131781)) (node (lf 13838863879) (lf 6766963657297936) (lf 13838863879) (lf 13838863879)) (node (lf 8740173341) (lf 8739764289181726) (lf 8740173341) (lf 8740173341)) (node (lf 124645) (lf 15971288404030) (lf 124645) (lf 124645))) (node (node (lf 6047408653) (lf 198973) (lf 6047408653) (lf 6047408653)) (node (lf 6588487181) (lf 11565288411160) (lf 6588487181) (lf 6588487181)) (node (lf 50691260) (lf 7050091661656108) (lf 50691260) (lf 50691260)) (node (lf 33483510473) (lf 6626363069977612) (lf 33483510473) (lf 33483510473))) (node (node (lf 27955371144) (lf 207221) (lf 27955371144) (lf 27955371144)) (node (lf 6588486161) (lf 14591099686940) (lf 6588486161) (lf 6588486161)) (node (lf 53843595) (lf 17343110479930) (lf 53843595) (lf 53843595)) (node (lf 15195755057) (lf 6626091413294116) (lf 15195755057) (lf 15195755057))) (node (node (lf 15481371) (lf 14594746656812) (lf 15481371) (lf 15481371)) (node (lf 12943601780884) (lf 16521157978140) (lf 12943601780884) (lf 12943601780884)) (node (lf 32941386389) (lf 16383594257428) (lf 32941386389) (lf 32941386389)) (node (lf 33485089513) (lf 12942094397482) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 39657095) (lf 199973) (lf 39657095) (lf 39657095)) (node (lf 15829952974470) (lf 6767925729979408) (lf 15829952974470) (lf 15829952974470)) (node (lf 5694805928496355356) (lf 6767379195386920) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 119525) (lf 14312745737224) (lf 119525) (lf 119525))) (node (node (lf 14041896524426) (lf 221513) (lf 14041896524426) (lf 14041896524426)) (node (lf 49633933) (lf 6767377047903256) (lf 49633933) (lf 49633933)) (node (lf 5840189336935760900) (lf 6415948594047022) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65920747) (lf 8175712404011020) (lf 65920747) (lf 65920747))) (node (node (lf 11422413333) (lf 14594739316752) (lf 11422413333) (lf 11422413333)) (node (lf 7933291059) (lf 12530312829980) (lf 7933291059) (lf 7933291059)) (node (lf 58038981) (lf 8740318608402496) (lf 58038981) (lf 58038981)) (node (lf 16808995381) (lf 12254093272100) (lf 16808995381) (lf 16808995381))) (node (node (lf 25677346447) (lf 14594751899712) (lf 25677346447) (lf 25677346447)) (node (lf 5588619561984091158) (lf 6133921711937566) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 14525086070822) (lf 108231) (lf 108231)) (node (lf 128747) (lf 25248690224) (lf 128747) (lf 128747))))) (node (node (node (node (lf 34323) (lf 64113) (lf 8597929972496434) (lf 34323)) (node (lf 12817) (lf 8876926486720528) (lf 12817) (lf 12817)) (node (lf 8739121705) (lf 7260371382986782) (lf 8739121705) (lf 8739121705)) (node (lf 113363) (lf 25254721584) (lf 113363) (lf 113363))) (node (node (lf 27015844485) (lf 198961) (lf 27015844485) (lf 27015844485)) (node (lf 14105727497) (lf 11840162641944) (lf 14105727497) (lf 14105727497)) (node (lf 8470158879) (lf 6345167264046124) (lf 8470158879) (lf 8470158879)) (node (lf 61198023) (lf 12937530994696) (lf 61198023) (lf 61198023))) (node (node (lf 23529856651) (lf 214359) (lf 23529856651) (lf 23529856651)) (node (lf 14910508559) (lf 7472301445513240) (lf 14910508559) (lf 14910508559)) (node (lf 14112034373) (lf 8738255413472308) (lf 14112034373) (lf 14112034373)) (node (lf 66427565) (lf 14315701684244) (lf 66427565) (lf 66427565))) (node (node (lf 14433815) (lf 26222821404) (lf 14433815) (lf 14433815)) (node (lf 8201201173) (lf 14043220831260) (lf 8201201173) (lf 8201201173)) (node (lf 16383071587470) (lf 28355620872) (lf 16383071587470) (lf 16383071587470)) (node (lf 34021427893) (lf 22294847526) (lf 34021427893) (lf 34021427893)))) (node (node (node (lf 9703941) (lf 220423) (lf 8600954971672636) (lf 9703941)) (node (lf 30781297317) (lf 6132957760207888) (lf 30781297317) (lf 30781297317)) (node (lf 16524801587) (lf 17338547074078) (lf 16524801587) (lf 16524801587)) (node (lf 54885) (lf 28369779768) (lf 54885) (lf 54885))) (node (node (lf 11279883) (lf 219447) (lf 11279883) (lf 11279883)) (node (lf 5372024291182269986) (lf 6344065068055576) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8740696625) (lf 8878854390179884) (lf 8740696625) (lf 8740696625)) (node (lf 6489413298765205544) (lf 8595176093132812) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 4463113) (lf 201065) (lf 4463113) (lf 4463113)) (node (lf 16380782793870) (lf 14039999593500) (lf 16380782793870) (lf 16380782793870)) (node (lf 31329718921) (lf 7190830493237302) (lf 31329718921) (lf 31329718921)) (node (lf 32409243311) (lf 8597238751192084) (lf 32409243311) (lf 32409243311))) (node (node (lf 14955017) (lf 14594742986782) (lf 14955017) (lf 14955017)) (node (lf 5552520258781471764) (lf 16518473613340) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 108115) (lf 16383592684558) (lf 108115) (lf 108115)) (node (lf 65400503) (lf 14320001386534) (lf 65400503) (lf 65400503)))) (node (node (node (lf 51718789) (lf 213273) (lf 51718789) (lf 51718789)) (node (lf 5299825683971458054) (lf 8878025998356496) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16793237045) (lf 8880639217540126) (lf 16793237045) (lf 16793237045)) (node (lf 118467) (lf 31193931880) (lf 118467) (lf 118467))) (node (node (lf 4829408839209325572) (lf 201023) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8200149541) (lf 8878027072098328) (lf 8200149541) (lf 8200149541)) (node (lf 99907) (lf 8457466555695148) (lf 99907) (lf 99907)) (node (lf 8742248285587656) (lf 12250870472716) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 13381139) (lf 213369) (lf 13381139) (lf 13381139)) (node (lf 15179471377) (lf 11980286482460) (lf 15179471377) (lf 15179471377)) (node (lf 10354461197) (lf 8458018995867712) (lf 10354461197) (lf 10354461197)) (node (lf 63299281) (lf 6274522567693348) (lf 63299281) (lf 63299281))) (node (node (lf 21247108234) (lf 13426113413166) (lf 21247108234) (lf 21247108234)) (node (lf 16792832788628) (lf 17349552955420) (lf 16792832788628) (lf 16792832788628)) (node (lf 8600134121530516) (lf 14523743364132) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484826840) (lf 16790399774762) (lf 33484826840) (lf 33484826840)))) (node (node (node (lf 52252295) (lf 208165) (lf 52252295) (lf 52252295)) (node (lf 5513169417) (lf 17336668025872) (lf 5513169417) (lf 5513169417)) (node (lf 34007775925) (lf 8878441536445480) (lf 34007775925) (lf 34007775925)) (node (lf 125669) (lf 11425699351560) (lf 125669) (lf 125669))) (node (node (lf 10607664647) (lf 216397) (lf 10607664647) (lf 10607664647)) (node (lf 8468586027) (lf 7049264343574552) (lf 8468586027) (lf 8468586027)) (node (lf 30788651653) (lf 13217510224942) (lf 30788651653) (lf 30788651653)) (node (lf 61707947) (lf 6625951021549582) (lf 61707947) (lf 61707947))) (node (node (lf 4974933052512019460) (lf 13423423281176) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420680164066322) (lf 14591904996380) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 106063) (lf 8883529998987328) (lf 106063) (lf 106063)) (node (lf 6705586425683814452) (lf 12941289091108) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 25543128206) (lf 17068653080640) (lf 25543128206) (lf 25543128206)) (node (lf 25683644055) (lf 6767240414255134) (lf 25683644055) (lf 25683644055)) (node (lf 102039) (lf 16383598976038) (lf 102039) (lf 102039)) (node (lf 26130210416700) (lf 13081949796400) (lf 26130210416700) (lf 26130210416700))))) (node (node (node (node (lf 75397) (lf 57921) (lf 16380497262648) (lf 75397)) (node (lf 20003) (lf 11976528377872) (lf 20003) (lf 20003)) (node (lf 16255314457) (lf 8878852511131678) (lf 16255314457) (lf 16255314457)) (node (lf 108235) (lf 31999188016) (lf 108235) (lf 108235))) (node (node (lf 27017945737) (lf 197939) (lf 27017945737) (lf 27017945737)) (node (lf 31317118601) (lf 20416313368) (lf 31317118601) (lf 31317118601)) (node (lf 50691767) (lf 7471067179277356) (lf 50691767) (lf 50691767)) (node (lf 62770855) (lf 14318919776264) (lf 62770855) (lf 62770855))) (node (node (lf 7258857692533894) (lf 212315) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 23533014671) (lf 8880500973279256) (lf 23533014671) (lf 23533014671)) (node (lf 22553966185480) (lf 7190830224801844) (lf 22553966185480) (lf 22553966185480)) (node (lf 17349581838508) (lf 11702187873300) (lf 17349581838508) (lf 17349581838508))) (node (node (lf 40185479) (lf 32263430172) (lf 40185479) (lf 40185479)) (node (lf 15717393941) (lf 17066889341980) (lf 15717393941) (lf 15717393941)) (node (lf 32401366729) (lf 28374536200) (lf 32401366729) (lf 32401366729)) (node (lf 8883537143515316) (lf 12254361707558) (lf 8883537143515316) (lf 8883537143515316)))) (node (node (node (lf 18094597) (lf 198925) (lf 18094597) (lf 18094597)) (node (lf 30783396517) (lf 6766276462525456) (lf 30783396517) (lf 30783396517)) (node (lf 5658706694147429402) (lf 7472302250819614) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 54887) (lf 31999188024) (lf 54887) (lf 54887))) (node (node (lf 53287563) (lf 205113) (lf 53287563) (lf 53287563)) (node (lf 23399061130) (lf 7469964983286808) (lf 23399061130) (lf 23399061130)) (node (lf 17070641) (lf 7260510700989484) (lf 17070641) (lf 17070641)) (node (lf 32407670441) (lf 11288799365132) (lf 32407670441) (lf 32407670441))) (node (node (lf 19499129481) (lf 197999) (lf 19499129481) (lf 19499129481)) (node (lf 6589012497) (lf 17338547059740) (lf 6589012497) (lf 6589012497)) (node (lf 8177644761352328) (lf 8879680366084150) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772943) (lf 16787446984724) (lf 62772943) (lf 62772943))) (node (node (lf 20574709896) (lf 13423427475496) (lf 20574709896) (lf 20574709896)) (node (lf 32932981427) (lf 17344184225820) (lf 32932981427) (lf 32932981427)) (node (lf 124627) (lf 28358762516) (lf 124627) (lf 124627)) (node (lf 126647) (lf 13079533871146) (lf 126647) (lf 126647)))) (node (node (node (lf 3936775) (lf 218397) (lf 3936775) (lf 3936775)) (node (lf 24606232199) (lf 6767238535206928) (lf 24606232199) (lf 24606232199)) (node (lf 8740170285) (lf 8742238190362654) (lf 8740170285) (lf 8740170285)) (node (lf 16661580728514) (lf 16798746208360) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 23257750155) (lf 200005) (lf 23257750155) (lf 23257750155)) (node (lf 10559441249522700) (lf 11840166320152) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 104131) (lf 7473128763594796) (lf 104131) (lf 104131)) (node (lf 8742248285573288) (lf 16786373238796) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 47000211) (lf 211325) (lf 47000211) (lf 47000211)) (node (lf 15183667729) (lf 13217241782300) (lf 15183667729) (lf 15183667729)) (node (lf 44580505612) (lf 7473131447949376) (lf 44580505612) (lf 44580505612)) (node (lf 124531) (lf 8174478674646052) (lf 124531) (lf 124531))) (node (node (lf 7612941) (lf 13426115510326) (lf 7612941) (lf 7612941)) (node (lf 7664854551) (lf 6344753068134430) (lf 7664854551) (lf 7664854551)) (node (lf 61011) (lf 28374550564) (lf 61011) (lf 61011)) (node (lf 128635) (lf 8175716430542890) (lf 128635) (lf 128635)))) (node (node (node (lf 9808646663) (lf 204071) (lf 9808646663) (lf 9808646663)) (node (lf 14105727527) (lf 7472300371771408) (lf 14105727527) (lf 14105727527)) (node (lf 17343127578796) (lf 13216704918568) (lf 17343127578796) (lf 17343127578796)) (node (lf 64342693) (lf 8174200038640648) (lf 64342693) (lf 64342693))) (node (node (lf 10615528967) (lf 215375) (lf 10615528967) (lf 10615528967)) (node (lf 6589009423) (lf 6767926803721240) (lf 6589009423) (lf 6589009423)) (node (lf 8036082504795268) (lf 7261198164197422) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 66442957) (lf 12938336296974) (lf 66442957) (lf 66442957))) (node (node (lf 28628560531) (lf 13426107645976) (lf 28628560531) (lf 28628560531)) (node (lf 32662972051) (lf 12531118139420) (lf 32662972051) (lf 32662972051)) (node (lf 22967089927182) (lf 8883531878035534) (lf 22967089927182) (lf 22967089927182)) (node (lf 33484564181) (lf 6909078220601380) (lf 33484564181) (lf 33484564181))) (node (node (lf 8141329) (lf 16521179750484) (lf 8141329) (lf 8141329)) (node (lf 16930540709014) (lf 8737565265909790) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385173) (lf 22838800426) (lf 65385173) (lf 65385173)) (node (lf 34021423805) (lf 16380497262640) (lf 34021423805) (lf 34021423805))))) (node (node (node (node (lf 99975) (lf 201607) (lf 16798721298488) (lf 99975)) (node (lf 7125357093) (lf 13213483677712) (lf 7125357093) (lf 7125357093)) (node (lf 16255308313) (lf 8456777481874462) (lf 16255308313) (lf 16255308313)) (node (lf 104091) (lf 13080613125170) (lf 104091) (lf 104091))) (node (node (lf 7047339141565572) (lf 207155) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15965644998792) (lf 14176633763864) (lf 15965644998792) (lf 15965644998792)) (node (lf 25683648159) (lf 6415948325611564) (lf 25683648159) (lf 25683648159)) (node (lf 119401) (lf 14319993522184) (lf 119401) (lf 119401))) (node (node (lf 7259959083209862) (lf 207763) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123999887) (lf 11566088993820) (lf 32123999887) (lf 32123999887)) (node (lf 28104298121) (lf 8738942608244788) (lf 28104298121) (lf 28104298121)) (node (lf 15195754031) (lf 8596688995374100) (lf 15195754031) (lf 15195754031))) (node (node (lf 41758343) (lf 13423424854046) (lf 41758343) (lf 41758343)) (node (lf 7664323093) (lf 28476208156) (lf 7664323093) (lf 7664323093)) (node (lf 28105347729) (lf 14525079255052) (lf 28105347729) (lf 28105347729)) (node (lf 8883537139837108) (lf 15965226037286) (lf 8883537139837108) (lf 8883537139837108)))) (node (node (node (lf 37032581) (lf 206093) (lf 37032581) (lf 37032581)) (node (lf 15692244011652) (lf 8877338803584016) (lf 15692244011652) (lf 15692244011652)) (node (lf 5660817893911712794) (lf 8739489411272734) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 58947) (lf 15971287879740) (lf 58947) (lf 58947))) (node (node (lf 44906123) (lf 215355) (lf 44906123) (lf 44906123)) (node (lf 31452649098) (lf 6063277284020248) (lf 31452649098) (lf 31452649098)) (node (lf 33337) (lf 13217241789484) (lf 33337) (lf 33337)) (node (lf 32407669449) (lf 6626088192068620) (lf 32407669449) (lf 32407669449))) (node (node (lf 19498866824) (lf 199029) (lf 19498866824) (lf 19498866824)) (node (lf 15179472425) (lf 12529507520540) (lf 15179472425) (lf 15179472425)) (node (lf 20748875) (lf 14182002491450) (lf 20748875) (lf 20748875)) (node (lf 62758575) (lf 8600949602963476) (lf 62758575) (lf 62758575))) (node (node (lf 29031214216) (lf 12392608852012) (lf 29031214216) (lf 29031214216)) (node (lf 25414683285) (lf 17344721098780) (lf 25414683285) (lf 25414683285)) (node (lf 23380213670980) (lf 14525349788692) (lf 23380213670980) (lf 23380213670980)) (node (lf 31779385) (lf 12254898578474) (lf 31779385) (lf 31779385)))) (node (node (node (lf 37556871) (lf 217375) (lf 37556871) (lf 37556871)) (node (lf 12530342776454) (lf 8456225847008272) (lf 12530342776454) (lf 12530342776454)) (node (lf 16794286621) (lf 7470929203451944) (lf 16794286621) (lf 16794286621)) (node (lf 27576869) (lf 5991119685426184) (lf 27576869) (lf 27576869))) (node (node (lf 27560059533) (lf 211273) (lf 27560059533) (lf 27560059533)) (node (lf 45438605) (lf 7470927055968280) (lf 45438605) (lf 45438605)) (node (lf 13578310213) (lf 8881053413451820) (lf 13578310213) (lf 13578310213)) (node (lf 122603) (lf 15961736376332) (lf 122603) (lf 122603))) (node (node (lf 11415071251) (lf 26210220048) (lf 11415071251) (lf 11415071251)) (node (lf 5480322201191733264) (lf 16515789248540) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 54893253) (lf 7473268886903872) (lf 54893253) (lf 54893253)) (node (lf 65922739) (lf 12941289087012) (lf 65922739) (lf 65922739))) (node (node (lf 9996488740972556) (lf 33337176122) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8470160935) (lf 7470652983365662) (lf 8470160935) (lf 8470160935)) (node (lf 111315) (lf 14522670142502) (lf 111315) (lf 111315)) (node (lf 129787) (lf 23905461296) (lf 129787) (lf 129787)))) (node (node (node (lf 4758337232222555140) (lf 199979) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7663276581) (lf 8880225021628432) (lf 7663276581) (lf 7663276581)) (node (lf 17343127578796) (lf 8738940997632040) (lf 17343127578796) (lf 17343127578796)) (node (lf 27577895) (lf 6696731277808648) (lf 27577895) (lf 27577895))) (node (node (lf 23526186635) (lf 211285) (lf 23526186635) (lf 23526186635)) (node (lf 14911036943) (lf 13214557434904) (lf 14911036943) (lf 14911036943)) (node (lf 20745735) (lf 8879679292342318) (lf 20745735) (lf 20745735)) (node (lf 63294157) (lf 14318921349134) (lf 63294157) (lf 63294157))) (node (node (lf 12389946041476) (lf 26216517660) (lf 12389946041476) (lf 12389946041476)) (node (lf 32527967890) (lf 14180391872540) (lf 32527967890) (lf 32527967890)) (node (lf 28105870991) (lf 8883536441438320) (lf 28105870991) (lf 28105870991)) (node (lf 32947153589) (lf 16795512662052) (lf 32947153589) (lf 32947153589))) (node (node (lf 15897) (lf 17350645315704) (lf 15897) (lf 15897)) (node (lf 7664855593) (lf 7471065300229150) (lf 7664855593) (lf 7664855593)) (node (lf 65385113) (lf 14526160865322) (lf 65385113) (lf 65385113)) (node (lf 65920703) (lf 12943168139314) (lf 65920703) (lf 65920703)))))) (node (node (node (node (node (lf 9735) (lf 64609470) (lf 6697973865543730) (lf 9735)) (node (lf 14865) (lf 6765864145661968) (lf 14865) (lf 14865)) (node (lf 7664849433) (lf 12390727444510) (lf 7664849433) (lf 7664849433)) (node (lf 63051) (lf 16795916888106) (lf 63051) (lf 63051))) (node (node (lf 27017941639) (lf 211245) (lf 27017941639) (lf 27017941639)) (node (lf 14103628297) (lf 8883523556536336) (lf 14103628297) (lf 14103628297)) (node (lf 8471211567) (lf 8742239532539944) (lf 8471211567) (lf 8471211567)) (node (lf 27037223) (lf 27952963592) (lf 27037223) (lf 27037223))) (node (node (lf 23529857679) (lf 221525) (lf 23529857679) (lf 23529857679)) (node (lf 14914706987) (lf 7050088977301528) (lf 14914706987) (lf 14914706987)) (node (lf 54365831) (lf 8882977827250222) (lf 54365831) (lf 54365831)) (node (lf 66439885) (lf 6274108103346196) (lf 66439885) (lf 66439885))) (node (node (lf 14592728181380) (lf 51147804) (lf 14592728181380) (lf 14592728181380)) (node (lf 7664330261) (lf 24442858524) (lf 7664330261) (lf 7664330261)) (node (lf 14321487285390) (lf 14522662278152) (lf 14321487285390) (lf 14321487285390)) (node (lf 33484556981) (lf 6626366559638566) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 68101) (lf 207763) (lf 15970885226556) (lf 68101)) (node (lf 5263726381305709572) (lf 17336668010512) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8471737899) (lf 14589757518878) (lf 8471737899) (lf 8471737899)) (node (lf 66435789) (lf 16383602121778) (lf 66435789) (lf 66435789))) (node (node (lf 71179) (lf 210231) (lf 71179) (lf 71179)) (node (lf 14376787499) (lf 5921852599843864) (lf 14376787499) (lf 14376787499)) (node (lf 98881) (lf 7471479496140844) (lf 98881) (lf 98881)) (node (lf 6489413298765219880) (lf 5780426305054732) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 4464137) (lf 207203) (lf 4464137) (lf 4464137)) (node (lf 13080233331854) (lf 21221620764) (lf 13080233331854) (lf 13080233331854)) (node (lf 31325522569) (lf 13218583966774) (lf 31325522569) (lf 31325522569)) (node (lf 63299307) (lf 12251945788436) (lf 63299307) (lf 63299307))) (node (node (lf 6564361) (lf 13426109218846) (lf 6564361) (lf 6564361)) (node (lf 15719492117) (lf 14044563013660) (lf 15719492117) (lf 15719492117)) (node (lf 16520780028048) (lf 28357193742) (lf 16520780028048) (lf 16520780028048)) (node (lf 65400563) (lf 8175715893671974) (lf 65400563) (lf 65400563)))) (node (node (node (lf 43326085) (lf 202005) (lf 43326085) (lf 43326085)) (node (lf 5298136284355380230) (lf 7048438636105744) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16794286651) (lf 8880501778585630) (lf 16794286651) (lf 16794286651)) (node (lf 117443) (lf 16383605267518) (lf 117443) (lf 117443))) (node (node (lf 10342375949) (lf 203069) (lf 10342375949) (lf 10342375949)) (node (lf 8199099941) (lf 6766964731039768) (lf 8199099941) (lf 8199099941)) (node (lf 50691260) (lf 7190829151060012) (lf 50691260) (lf 50691260)) (node (lf 33483510441) (lf 6907838048785420) (lf 33483510441) (lf 33483510441))) (node (node (lf 27955370120) (lf 209269) (lf 27955370120) (lf 27955370120)) (node (lf 15179471401) (lf 16515252375580) (lf 15179471401) (lf 15179471401)) (node (lf 54367883) (lf 17074673999930) (lf 54367883) (lf 54367883)) (node (lf 29679153) (lf 14315974315044) (lf 29679153) (lf 29679153))) (node (node (lf 15482395) (lf 16518892019756) (lf 15482395) (lf 15482395)) (node (lf 16792832795812) (lf 17070915889180) (lf 16792832795812) (lf 16792832795812)) (node (lf 32939281045) (lf 16795911120916) (lf 32939281045) (lf 32939281045)) (node (lf 33484559065) (lf 13079533875242) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 43851399) (lf 202021) (lf 43851399) (lf 43851399)) (node (lf 86569) (lf 8878988071037968) (lf 86569) (lf 86569)) (node (lf 5696917197384345644) (lf 7259960408300584) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 64344805) (lf 5991532002289672) (lf 64344805) (lf 64344805))) (node (node (lf 14041895736452) (lf 211277) (lf 14041895736452) (lf 14041895736452)) (node (lf 12942525941900) (lf 8456226920750104) (lf 12942525941900) (lf 12942525941900)) (node (lf 28642218693) (lf 12392874928174) (lf 28642218693) (lf 28642218693)) (node (lf 62772939) (lf 8386818638116876) (lf 62772939) (lf 62772939))) (node (node (lf 11416119813) (lf 16518884679696) (lf 11416119813) (lf 11416119813)) (node (lf 7933290003) (lf 23369112604) (lf 7933290003) (lf 7933290003)) (node (lf 53840525) (lf 8881056097806400) (lf 53840525) (lf 53840525)) (node (lf 16271059509) (lf 6626916047021092) (lf 16271059509) (lf 16271059509))) (node (node (lf 25677344399) (lf 16518897262656) (lf 25677344399) (lf 25677344399)) (node (lf 5588619561984085014) (lf 6345027946043422) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126675) (lf 14526159816742) (lf 126675) (lf 126675)) (node (lf 129661) (lf 54554672) (lf 129661) (lf 129661))))) (node (node (node (node (lf 4650039322884967428) (lf 64065) (lf 8386961177345074) (lf 4650039322884967428)) (node (lf 33305) (lf 10877012555792) (lf 33305) (lf 33305)) (node (lf 8739121689) (lf 7471477617092638) (lf 8739121689) (lf 8739121689)) (node (lf 113355) (lf 28369254448) (lf 113355) (lf 113355))) (node (node (lf 22722974341) (lf 201009) (lf 22722974341) (lf 22722974341)) (node (lf 14107824649) (lf 11977602119704) (lf 14107824649) (lf 14107824649)) (node (lf 11193036841708590) (lf 6415536008748076) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 61197991) (lf 27952967688) (lf 61197991) (lf 61197991))) (node (node (lf 23529856647) (lf 217431) (lf 23529856647) (lf 23529856647)) (node (lf 5444222897855681550) (lf 8457463871340568) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14112033289) (lf 13218315531316) (lf 14112033289) (lf 14112033289)) (node (lf 17349581850828) (lf 8596276678510612) (lf 17349581850828) (lf 17349581850828))) (node (node (lf 14429703) (lf 26894700572) (lf 14429703) (lf 14429703)) (node (lf 15719492147) (lf 14180660309020) (lf 15719492147) (lf 15719492147)) (node (lf 28105874121) (lf 14525078206472) (lf 28105874121) (lf 28105874121)) (node (lf 34021419701) (lf 12941557522470) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 18092549) (lf 198921) (lf 15970887323716) (lf 18092549)) (node (lf 24337795717) (lf 6344063994313744) (lf 24337795717) (lf 24337795717)) (node (lf 8202769947) (lf 7050089782607902) (lf 8202769947) (lf 8202769947)) (node (lf 58981) (lf 28371355704) (lf 58981) (lf 58981))) (node (node (lf 37558923) (lf 198969) (lf 37558923) (lf 37558923)) (node (lf 5372023466279846922) (lf 6414433812757528) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17071673) (lf 12530045447212) (lf 17071673) (lf 17071673)) (node (lf 6489413298764681256) (lf 5992632050796556) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 6581131785) (lf 202089) (lf 6581131785) (lf 6581131785)) (node (lf 16380782791822) (lf 14589757504540) (lf 16380782791822) (lf 16380782791822)) (node (lf 8177645701663940) (lf 7472305472045110) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63299279) (lf 12939141607444) (lf 63299279) (lf 63299279))) (node (node (lf 9855475836790792) (lf 16518888349726) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5552520258781464596) (lf 17068231524380) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 43603) (lf 14521860114452) (lf 43603) (lf 43603)) (node (lf 126707) (lf 12254897004586) (lf 126707) (lf 126707)))) (node (node (node (lf 51726981) (lf 211229) (lf 51726981) (lf 51726981)) (node (lf 24607806119) (lf 6133919832889360) (lf 24607806119) (lf 24607806119)) (node (lf 8202770973) (lf 8458839066191902) (lf 8202770973) (lf 8202770973)) (node (lf 124651) (lf 31999238254) (lf 124651) (lf 124651))) (node (node (lf 4830534739116168196) (lf 209815) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 6588484109) (lf 6133920906631192) (lf 6588484109) (lf 6588484109)) (node (lf 35395) (lf 8738941534502956) (lf 35395) (lf 35395)) (node (lf 8742248285587624) (lf 18805186572) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 13383187) (lf 215971) (lf 13383187) (lf 13383187)) (node (lf 8737018385) (lf 12392604915740) (lf 8737018385) (lf 8737018385)) (node (lf 44580508740) (lf 8739493974675520) (lf 44580508740) (lf 44580508740)) (node (lf 32409244369) (lf 11704337454116) (lf 32409244369) (lf 32409244369))) (node (node (lf 7616013) (lf 16518892544046) (lf 7616013) (lf 7616013)) (node (lf 93751) (lf 17350626701340) (lf 93751) (lf 93751)) (node (lf 8599858840176788) (lf 28362960932) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17144231350488) (lf 6697972791801898) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 6977933276680327) (lf 197927) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14103629349) (lf 7050087903559696) (lf 14103629349) (lf 14103629349)) (node (lf 34007775917) (lf 12392069621800) (lf 34007775917) (lf 34007775917)) (node (lf 117445) (lf 11425701448712) (lf 117445) (lf 117445))) (node (node (lf 6316368399) (lf 218445) (lf 6316368399) (lf 6316368399)) (node (lf 6589011471) (lf 7471476811786264) (lf 6589011471) (lf 6589011471)) (node (lf 30791801541) (lf 17065815602222) (lf 30791801541) (lf 30791801541)) (node (lf 66446059) (lf 6626088460504078) (lf 66446059) (lf 66446059))) (node (node (lf 4974933053048890372) (lf 13423691717656) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955041973266) (lf 16516057685020) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14918915599) (lf 8742244364378188) (lf 14918915599) (lf 14918915599)) (node (lf 6705727163172169780) (lf 27960307748) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 25543126158) (lf 17343530989632) (lf 25543126158) (lf 25543126158)) (node (lf 33201942183) (lf 7259821627168798) (lf 33201942183) (lf 33201942183)) (node (lf 126615) (lf 16795915839526) (lf 126615) (lf 126615)) (node (lf 66451133) (lf 13494268229680) (lf 66451133) (lf 66451133))))) (node (node (node (node (lf 99973) (lf 197891) (lf 16792815695928) (lf 99973)) (node (lf 22051) (lf 12388846811152) (lf 22051) (lf 22051)) (node (lf 8739115545) (lf 12528166399006) (lf 8739115545) (lf 8739115545)) (node (lf 128723) (lf 28366630962) (lf 128723) (lf 128723))) (node (node (lf 27022140041) (lf 199987) (lf 27022140041) (lf 27022140041)) (node (lf 31317117577) (lf 13214557419544) (lf 31317117577) (lf 31317117577)) (node (lf 25954180767) (lf 8456229605104684) (lf 25954180767) (lf 25954180767)) (node (lf 64868007) (lf 8175711867140104) (lf 64868007) (lf 64868007))) (node (node (lf 7259957204161670) (lf 215387) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123999911) (lf 8458838260885528) (lf 32123999911) (lf 32123999911)) (node (lf 22553966184456) (lf 7261198969503796) (lf 22553966184456) (lf 22553966184456)) (node (lf 17348774959276) (lf 6274520420209684) (lf 17348774959276) (lf 17348774959276))) (node (node (lf 48050839) (lf 33337176092) (lf 48050839) (lf 48050839)) (node (lf 8202250789) (lf 17341768297500) (lf 8202250789) (lf 8202250789)) (node (lf 28105872017) (lf 16383591111688) (lf 28105872017) (lf 28105872017)) (node (lf 8883537143507124) (lf 6626916315456550) (lf 8883537143507124) (lf 8883537143507124)))) (node (node (node (lf 9710085) (lf 199949) (lf 9710085) (lf 9710085)) (node (lf 12392635386500) (lf 7469963909544976) (lf 12392635386500) (lf 12392635386500)) (node (lf 5660817894048293930) (lf 8457464676646942) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 58983) (lf 32804497464) (lf 58983) (lf 58983))) (node (node (lf 40705675) (lf 208185) (lf 40705675) (lf 40705675)) (node (lf 31452649643) (lf 8455127409114136) (lf 31452649643) (lf 31452649643)) (node (lf 33341) (lf 7471616935095340) (lf 33341) (lf 33341)) (node (lf 33481412297) (lf 6625950753114124) (lf 33481412297) (lf 33481412297))) (node (node (lf 28089589389) (lf 205711) (lf 28089589389) (lf 28089589389)) (node (lf 15179472429) (lf 11842310131740) (lf 15179472429) (lf 15179472429)) (node (lf 8177645701663880) (lf 8742241411588150) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772911) (lf 6909076073117716) (lf 62772911) (lf 62772911))) (node (node (lf 14863981684872) (lf 13426111840296) (lf 14863981684872) (lf 14863981684872)) (node (lf 24340417173) (lf 14595931543580) (lf 24340417173) (lf 24340417173)) (node (lf 108179) (lf 14523739169812) (lf 108179) (lf 108179)) (node (lf 64868023) (lf 27961876522) (lf 64868023) (lf 64868023)))) (node (node (node (lf 10228231) (lf 220445) (lf 10228231) (lf 10228231)) (node (lf 31052354215) (lf 8456088408053776) (lf 31052354215) (lf 31052354215)) (node (lf 8740170269) (lf 8882975679766558) (lf 8740170269) (lf 8740170269)) (node (lf 117349) (lf 16799551514734) (lf 117349) (lf 117349))) (node (node (lf 27552717451) (lf 202053) (lf 27552717451) (lf 27552717451)) (node (lf 25412589221) (lf 6767239608948760) (lf 25412589221) (lf 25412589221)) (node (lf 100933) (lf 7473266202549292) (lf 100933) (lf 100933)) (node (lf 8742248285049000) (lf 12250872046604) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 47001235) (lf 213919) (lf 47001235) (lf 47001235)) (node (lf 5478632320136138768) (lf 13766999693340) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 54893259) (lf 8458293873776704) (lf 54893259) (lf 54893259)) (node (lf 30729779) (lf 8596691142857764) (lf 30729779) (lf 30729779))) (node (node (lf 16005653) (lf 26222821434) (lf 16005653) (lf 16005653)) (node (lf 15986880051) (lf 6415121812836382) (lf 15986880051) (lf 15986880051)) (node (lf 60999) (lf 15971281588260) (lf 60999) (lf 60999)) (node (lf 32831035) (lf 8386822664648746) (lf 32831035) (lf 32831035)))) (node (node (node (lf 9808654857) (lf 207143) (lf 9808654857) (lf 9808654857)) (node (lf 7661178377) (lf 8457462797598736) (lf 7661178377) (lf 7661178377)) (node (lf 33873296052) (lf 7190828614189096) (lf 33873296052) (lf 33873296052)) (node (lf 60132005) (lf 11700577260552) (lf 60132005) (lf 60132005))) (node (node (lf 10615537167) (lf 216399) (lf 10615537167) (lf 10615537167)) (node (lf 14911036967) (lf 7471614250740760) (lf 14911036967) (lf 14911036967)) (node (lf 8036632260609156) (lf 7472304398303278) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 66442925) (lf 6626913094231054) (lf 66442925) (lf 66442925))) (node (node (lf 24333593221) (lf 16518886776856) (lf 24333593221) (lf 24333593221)) (node (lf 24474904210) (lf 24174422044) (lf 24474904210) (lf 24474904210)) (node (lf 22967089925134) (lf 8742245438120020) (lf 22967089925134) (lf 22967089925134)) (node (lf 33484564149) (lf 14318927116324) (lf 33484564149) (lf 33484564149))) (node (node (lf 17055261) (lf 17345813477460) (lf 17055261) (lf 17055261)) (node (lf 16929599868054) (lf 8878302755313694) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994457) (lf 28364533802) (lf 56994457) (lf 56994457)) (node (lf 66435773) (lf 16792815695920) (lf 66435773) (lf 66435773))))) (node (node (node (node (lf 75403) (lf 201987) (lf 8386962519522364) (lf 75403)) (node (lf 5262036981152760836) (lf 13763241588752) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 5622748059043647512) (lf 8738252460682270) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 128667) (lf 14525357653042) (lf 128667) (lf 128667))) (node (node (lf 7048438653193348) (lf 211253) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31182900360) (lf 14588952197144) (lf 31182900360) (lf 31182900360)) (node (lf 50163375) (lf 12392606492716) (lf 50163375) (lf 50163375)) (node (lf 16270021193) (lf 15970871595016) (lf 16270021193) (lf 16270021193))) (node (node (lf 74257) (lf 220075) (lf 74257) (lf 74257)) (node (lf 25681546895) (lf 11840967949340) (lf 25681546895) (lf 25681546895)) (node (lf 31325523593) (lf 8879680097648692) (lf 31325523593) (lf 31325523593)) (node (lf 15195741743) (lf 12251944214548) (lf 15195741743) (lf 15195741743))) (node (node (lf 48053911) (lf 13423693290526) (lf 48053911) (lf 48053911)) (node (lf 15718443557) (lf 32241644572) (lf 15718443557) (lf 15718443557)) (node (lf 32401365649) (lf 14519711049742) (lf 32401365649) (lf 32401365649)) (node (lf 126583) (lf 16789862903846) (lf 126583) (lf 126583)))) (node (node (node (lf 39129733) (lf 208141) (lf 39129733) (lf 39129733)) (node (lf 15692245060228) (lf 6063276210278416) (lf 15692245060228) (lf 15692245060228)) (node (lf 96829) (lf 8880226900676638) (lf 96829) (lf 96829)) (node (lf 6381115388755739682) (lf 16383604743228) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 53302923) (lf 217403) (lf 53302923) (lf 53302923)) (node (lf 88621) (lf 6133646028722200) (lf 88621) (lf 88621)) (node (lf 33329) (lf 14591636567084) (lf 33329) (lf 33329)) (node (lf 32407669417) (lf 11701114131468) (lf 32407669417) (lf 32407669417))) (node (node (lf 14313150027912) (lf 200053) (lf 14313150027912) (lf 14313150027912)) (node (lf 8737021457) (lf 22563803164) (lf 8737021457) (lf 8737021457)) (node (lf 28089931) (lf 14594320924730) (lf 28089931) (lf 28089931)) (node (lf 8460704723606702) (lf 5992772710976548) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 29031213192) (lf 26217575468) (lf 29031213192) (lf 29031213192)) (node (lf 32932981413) (lf 14596199980060) (lf 32932981413) (lf 32932981413)) (node (lf 23376052127764) (lf 14526155098132) (lf 23376052127764) (lf 23376052127764)) (node (lf 16271069753) (lf 6626916852327466) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 39654023) (lf 218399) (lf 39654023) (lf 39654023)) (node (lf 15829952975015) (lf 8737700825816080) (lf 15829952975015) (lf 15829952975015)) (node (lf 8201198109) (lf 8737566608087080) (lf 8201198109) (lf 8201198109)) (node (lf 30722629) (lf 9776431897608) (lf 30722629) (lf 30722629))) (node (node (lf 11839114384516) (lf 213321) (lf 11839114384516) (lf 11839114384516)) (node (lf 25412586125) (lf 8456089481795608) (lf 25412586125) (lf 25412586125)) (node (lf 11427678725) (lf 8742240069410860) (lf 11427678725) (lf 11427678725)) (node (lf 128747) (lf 16786373242892) (lf 128747) (lf 128747))) (node (node (lf 7121154581) (lf 13421542128656) (lf 7121154581) (lf 7121154581)) (node (lf 5480322201191731216) (lf 17065547159580) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 28105345677) (lf 8739906291539008) (lf 28105345677) (lf 28105345677)) (node (lf 8813030826419378) (lf 27960303652) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 81439) (lf 13770118172736) (lf 81439) (lf 81439)) (node (lf 15986353703) (lf 8455815409192990) (lf 15986353703) (lf 15986353703)) (node (lf 111303) (lf 28363481126) (lf 111303) (lf 111303)) (node (lf 66451187) (lf 12943168136240) (lf 66451187) (lf 66451187)))) (node (node (node (lf 4758337233298133510) (lf 203051) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6587435529) (lf 8880499899537424) (lf 6587435529) (lf 6587435529)) (node (lf 97855) (lf 8879678487035944) (lf 97855) (lf 97855)) (node (lf 31252071) (lf 14316503847944) (lf 31252071) (lf 31252071))) (node (node (lf 27821153931) (lf 212309) (lf 27821153931) (lf 27821153931)) (node (lf 8468059687) (lf 14588952212504) (lf 8468059687) (lf 8468059687)) (node (lf 54366919) (lf 8739766436665390) (lf 54366919) (lf 54366919)) (node (lf 63294125) (lf 8175712672446478) (lf 63294125) (lf 63294125))) (node (node (lf 14588969297028) (lf 26217568284) (lf 14588969297028) (lf 14588969297028)) (node (lf 32528492178) (lf 14592710305820) (lf 32528492178) (lf 32528492178)) (node (lf 32132931215) (lf 14518904167432) (lf 32132931215) (lf 32132931215)) (node (lf 34022484709) (lf 8600951750447140) (lf 34022484709) (lf 34022484709))) (node (node (lf 15889) (lf 10464695169040) (lf 15889) (lf 15889)) (node (lf 7664855577) (lf 8456227726056478) (lf 7664855577) (lf 7664855577)) (node (lf 17071611154584) (lf 27961894442) (lf 17071611154584) (lf 17071611154584)) (node (lf 64872127) (lf 13080607617074) (lf 64872127) (lf 64872127)))))) (node (node (node (node (node (lf 9739) (lf 33619041470) (lf 14318930786354) (lf 9739)) (node (lf 33309) (lf 7469551592681488) (lf 33309) (lf 33309)) (node (lf 16255315497) (lf 6767790170073118) (lf 16255315497) (lf 16255315497)) (node (lf 63003) (lf 28366627888) (lf 63003) (lf 63003))) (node (node (lf 20573393541) (lf 219437) (lf 20573393541) (lf 20573393541)) (node (lf 7663276553) (lf 10878086297624) (lf 7663276553) (lf 7663276553)) (node (lf 8471211551) (lf 8882977021943848) (lf 8471211551) (lf 8471211551)) (node (lf 62771943) (lf 15961199501320) (lf 62771943) (lf 62771943))) (node (node (lf 27824824975) (lf 210263) (lf 27824824975) (lf 27824824975)) (node (lf 14910510607) (lf 7190826466705432) (lf 14910510607) (lf 14910510607)) (node (lf 8106588688450694) (lf 8883527583068206) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 66439853) (lf 11289873106964) (lf 66439853) (lf 66439853))) (node (node (lf 77335) (lf 25786598940) (lf 77335) (lf 77335)) (node (lf 15718443571) (lf 13218583964700) (lf 15718443571) (lf 15718443571)) (node (lf 16383207117966) (lf 28355616776) (lf 16383207117966) (lf 16383207117966)) (node (lf 33484548789) (lf 14316511712294) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 3412485) (lf 209815) (lf 16383202090044) (lf 3412485)) (node (lf 24338846373) (lf 5921851526102032) (lf 24338846373) (lf 24338846373)) (node (lf 8202774059) (lf 16513910207518) (lf 8202774059) (lf 8202774059)) (node (lf 33880910028) (lf 16795918985266) (lf 33880910028) (lf 33880910028))) (node (node (lf 3938827) (lf 213303) (lf 3938827) (lf 3938827)) (node (lf 14376785419) (lf 6062590089247768) (lf 14376785419) (lf 14376785419)) (node (lf 8740698681) (lf 8456641921968172) (lf 8740698681) (lf 8740698681)) (node (lf 6489131342348980264) (lf 6273007517968396) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6581132809) (lf 209251) (lf 6581132809) (lf 6581132809)) (node (lf 16380782793894) (lf 13215362726940) (lf 16380782793894) (lf 16380782793894)) (node (lf 31329723081) (lf 17066889344054) (lf 31329723081) (lf 31329723081)) (node (lf 32409245359) (lf 6626913899537428) (lf 32409245359) (lf 32409245359))) (node (node (lf 14955029) (lf 13770109259806) (lf 14955029) (lf 14955029)) (node (lf 15717386773) (lf 14182002491420) (lf 15717386773) (lf 15717386773)) (node (lf 16520780026000) (lf 14525079779342) (lf 16520780026000) (lf 16520780026000)) (node (lf 127735) (lf 8386822127777830) (lf 127735) (lf 127735)))) (node (node (node (lf 51714693) (lf 205077) (lf 51714693) (lf 51714693)) (node (lf 5299825684777029154) (lf 8455813530144784) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8202775085) (lf 8458426749328414) (lf 8202775085) (lf 8202775085)) (node (lf 120551) (lf 16795922131006) (lf 120551) (lf 120551))) (node (node (lf 10346570253) (lf 205117) (lf 10346570253) (lf 10346570253)) (node (lf 6051088909) (lf 7048439709847576) (lf 6051088909) (lf 6051088909)) (node (lf 99006) (lf 7261197895761964) (lf 99006) (lf 99006)) (node (lf 32407655081) (lf 14316504896524) (lf 32407655081) (lf 32407655081))) (node (node (lf 75283) (lf 203659) (lf 75283) (lf 75283)) (node (lf 8737020433) (lf 17065010286620) (lf 8737020433) (lf 8737020433)) (node (lf 8247326714725514) (lf 7191381591232576) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29676081) (lf 8174203796737060) (lf 29676081) (lf 29676081))) (node (node (lf 41760403) (lf 17068647837740) (lf 41760403) (lf 41760403)) (node (lf 16792832795796) (lf 17345794844700) (lf 16792832795796) (lf 16792832795796)) (node (lf 8600134121530564) (lf 14522132745252) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17144231350488) (lf 13491852308522) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 52240007) (lf 204069) (lf 52240007) (lf 52240007)) (node (lf 6587436581) (lf 13213483693072) (lf 6587436581) (lf 6587436581)) (node (lf 5696917197382768668) (lf 8456229068233768) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 61196997) (lf 14313551046664) (lf 61196997) (lf 61196997))) (node (node (lf 14041896524420) (lf 212301) (lf 14041896524420) (lf 14041896524420)) (node (lf 89647) (lf 8878439388961816) (lf 89647) (lf 89647)) (node (lf 30791799493) (lf 6767792317556782) (lf 30791799493) (lf 30791799493)) (node (lf 62772907) (lf 8597924872222732) (lf 62772907) (lf 62772907))) (node (node (lf 11422415381) (lf 26212317208) (lf 11422415381) (lf 11422415381)) (node (lf 5514450355327091730) (lf 13217510218780) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 58038925) (lf 8742242753765440) (lf 58038925) (lf 58038925)) (node (lf 16807930421) (lf 14317584933924) (lf 16807930421) (lf 16807930421))) (node (node (lf 21381065870) (lf 17068231524387) (lf 21381065870) (lf 21381065870)) (node (lf 25683650215) (lf 6415396690745374) (lf 25683650215) (lf 25683650215)) (node (lf 108183) (lf 28374551590) (lf 108183) (lf 108183)) (node (lf 16809519677) (lf 31165804592) (lf 16809519677) (lf 16809519677))))) (node (node (node (node (lf 69253) (lf 62065) (lf 27966601272) (lf 69253)) (node (lf 33297) (lf 11564209944592) (lf 33297) (lf 33297)) (node (lf 7664325145) (lf 8456640042919966) (lf 7664325145) (lf 7664325145)) (node (lf 128733) (lf 55418928) (lf 128733) (lf 128733))) (node (node (lf 27017941637) (lf 203057) (lf 27017941637) (lf 27017941637)) (node (lf 22726658697) (lf 12389920552984) (lf 22726658697) (lf 22726658697)) (node (lf 25954184879) (lf 11980289629228) (lf 25954184879) (lf 25954184879)) (node (lf 64872167) (lf 15961199505416) (lf 64872167) (lf 64872167))) (node (node (lf 27829026447) (lf 218455) (lf 27829026447) (lf 27829026447)) (node (lf 5444222897720151054) (lf 8738938850148376) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 22553966185540) (lf 17341499864116) (lf 22553966185540) (lf 22553966185540)) (node (lf 17349581850796) (lf 11427309964308) (lf 17349581850796) (lf 17349581850796))) (node (node (lf 40185491) (lf 27700010012) (lf 40185491) (lf 40185491)) (node (lf 7126927893) (lf 14592978742300) (lf 7126927893) (lf 7126927893)) (node (lf 32401366733) (lf 14525346642952) (lf 32401366733) (lf 32401366733)) (node (lf 32943483573) (lf 27960827942) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 5511685) (lf 201993) (lf 5511685) (lf 5511685)) (node (lf 30783394469) (lf 6414432739015696) (lf 30783394469) (lf 30783394469)) (node (lf 16524801579) (lf 7190827272011806) (lf 16524801579) (lf 16524801579)) (node (lf 51779) (lf 55418936) (lf 51779) (lf 51779))) (node (node (lf 40704651) (lf 201017) (lf 40704651) (lf 40704651)) (node (lf 5372024290913567754) (lf 10878093638680) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8740172337) (lf 6767929488075820) (lf 8740172337) (lf 8740172337)) (node (lf 33483510503) (lf 11288797267980) (lf 33483510503) (lf 33483510503))) (node (node (lf 12853773) (lf 207209) (lf 12853773) (lf 12853773)) (node (lf 6589012521) (lf 16513910193180) (lf 6589012521) (lf 6589012521)) (node (lf 7614145052117128) (lf 8457467897872438) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 63299247) (lf 13488899518484) (lf 63299247) (lf 63299247))) (node (node (lf 20574972553) (lf 17068644167710) (lf 20574972553) (lf 20574972553)) (node (lf 25414690469) (lf 17343110479900) (lf 25414690469) (lf 25414690469)) (node (lf 109267) (lf 14522128550932) (lf 109267) (lf 109267)) (node (lf 64874167) (lf 22831718442) (lf 64874167) (lf 64874167)))) (node (node (node (lf 6907426824589445) (lf 212253) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 23532490375) (lf 6345026066995216) (lf 23532490375) (lf 23532490375)) (node (lf 16793237037) (lf 8740314044999710) (lf 16793237037) (lf 16793237037)) (node (lf 120515) (lf 32804544628) (lf 120515) (lf 120515))) (node (node (lf 4830535838627795972) (lf 222127) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8200149517) (lf 6345027140737048) (lf 8200149517) (lf 8200149517)) (node (lf 101059) (lf 8879679023906860) (lf 101059) (lf 101059)) (node (lf 8460291869348008) (lf 12938067861516) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 39660179) (lf 199555) (lf 39660179) (lf 39660179)) (node (lf 15183667753) (lf 12530044393500) (lf 15183667753) (lf 15183667753)) (node (lf 22825220474892) (lf 8880231464079424) (lf 22825220474892) (lf 22825220474892)) (node (lf 63296209) (lf 6626366291203108) (lf 63296209) (lf 63296209))) (node (node (lf 3899402765) (lf 13426114986036) (lf 3899402765) (lf 3899402765)) (node (lf 8470687283) (lf 6063278089326622) (lf 8470687283) (lf 8470687283)) (node (lf 8600133718083732) (lf 14525085546532) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484820696) (lf 6909079025907754) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 70153) (lf 200999) (lf 70153) (lf 70153)) (node (lf 7663276583) (lf 7190825392963600) (lf 7663276583) (lf 7663276583)) (node (lf 34006723245) (lf 6767791512250408) (lf 34006723245) (lf 34006723245)) (node (lf 117413) (lf 6626087655197704) (lf 117413) (lf 117413))) (node (node (lf 10615529999) (lf 210255) (lf 10615529999) (lf 10615529999)) (node (lf 14911036971) (lf 8738114216421400) (lf 14911036971) (lf 14911036971)) (node (lf 8036632798268098) (lf 7050091930091566) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 63297229) (lf 11701382566926) (lf 63297229) (lf 63297229))) (node (node (lf 4974933053049678340) (lf 13424765463576) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32662973107) (lf 17065815596060) (lf 32662973107) (lf 32662973107)) (node (lf 22967089927238) (lf 8883531609600076) (lf 22967089927238) (lf 22967089927238)) (node (lf 6705727369733253172) (lf 15964957601828) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 13078081645710) (lf 16519569137736) (lf 13078081645710) (lf 13078081645710)) (node (lf 13081309170838) (lf 7470927861274654) (lf 13081309170838) (lf 13081309170838)) (node (lf 16934037458070) (lf 28364529706) (lf 16934037458070) (lf 16934037458070)) (node (lf 66448093) (lf 27966601264) (lf 66448093) (lf 66448093))))) (node (node (node (node (lf 71303) (lf 199555) (lf 27968702520) (lf 71303)) (node (lf 26147) (lf 12526286288912) (lf 26147) (lf 26147)) (node (lf 16257413673) (lf 7190140077239326) (lf 16257413673) (lf 16257413673)) (node (lf 108187) (lf 12943174170674) (lf 108187) (lf 108187))) (node (node (lf 27022144137) (lf 202035) (lf 27022144137) (lf 27022144137)) (node (lf 22726396040) (lf 13764315330584) (lf 22726396040) (lf 22726396040)) (node (lf 50691759) (lf 8737704583912492) (lf 50691759) (lf 50691759)) (node (lf 60657319) (lf 8386818101245960) (lf 60657319) (lf 60657319))) (node (node (lf 7259959083474570) (lf 218459) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25681548943) (lf 8740313239693336) (lf 25681548943) (lf 25681548943)) (node (lf 31325523653) (lf 7472305203609652) (lf 31325523653) (lf 31325523653)) (node (lf 17349580265644) (lf 11702189970452) (lf 17349580265644) (lf 17349580265644))) (node (node (lf 41758355) (lf 33874049052) (lf 41758355) (lf 41758355)) (node (lf 8202250773) (lf 25786610716) (lf 8202250773) (lf 8202250773)) (node (lf 32401366673) (lf 16795907975176) (lf 32401366673) (lf 32401366673)) (node (lf 8742593090398388) (lf 12941557526566) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 18098693) (lf 203021) (lf 18098693) (lf 18098693)) (node (lf 15692245061797) (lf 8455126335372304) (lf 15692245061797) (lf 15692245061797)) (node (lf 5660817894048293914) (lf 8738939655454750) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 52803) (lf 14526165583932) (lf 52803) (lf 52803))) (node (node (lf 44899979) (lf 210235) (lf 44899979) (lf 44899979)) (node (lf 16103756617354) (lf 8736602387921944) (lf 16103756617354) (lf 16103756617354)) (node (lf 17068593) (lf 8456779360922668) (lf 17068593) (lf 17068593)) (node (lf 33481412265) (lf 8174063136557068) (lf 33481412265) (lf 33481412265))) (node (node (lf 28089589385) (lf 209263) (lf 28089589385) (lf 28089589385)) (node (lf 8737021481) (lf 11979749609500) (lf 8737021481) (lf 8737021481)) (node (lf 8177645701662856) (lf 13769684058170) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62770895) (lf 8597925945964564) (lf 62770895) (lf 62770895))) (node (node (lf 29031214228) (lf 16518890971176) (lf 29031214228) (lf 29031214228)) (node (lf 32930883237) (lf 16520084232220) (lf 32930883237) (lf 32930883237)) (node (lf 109141) (lf 28358766612) (lf 109141) (lf 109141)) (node (lf 127609) (lf 15965762904106) (lf 127609) (lf 127609)))) (node (node (node (lf 10231303) (lf 213279) (lf 10231303) (lf 10231303)) (node (lf 31050256007) (lf 6345163505949712) (lf 31050256007) (lf 31050256007)) (node (lf 16794286645) (lf 8883525435584542) (lf 16794286645) (lf 16794286645)) (node (lf 30724709) (lf 6624300948789256) (lf 30724709) (lf 30724709))) (node (node (lf 23257750149) (lf 204101) (lf 23257750149) (lf 23257750149)) (node (lf 45438629) (lf 7048714587756568) (lf 45438629) (lf 45438629)) (node (lf 11428729413) (lf 8458840945240108) (lf 11428729413) (lf 11428729413)) (node (lf 120427) (lf 8597237677450252) (lf 120427) (lf 120427))) (node (node (lf 47003283) (lf 219517) (lf 47003283) (lf 47003283)) (node (lf 5480322201191733288) (lf 14179318126620) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 53843653) (lf 8739768852584512) (lf 53843653) (lf 53843653)) (node (lf 64349875) (lf 12254091698212) (lf 64349875) (lf 64349875))) (node (node (lf 16005645) (lf 28505319482) (lf 16005645) (lf 16005645)) (node (lf 8470687271) (lf 11566093717534) (lf 8470687271) (lf 8470687271)) (node (lf 60951) (lf 16383598451748) (lf 60951) (lf 60951)) (node (lf 32302651) (lf 8597928898754602) (lf 32302651) (lf 32302651)))) (node (node (node (lf 4757210232804084740) (lf 208167) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14107824679) (lf 8738937776406544) (lf 14107824679) (lf 14107824679)) (node (lf 33873296044) (lf 7472303592996904) (lf 33873296044) (lf 33873296044)) (node (lf 118375) (lf 11700579357704) (lf 118375) (lf 118375))) (node (node (lf 4865508142411944966) (lf 218447) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468585999) (lf 8738251655375896) (lf 8468585999) (lf 8468585999)) (node (lf 8036632797480068) (lf 8457466824130606) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61708973) (lf 12938336301070) (lf 61708973) (lf 61708973))) (node (node (lf 28628560517) (lf 17343520503832) (lf 28628560517) (lf 28628560517)) (node (lf 32528492723) (lf 13218315528220) (lf 32528492723) (lf 32528492723)) (node (lf 32132931275) (lf 8882982927523924) (lf 32132931275) (lf 32132931275)) (node (lf 34021435093) (lf 8175715625236516) (lf 34021435093) (lf 34021435093))) (node (node (lf 15901) (lf 17074693664880) (lf 15901) (lf 15901)) (node (lf 16930540702870) (lf 6345165384997918) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385161) (lf 14525087119402) (lf 65385161) (lf 65385161)) (node (lf 17419646122172) (lf 31193092144) (lf 17419646122172) (lf 17419646122172))))) (node (node (node (node (lf 99979) (lf 203659) (lf 14320007153724) (lf 99979)) (node (lf 5263726381306497570) (lf 14587878455312) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 5624718865320142888) (lf 8878989950086174) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 17209452237978) (lf 14526162962482) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 7048439726935172) (lf 212277) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31182899336) (lf 16513104885784) (lf 31182899336) (lf 31182899336)) (node (lf 50163359) (lf 6767792049121324) (lf 50163359) (lf 50163359)) (node (lf 16270021161) (lf 16383188458504) (lf 16270021161) (lf 16270021161))) (node (node (lf 2285640201) (lf 197987) (lf 2285640201) (lf 2285640201)) (node (lf 32128196263) (lf 11978407427100) (lf 32128196263) (lf 32128196263)) (node (lf 31327621829) (lf 8458842018981940) (lf 31327621829) (lf 31327621829)) (node (lf 14925209135) (lf 19878928404) (lf 14925209135) (lf 14925209135))) (node (node (lf 48049799) (lf 13424498599966) (lf 48049799) (lf 48049799)) (node (lf 15718443541) (lf 33317483548) (lf 15718443541) (lf 15718443541)) (node (lf 32401363601) (lf 14521858541582) (lf 32401363601) (lf 32401363601)) (node (lf 31780407) (lf 6697972254930982) (lf 31780407) (lf 31780407)))) (node (node (node (lf 43324037) (lf 197903) (lf 43324037) (lf 43324037)) (node (lf 85543) (lf 6133644954980368) (lf 85543) (lf 85543)) (node (lf 8740173365) (lf 7473126884546590) (lf 8740173365) (lf 8740173365)) (node (lf 118501) (lf 16795921606716) (lf 118501) (lf 118501))) (node (node (lf 7118946179815563) (lf 219451) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6588487205) (lf 6344752262828056) (lf 6588487205) (lf 6588487205)) (node (lf 50691260) (lf 16515789255724) (lf 50691260) (lf 50691260)) (node (lf 33481411273) (lf 6274519346467852) (lf 33481411273) (lf 33481411273))) (node (node (lf 14313150027912) (lf 202101) (lf 14313150027912) (lf 14313150027912)) (node (lf 15183667759) (lf 13216704909340) (lf 15183667759) (lf 15183667759)) (node (lf 20747787) (lf 16518473613370) (lf 20747787) (lf 20747787)) (node (lf 123505) (lf 11429457447972) (lf 123505) (lf 123505))) (node (node (lf 79387) (lf 13426112888876) (lf 79387) (lf 79387)) (node (lf 32932981397) (lf 17070110579740) (lf 32932981397) (lf 32932981397)) (node (lf 23380213670932) (lf 28374542356) (lf 23380213670932) (lf 23380213670932)) (node (lf 31773241) (lf 14317586506794) (lf 31773241) (lf 31773241)))) (node (node (node (lf 43848327) (lf 220447) (lf 43848327) (lf 43848327)) (node (lf 15828877659782) (lf 8878438315219984) (lf 15828877659782) (lf 15828877659782)) (node (lf 16793233949) (lf 6415535471877160) (lf 16793233949) (lf 16793233949)) (node (lf 30722597) (lf 6624438387743752) (lf 30722597) (lf 30722597))) (node (node (lf 14038137640068) (lf 214345) (lf 14038137640068) (lf 14038137640068)) (node (lf 49633957) (lf 8737564460603416) (lf 49633957) (lf 49633957)) (node (lf 5840188786643076100) (lf 8882977558814764) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120523) (lf 6909074999375884) (lf 120523) (lf 120523))) (node (node (lf 11416121877) (lf 13423689620496) (lf 11416121877) (lf 11416121877)) (node (lf 5480322201191206928) (lf 17340426115100) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 58041037) (lf 8880643780942912) (lf 58041037) (lf 58041037)) (node (lf 125557) (lf 15964957597732) (lf 125557) (lf 125557))) (node (node (lf 8138255) (lf 14044996081728) (lf 8138255) (lf 8138255)) (node (lf 5586648824694721558) (lf 8737290388000798) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126681) (lf 14523743888422) (lf 126681) (lf 126681)) (node (lf 66451179) (lf 16379155080240) (lf 66451179) (lf 66451179)))) (node (node (node (lf 4758337233298133508) (lf 204075) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14105727525) (lf 8881049655355408) (lf 14105727525) (lf 14105727525)) (node (lf 8740697655) (lf 8880228242853928) (lf 8740697655) (lf 8740697655)) (node (lf 29150791) (lf 18268315656) (lf 29150791) (lf 29150791))) (node (node (lf 21378702983) (lf 214357) (lf 21378702983) (lf 21378702983)) (node (lf 6319525391) (lf 16513104901144) (lf 6319525391) (lf 6319525391)) (node (lf 60658375) (lf 8458841213675566) (lf 60658375) (lf 60658375)) (node (lf 66446029) (lf 8386818906552334) (lf 66446029) (lf 66446029))) (node (node (lf 14592728181394) (lf 26218093596) (lf 14592728181394) (lf 14592728181394)) (node (lf 92725) (lf 16516862994460) (lf 92725) (lf 92725)) (node (lf 32132404879) (lf 14519709476872) (lf 32132404879) (lf 32132404879)) (node (lf 34022484693) (lf 11704603792422) (lf 34022484693) (lf 34022484693))) (node (node (lf 33311) (lf 5569595485728784) (lf 33311) (lf 33311)) (node (lf 16255315509) (lf 8737702704864286) (lf 16255315509) (lf 16255315509)) (node (lf 42571) (lf 28374553642) (lf 42571) (lf 42571)) (node (lf 65662190) (lf 27963977778) (lf 65662190) (lf 65662190)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1619cfa370819a750877a85b85710b6c0921dd8479066cebe15e9d0a1619cfa370a08620c84ca8369b260ac883611e875e7449d1a0a4904274d8ac62a48aae15c8fda052816e3879cc639f82460e9819a0b6906a83d90362848d8e4959d3a3de8d550b6c2da066908a4a3906d2b1c99e27b8e2a83e8c462f88b952abcac62ab8c3d62dd02e44986d5410c2923aa857a2668cba2dc91ae2718a920648e2a3f2904120ddd0a1619cfa15e883520cdd0a20c857a3378472008808a72c858683b9cf94a1d29e449504b254884a231483320c9d19410ceda0b68c63412928520cc832749a19275098ba72c90423158c6232e9d36833a17a16b9cfa863815215690f240b90664629cce1da8fd262d518b72c81527499d0a0ec805e41c504320c9d268649d423f49041424c3ae23150730978195410ccde62e9cb27428832749895e8649d4283698b6867909211d85ae1da9cfa8639cce10a81520ec805e2339186462918e40b903e41090f249f907215681a231c8a923b68b6e2dc9d3686ec99e27b619f62e9cb27428832749895e8649d42836809a0249d3673383b22dc88ce462903e49f8f763b758b733788328649d1262d909211b80921e358b710b9d0a20c9d26257a0da16b9cfa86398b5866c0d62f7612b3438d9d842cd0e366528349a928162ec08a170909162dc84e84fa10a2325093337847120ce1927509d0a6c9a19e1dd9cce746883202285ba11ca0ce3349d3674e8b721448f7a62d909262e483316f8832337a19920dc02215c483372c85be8339d368649d4232ea19e1dd9cce017899a2dca0da1d79d1274691ae27182923aa9d0a73ea18e3378472007a12a40b908644592760b582da3b5818a20d88321aa612b054a19e1dd9cce1d79d120a4a1927508eaa10b9d1a8369d0a43c912684a855a1b5a11636c87a274c9d3e7388d2618f84bd46bc2923aa842e46891ae40b9042449908e4a086d63b588120b5619f33785be11b619386485ae86761b703284bd86cd06a86bd2a244661ab1739d0a17a85e674f9cc6869c16e82361a312d84ba00b8c8e15d619f8648ce6866c472865c02283b6193339a0da7429cfa10aa18e864846e11c87821db877a0229cce7469d127499cb2257884e843619373e8ce616f9d26864884e744876e82e802611d61931709cb216f9d268639cfa10aa0da742a1961e0a192733618f73e9d0a36a85da86380ca73161971709cb216f9d2673e842a339a0da74284760078092733a18e864e10e2579d19863dcfa74285ce36a85de12f8d2674f618b00c8305861c84e84c61834a790d985fccde11b617b0268cea11d50e340f90e185dd106493cc7a413924d85cc08a11e616f15ea16b008a1673378479836e0da74486fe74687021c2870e7499cce7508092339a16316f8479857c092856cce611e615726880ce2c08d22283615336e8dbe30f614f2709d3584fe13e742614b4658919849dcfa8529d09836e12673386fe836614b36a85d61f39d31836c2a61ba809283661471aba143436929e44561373398eae11e80261bc6127849a136746613f84aa13b1709cb184dc72e84cc5be749612f83e8a123556127746873e8499d4184ac1521618551849c6fe82d6123437a11f4a890f5846cc8e15b61172128862744875e74946cf0a486cd44cd04244c611315b8dce74f610f0ec815216488c6154a10b83a9185841d29e456610383a906583fc75e82b60fb267809a33a89e583dcb6e2dc9d3683cc99e0268cea27a60ef3708571424cbe62e6504b412909183ad29e43c60e7437a0e34a89129837c42e00280a21b5879a13060db0c182f60ca8bea0dd60d700286d5834c02e15b507748d907546ad28e46a60cf0268cea11c60cb02281b9831cb7256d60c31e89d19432d28e43260bf375817a15c60bb3ab86f582dcce63ab86f60098479491d03e4918c7982cdcc674f816e373856d82bc6ea1bb80263218479741c5221de9d3a7508e8632b8cf235245c71718e273898c8238b423310a80ae17f849108bc22e00b823173dceae1db8f2d730c80e20d95e572ec0aa33d849172dc53a14b8cd236546071819cb673d85da7305cb717b85d672d46077419cba1819ce982acbb605a817230f60a705ba0a3370857579ec582213991d470d2724704dab7389d0a1749cf9369cdaa31f8da5291c426108842a79e4a2f2918a2e2f7609f3738e79372c3920114a6f27f8a021314a6329b8bba2984dc73728dc630f609b2fc8375356d2aa47e4d573568c52355609729d8a9d47bcbde3fc8c3d414d05247b609327e8a822c68b09735dcd673f84ee743608f3738575822cbf60dd437b0e1889221b43670de8bc20d9608705d8571820ce6639a822981fc642131607b3328d9581dcde63828ca581ccdea3838ca51f1c6c61f1606f81b83fe107947181bd86e0fe94ed685e06e6859a621fe9a3581bd61e57b87f25775a1720688026854167733834e746415f057816630f606b320a0670248479818c2a61bc605f1088441) (ReplayFast.packedGroup 6 0x7318646264992138bcc4a3fb48cf7429d1a20c853a334847a73887a2744875e749895e1db9d425269cce24685ee36a819a132911646186aa233823a0ec81ba72c491b8308c6a79e9d122468e2e00885ee36a9ce206688321329d0a746853a334847a1da875e1db9cce7499d42257a0d643c902e445918649d86aa8308c523409d3e4129cc60919cb283690423f48ed9233dd0a257819a8368fd2233504b17b9cfa066a0da742815a1919cb274c83b241260c379e9d12008891a20c853a334847a1d785ee06684ca83590f240b90661da9cce8309ce273e8232731815a46260d78308e2e05285ee36a9ce273e842a06688321328552156a1163198db274c823274f864673160c379e9d12246814a00885ee36a9cfa10a819a83690da437902e40d906649d90f61568c5631c8cde11e876a1d7876e7339d267508fd246290423b65e7b246814a17b8daa7389cfa10a819a8369e7a437903643d912a154855a2138c727498cde0b69cce74682921e886d579ec14a82c85ee36a9e7982cc5ee36a9ce273e842a0668832132a0da3198c6a15690f643e903640f9d1a437912e830491b17b8daa7389cfa10a8832132a0da2469d1246590f643e903640f90de44ba0b231a9d1a830c7a2835848982cc5ee36a891a744919643d90364379e7b7389cfa10a8832132a0c2123519717b9cfa10aa18684f491b24685be74988321138e2e052803a17b8daa7389cfa10a84ca1709cb279e883217b9cfa10a819a1329d0a43690de40b903644590f684f855a2128db274c9d3e1919d1a731895e867491b16f9d2638b814a17b8daa7389cfa10a819a20c84ca7428c66340855a74f90f243d902e40d9d1a445919625786aa1709cb20919cc61919d3221287ae24659cb09786a9528c83211386e938bdd1a20c8e2e11385ee36a9cfa83694a2744a13221399c9528c83238b844e17b8daa16f94a27495e7b123879a1ba5b270598839528c03a17b9cfa8369d0a25799ce67286ea212892674c549b1daa0c27444e2f17b8daa38b527b1b5a0e61224e2f38b9cc60669d0a0948286526502b40a801938bc5ee73e819a8369916742815a72c8e2e7499e7a744876a73383b25a54e2f20c819a836991611782da73383a65a545ef20c84ca8369d0a74685ae864845e17b895e2559d2674c82da1de875e7339d4274482923aa842e38b9ce286a87a21b5912a40d90de123848a34080ae74f9cc618ca1a538bdd1a74285ee2559d3216b862217ccdc215a45ef16b819a74285ee74c8e2e738862217c816205b9cb209f9cc6091949a17d9d3e41acdce15a45f317b9d3238b9ce218885f138bc5ae83b9d1a38b87a2744a1aa1e6842616b819a20c84ca742803a058816e1be9cb27318c9a091856a1aaa1426c94e2f17b9d3216b819a742a196058816e72c827e7318246179949a529891e52845f316b856517bc5ae74688321329d0a870902e43685ee738842617887ae38b848e1228d0202ba0b117be11241a85f2058816e17b45f316b819a20c9d0a86f996e49e849a17c61bf20c852274e85ae7428e8674f94ab370862a15b527b64a849a65b506b84485ae746879a1e79d1241a94aa49e85ed52ac626032856e32384c517bdcb220c852274e85ae0669d0a731827e17b824652694aa18a8e8674f506b864875e749876a733819a742814a058816e86f9cb2731911a091805e0ec903641a8195844e1c240b90da16b9d1a06688321329d0a865816205b9cb209f9cc609185ee5268e2e738852218a8ea117cc5f284461c3445a19686fc19a20c84ca742816205b9cb273185ee867c2461aa619716ba0ed864c5ae8648cd28658479527dcb2066a0da7429cc609f8246527619386485ae06688328369d0a74e853a18a9d3e3a18ea2653619316ba16a863cdc215b616b16ba16985ec4261e886d16c9c5ce38b80ae74c9b26124616f436929e44586a940cd032006612f3378e1d52bdcb28369d0a731827e09185e652b5d070f28221066ccde15e9d0a0669d26167858272c927a73e5b27340863274f527b058a0ed38bc5ce10987ae123848a34080ae74f863673146973a18d49066c57a0b69cce066804a017806e72c9d362b281ce08e8e2d066c57a0b69cce836819a72c808a11e877a1d79d427449d1a410869638b8a922b29d3632e91ae20d4e2f0b69cce022847a1de9d424109b2607281620569cfa7319d0638b8e7e49e5d073fa8fda057527b1de9d421d79d123aa9d1a20c84ca8369d0a38a8db674fa12e74e853a32b8f7a3b59d0649e92a2495612f74285da20c84ca1489ce2340897208c89c785086b91a5c57a0669cb2022847a746875e744877a75082da7339d0a08e86962718a92070815a2b1c25273149c702290420a48eaa10b883283689c62b1902e74e912614886d61e89ce1410cb6e2dc9d3627bc99e2b289ed2b1cf7a32b8eaa20c84ca83691ae3b5883649e9d3640d8aca495a12d271d1a220d9d362b281cd20dc99a32e8b72271419b15e82da7339d0a)) (q (ReplayFast.packedGroup 6 0x18e937b527808a859401320c83f21489d3a17b9cfa10a819a1dd877a7339d423aa8cae4dd902e43c923e156801231e537720c83f2746852274e8f7a32b84ca836925249d8d523b5ced6284a0f549ec7ce83f518b20c83f21489d3a746819a1329d0a25788ce36a876e7508cae3de88ca74c87ce2b1904a74f8e861ab8d4a44ad11e436d28e496504b0fc87ce2b18832746852274e9d423de819a18f8d2664b84c600c86fa3ac8f912b1c3f217b9cfa2b19d09232c8ce17b9cfa74285d684588c936ac8ce74285ee73e9d1221388ca31bc5d631b9d31232c832233845e74283f2746895e1489d3a17b9cfa10a819a132a0da15590f240b911646186ae2328e7e3a18fca74f8db63874c6f0fc85ee73e9d0a17385de1769d3e7318d2603284c61f6819a4de83f23498832117852274e9d1a36d8ca63df99823ba8f91246c3f274288321488e8e74e48cf17b9cfa066a0da2339d122139939233dd0a20c83f2746895e17b9cfa10a819a836891a74c85d62129916155849a43ca13640b9d4246188cd246c3f217b9cfa066a0da742891a1f38ac717785da74f9cc6153cd26032a07d121c42a212895284343f317b8daa7389cfa10a819a20c84ca8369d1a14e8cd20fc848674487a212390de40d90f644a854e749884e85e8c72155454f46585ee73e842a066a0da0b69cce0a486d631c8eaa1569d42054877a85c9cb1121c3f274685ee36a9ce273e842a20c84ca1219d321eb848e437903643d854e84f884a84c454f20c84ca17b9cfa10a9ce236a83f2746848674c87ae12390da40b91867428956066a0da153875e1dba1167499d42233cfd2232454f20c84ca7469ce21219d321eba0da742895617b9cfa10a8daa0fc848e436902e456883e3db819a44586ae39f90de40d90f6468853a3349376645847a193804a022809a0248d0e72c9d367339cb60548a121568c5682d89c22dc9d41121c83214e8cd274685ee36a819a8369d0a121854e233895e749875e645847a191808a52748cf12185ee36a819a836891a1db88cd246cac664f48cf20c853a334854e36d8e921218e1e3fd8e22312a0da06685ee36a88ce3fb454f12183f220c9d1a24685ee36a9ce273e819a132a0da7429d3e36c854e2338c6e40b906644586aa08e918a412993d462dd3e74285ee36a9d1a20c8486153819a1329cfa73883f236c8c6e40b91161aa823a419a0da233891a2b1904b116876a73381ba4624c6f10a90da43c849200185592b1d916247a0ad233c75e83f9916247993d153c97274244870fc9d1a17b8daa7389cfa10a819a20c84ca742848674f8db21538492001855a43c902e445896e17b883236a819a1329d0a1aa85c20979cb1153c5ee73e9d3e36c842a06690de40d90f6412448720c844e7469ce28369d0a121854e73185be1709d2672c94ae09f895e091891e530454f20c844e17b8daa8369d0a191896e24999cd121c5ee36a9cfa10a848684f88ce1539499233c83211385ee36a86ea0a99cce746819a1329d0a16f85c27499cb2017895e0ec88ce1aaa1b206548cf24685ee36aa0da742823a091927a731448720c844e0fc9d1a24685ee36a9ce273e819a132a0da74290f243d902e40d9116437823273185be749895e1aa823a49e43f374685ee36a9ce273e842a7428c6631b83f2233879a1e88486744949a43c90fa40b903e445903a2b1895e74985ba5289cb20a382a6054801a0179ccd526c5ee73e842a066904b41285592b1dd1a73888ce1eb9d321e89d121e688320fc844e3409d3e24685ee36a819a132a0da74286aa08e8ac649ec64667386ea00c893208848cf0fc85ee73e88ce412c15284e504332686f5233c8320fc844e1149ce23409d3e33b8c6e3198c52746891a17b8daa73e842a06684ca8369d0a82c855a74490f243d902e40d911645691a2437848a00080a202b9cc64109d3225588ce1ab883e20e9cce39f8f6e0d182a60c09cb60118b6e284899e853504324685ee36a819a20c84ca8369d0a19199c625b86aa673823a2488221233c2b217b8daa73e842a20c84ca0668c6615690f240b915a746a0da74289566c943f37388d0274f8cee31b8c66314883214e8cd274685ee36a9cfa10a819a132a0da74283f2012808a02680921169cb25279d367339916054864682c855a74c9d1243c89561eb902e445915a46886ae20f8e7e3db9cb628489c22db8b7273d9d410fccc6a20c853a33485ee36a9ce273e842a132a0da11e88ce0fc9d261d782da7449cce82c829200192790fcc8ce20c853a334847a7388d0274f8c6674685ee36a9cfa10a819a132a0da742895e4108556156a116001815674c848a73186464369922646902e248911645697c61aa83f220e50437429d1a25788ce20c853a334847a73885ee36a9cfa10a84ca83690f243d902e40d915a437883a122800682c9d121da8165233c5ee36a9d1a20c853a3348c667388d0274f847a1e89d121d79d26742895e1eb9d3273e842a06688ce40b90f21568156) (ReplayFast.packedGroup 6 0x48d90453c6cf1a87f62673318ca52e5cb5e3118b95898c1262cf8285897cbf2049828a0a1815a072808e0218a5e2f58369896d23a48162574ac91dd894c07606e61e72d7a1e5893cb5a0b38eca2df61b32d7a1b173ecb5e73e624b3979005891cbc22f68f95890cc3e3768dfe2a3623f3d48d5e3e3623b10294a588dcf4e400623388c8f95879cefe87961ff2d78c4687f622f0c883ce0dd836e07ca22d735df221469cd588ccdf2376a1d988bc2e28845113467911188ac4821f2622710195a986bcb5e87f4a372a08c3d1f8ca362f747df1f78bda1f8566b3d9966943dd0f686b86a9888cbea0db621f2be822d886cc228446217049a0994a5cd5a4a562130438102011620f21b914e45cd2aa45c620b2d689ae2dd620701d81c1452d2b245260b339a979d62cc9f2483d2b24838bb15e7cf5a3d88ca52e5cbea2e551eb49c91e959acfb640055773c68c463fb536759a93665e747c73cf87fe1f1547b23589914d9d66a4d98bc210398b22efa1d54d9d66a82c89324d98406102957651e83220f483da742838e07f80460438375880c6c60de61ff0bc8b9587ec15e01161f72cb8b1187ccf563e561ef334846d87acdda32961e73118b9542fd19e42f61e33208d9d877cc3a3fb51534a69151876cf523d28ca549fd28e49f61d724c900230e83d1874cfc63f08ca5873c0860bd803a07261cb2d98fc23ae61c71839fe5870cb5e3108b9586fcb5e2e561b32728b8d86acb222a08ad1864ccc638761872d78b8d85ccc4a660cdb63a49981853c2a61ba614b25081473979009050c142007814579ecd7279e419b3438cc6066613f39a8e72329613b3ba8f0a32961333d38ee23be8fb63ffa1273928e5232961172fd836d844c33a0f461072fd9d4183dc39207c83cd836cbee3618f9d835cd863a860d31b18755830ca2a47ed1fa82dd2aa46e60af2fda0ad47fd29a47f509747e92aa42560b362c840e59a579f0fb979d82bc3220db607f3438ffd79ecf4e3578ca63f18e4a3ff5d430ca836d74fcb5e3c18dc63295d3b3b88efa32950bb48e90b9427d2aa4275d370ca8f661f95d333d39d1b3c39d132f98f95742c3920f4444301c844173ecc422728b9173dcd2e34a8bdd738cf664005ccf32b8f72352416734b8165731cc8e72cc0be12f5b2702181c9671ccc636659833318e21654cdc205885b615c58db86b90c54ddcd1a4dd58b73f88cd638a54af05d8c3d073ccd63fb41c7071802207354a30be8346210549f2fb8bdd526cbf60dc537b3498dce83484c54ddc0ca131528b3388f2549ecf763b4525b36c860e0558559463d26a46351971029529462c40650747730a9877282e515f1088cb63df843e20f90c64a8915d449c15617f855943ccbee3648f99413e0ea430504b007822140fe18243050372ac8ace30f48f73f888f540bd6423e8c3f65474ed763798da221967136ac2a602182f5280ca0201149c32668b72270491b3238c9a13180321be48cf00b803a1318c921be48330a9830517bc14e09181950fcccca367419b3a48d9d059c0d613040137428832132819a17b9cfa10a83f21489d1a74e8012059891a749895e2339d32212a13e43c90f640b903644586ae1aa8e8674f8d261709cb20919cc6032a07e1e6a149233c012233a13931bceae1bb48cf74288320fc9d1a2469d2625781661489d3a17b9cfa06684ca0548c6e43c902e44588cd31bc16620c801211383f217b9cfa10a819a465855a7448db21f386ea1bb9d3e00c8c922b1c63e131491b16f8011059c01217b9cfa2b1a126744a18605985ee73e9d0a1759d3220c8ac6004844e8369a1a248980a152c3ee5ba4167742896e74640130fc85ee73e819a836801236c9d3e337816611e808a5278642645854a64e416700485ee73e9d0a059854a31b41670fc85ee73e801236c9d3e31988321489d3a746819a0599d261d7877a7449d424dd8f7a1e78fa1233ce8e1ab48cb4139289059dd0a746895e0fc80123198c5620c852274e9d1a06684ca7428e8e1ab911e40f8f7e4968d49004c8320fc852274e801233c9d3e0599d262338daa232876e4129d31059c8320fc852274e801233c9d3e066a0da246816664586424de416724685ee73e9d0a1758ac60599d31246c01231a8c5220c83f21489d3a74685ee73e842a132a0da1d787761de9d127339d420a48f7a4628ac61e6891a1b5912640b925249d8ed6355518b20c83f2746852274e877a7508f7a1d79d120048cf274f819a4628fa374c863e64b8f933e48bbe3e8518b20c9d1a17b9cfa10a819a132a0da7428956845879e155883e84190f1004c5ee73e9d0a4629d2649e9d32175949a1d78012744549b20c83f27469d0a49e9d3217b9cfa175819a836991612699361e7a0ae744527b4629d260fc927a744949a2b1879a059937717b9cfa10aa0da1dd877a7339d420a48eaa62d9375059c3f21f588321489d3a746819a8368f7e33799520b6a08a059959d526c3f24629d2649e9d12066a0da0049916))) (q (q (ReplayFast.packedGroup 6 0x2f48b158d6c93e0f460c326ba0c22de635702389e58d4cbda0f4634f0b18ece2df634b0ce8f6624f87e58d1cf6624f900d8d0caa247590a18cfcd9236089e58cec0b604d50b747a90b58cdcac207051c32f48f9d1b7cf5e1b78eb9289cbb24708a2547ec03a0bd4a2b28a91fa2dd633301d81c200b81358cbcdc62bf8a8d8cac9fa2c2623f88fa3273ef8fed2a1ca862b4632327c8ae18c7c01214f631b3529226495631702089e18c4ccd6387630f04a8d8e0a28286298808e05681c98c2cfda30f62d304a8bee364a2d18c1c9ae2de8a9a8c0d1d648062ff250a2e18a6c9ae8a68b798bec32e0114f373af8fd53cacf363218f29636e05e63686bd8aaca762b8622788996a5215c85648662a33ed900548ad04648a627733389e589ccdce15c610f0268cea11e5d3f3969cc33ed8ffd72ecf123ff52b329d8add4aac76a14887e94a8ca822c2529f3d584c54a6c01a41b528f56a96a549cc07a0208b9149bc0c22f7526b276a185499ca9a2b7a25647252633b99d3d492cbea8a849cf2d789cd490cbf68a9523f89da27146bc70e46b515f141915d48ec42a8434487175848548dc74a8aa44433308441449c426449482f20b9cc11b3c42e1b3519f13c9cb9122c42612246d710b86d51b4c42e1b446db10b86d9124c426124448f109848d156c42a156455310a8551157c42a157455710a855526fc99a26f443f108843d112c4221124b7f2d68b7d2ddcb5a2dd4447108844510ec42210e40b346780b1460d19e46051474679145487d23a487505748e9055429d23a429401b4a38019422d28e422505f4a3905d458d28e45852274a8922540cd2a240c51a74a891a5431d2a243151d749c91d5484d29a48452174aa9215473d2aa473513f4aa913d486d2b2486516f4ac916d466d19a49b5233466926146cd19a46c508348d9081418d236418516749a9165423d26a4234c7b4a78c7940ad29e40a522f4a7926541fd29e41f4c7b48f8c7948ad24a31e52274908c79304d232304522348a8c11487d22e304521b4888c11485d2263044bb34868bb1484d2162ec50574878bb140ed2122ec40b341580b1006d03a00662f733d849710984958bcc56a326856600e86f58bbc3220f4628b2fda2898bacfb6892483701b8835496c42a49661371dba135277c99e27749eb26789e93aecb663ae4b9f2d78b9d2e4cb5e2e44b9b2d78b992a3c9a62a349e326789e1279c99e2794a0f2688a0d8b9c32a82262e33eda23559ac92659a61cb3d6a1c98b7c31e0da62db3f18fc23949e7a84e8f918b5c9fe2f762d327e8b2a29a62cf3618f8d8b2e0f601162c701d8131886c93e88662c30c487c981fcf6281f4f133c48eee84962bf376979d8aecd1236862b72f6836d8acc9fa2f762af72b9d7613c9dc58aac73e1d39ed58a3cf963e78ee679e55ab8a392062f9937e101840a0fb95aa52997d60c8a0f68a8c36e0dd82e68844a3b28e8bdd481d206101840a0fb95aa52997d68a7c12682dc32282652078a392062fda225481d20666451db48e91d94abe25a4ab597727ca096288a0b647352071018d4266792064059995657ccd2367520756a99868a38d424d9937e3d3a2a664f83ee48197d61fd83223e5995e0db877224f9d35481d37e667a2a664f82ce3d3a2a222f8b5a2df920648e91421d5a29e34da28a65d86c665762a73d38f963e78eea79e629f667840a52988ee65d88a28a762a33af8f958a7cb5a8078b3a2cb998a66389ae27c8b768a6d1fa287629707c81fe01162932f58a698a3cd42667901266661eb25d9fc53efcfbe3ee8ca546fd29a46f61e33299d3a3d28f8d708cdf287a59233c0a23142ad19e42a4d431038d414a4cfb6250a24944bd28e44b4d43350a225477cf563c08f95350cfb6477a2368a3a27e3d38ffe8a1894288e83222fd92924d9995e648848266586766618d428a49c222f78d222bc816639ea1e27c85c2330b9c226ee93760f362937079f1e0598bdd8a3d1de4df8bf63d3a1323e5628b3d58f9d8a0cf023e451df88991de89fc3ee5f562733968ffe4018bd23d98946084a1f5477d99a407999688e832288591dd4a4c1260dd51df3eda276663a272666a2866578f3e4d9880e0c8937e6618d4627ca27e2ce998a29d92924ac91de2b88ade0748e320f38ffe0e383922efa2120dd52934a491b63e08a1e3af89ae3fb99922388f1b2fa8f1989fcfb689d998e666a2866579366203a28289f628724f9ce189fcfb689d998e66189f26669366351a27e38c8ade47792b246d91ca28980de37f998a0a281822a8628329d8dfe662627f4d98fb63ff90063d98f62250995e64884ba89ec4827cc6277396820e3ff8bd287d62730c8999a4d98c223128c460f483ce662999224f894207481fe083995e12d9922663880e120a2726618b3e7cc627329d8d4626b89f2287a1b32b8a25646d4b8f06c80452decb5a2de49cf2e3a1b22738e2189bc9f228961e72f9a1e5652cf023bf994989acf4e3e561ff4e1a131411c01a) (ReplayFast.packedGroup 6 0x7b147171c58712783645b24aa4592b9ce3a2b964ef2f68ffe4008d2618f87d61315e537949e627b6871e7ff63ab8eaa4ed965c3ca26364fb01d826693e5ecf5af84065705e539659e521cd9ecd965c7061c29e15964cdb6386658f2f98c463bfa185962ca4a333808227a65873318cd63e365830a8816a0114f833cf8d463e0657f3aaa17995ec0823338a4a27965773708cde16b8e21560c8221ff88265606573101956994be52e598a56f101956d7dbc80e1209f357a9cc46312a1b9769dec21689da5412d04a06f5da37689fa67bb857e7f85da376885821659ea5768debe1629f6d75bdd6e7bb9dc61669fe175be56e768859675b656f168859e7af656b01e813d959c7960a986f9958cb72640655f13684e67ad655b3a499c5955c45e3c58789954c0365e7654f337a51611c654b3df9db1951c3ee612446f339846d1d6ceca1d66543243890a5fb5dab15f85867b1a41a76a653f18a90691d6e24e0b3920a4518759821e08630f5f6719a9f6594de53694ed4320fe964994dc3ee102946194cd7025cf86c65c9652f0fb83f6550652b94aa5261b183ee5c06487608a48660e652b0fb9725949c3ee5cf65230fb9721944c38a90c890e9445e9700e8305765dd967a59ed21cf9e097a5c73a1cd9e55765e006792874e7b15d637a59d6215f9d95947c3ee5f95e9716385867ab5d7f75f9f5a1669e95946c0860c1651700a979d944d14e45c8865943c1920ed650b7738f727716507401900a3d8a1d1940c9323724bff2ff921193fc08e93ec15a06f64f76088f3e60164f3024809a2e464ef3258c9e39e64eb04485360228289930cb1e93064e772e8fed938ccd63c964db861a4da86f64df86fa1860a9a4db02582f5935cb3e3638a692a2ca8a0115cfb2f89cf9934c0860238b91372e48a3725cbb3eda2be72e62973318535372e2960cde48a0f683d60cd8dc9933d79e40241f707d820201164cb0448106011641b022a419931c15a08a64c33968a823a88b063598d7a2f4a3c592fe1d282cd00282c900592ecb2692dce5a3a864b304a828592bcd4e92ad23243564a726b89f2663a096474a4a346f8f72287649f27ca29a28791ba473a49b0e9a095925ca0a0818b09924c3f6590648f0fe93f9757c12a757648b0e3832e0f464871b19851920cb3e0a2647f0e288963eaa45591ec90e0c5a4320e2915642e83c191dccb6636647389382ce22486c6450525f418925d8c3cb3e8c3646f2be8b4991ac07606f646729d8ae5918d79e400645f30c90058bec3368be645b08283d5915c6c6243a20e90c645324a820a0f6644f2ef8bc2875644b82985c9911c932400644338c8ffd90fc0768ce4a2727c8a2590cc31690c643b3268e2190dc1ea8fce3f20f0643324387c590bcb7e450d1421d55f73769858e7dc60d318d85657a4d1428345d5f3638b3e2985d5b7569e927579f621689d797a4c57e16685967615d5f162858e7675d5b7569eb675785927a45d5b90b9d5a1679e9d90bc5861609d69764c57e1669d9190ac29e0d06427025a1b9293ca768c14a332938a322f764233458d122f7641f37f8e02070641b33785c211e641708383cd904c9ae2de640f05585da154625b16da18d450e25a45060d3225a0d1902e11e446640704b832a826430b3d5a0d90bfc30a00982fd8b6cf4e400a2da402640334684c58ffcb3a09f63fb0088135827cb0a82763f724ca2e184bcdc284b63f342d8ae98fbcb1e2c363eb020a1b98f9c9a630f63e33968b058f7cd823e463db26ba03d8f5c92e39d90098f4cf5689a89263e790024028f0a8f3cd0e87463cb3438cca32963c78748ffd8f0ccd68eecdb632963ab24b90018c0cf6639ba06989fc64239e623b3648f9d889cd924d9606b249a1d2400602f39b8e66329599f86fa1860bb999b33689e5665ca0e2f759938c08aa5663e0968c08b75662cfaa48659870c9813964fc15a06e57d727e8b055a9c32a0dd55ab83d92492a8cc0a2a8520788992062fa96a656a83ee5f5832288e83754a3c1260d9520789f99968ee928e6678fb6481537f3968ffd481d99266196a60ac937e4818b7e47da25637f998a8ea94a78af8ffd481d992661920681a999a0aca2263b28f723dd993e0ba8dfe66289e226ba29a80b89f2663840a2cb94a581ae2264df8d8a8e8a3b23e48f5274e840a81aa39a52962bf37ca2bd8efca76486528f665928e88963bb88996a6481836688ec12288e63b702389e18eccd8a8a063af33889e94a3d0126668f4e8e8928d8eace32396998e8e9c9f24ac63a32fda39f3628f9d8e6c12214f63973628f918e4ccda27a4217085821a01163833d38f9d8c7cd36286a31d665d9968e0901e666638f04883658e0e382529840a5a963838898bf68e097d60c896a68df92058e2cfb68e1cf4e3ff63830fb96a58dfc1220dd637b3608ca533accea86e63772f683758dcc3220dd627f8898bf25a9920604b83760c8a27d8dbc9fa2d2636b39c8e6a74e636736d8e218d8c0be14c635f)) (q (ReplayFast.packedGroup 6 0xa13c62e829684b024a165a11c44e1e565679598789a10c15a088683f331853da0ec2a61bd683712d84ba0349cf5a0cc17a15d643b321a439a0bc44e172607b14f852e346a07989dca3e89d682b3378475a09cc8e38668232ef8bc21f944a72f08bbe12987e9a07c0b604c681b2499ce1a05c5c238968131f386f90ccc7de1fb83321bd4ce3338808e86e680f3d99009a02cc863268e19a01cce611d68032cb8b0d9ffca0a2c567fb33c92459fdce620848b0d129c4a601163638d8853d9fccf5e324a0699fbcde232963638d881359fac92626167e739694a73ed94a59f8c93208383d58dbca668db8a619f7c0be04e67db2c38b1627e8b519f5c54621c49cf2f889cd522cd3a34f94899f4ce3a91967cf007802208864433cea4419f2cd6635ea1d19f1e7c63b18ec268b67c768e8eca6b24c8315c8c8211e67c32688b622f741a706981ae01162df2fa82e68b766370ffa6359efcbb62f383699eecbb62f3836d8adcbbe8ad67b70c980d99ece41a14f67af2f28b661bd87e99d8dfda7fa8b72790673b049a7629ce67ab02d807604e67a73ed8e5e3ff67a32d692159e7d322011679b4c1804503fc2f28e340fb03e800203f598b0e299899e5c32a8df67931e587863ab86f99e3d342011678b3ed894240067872caa3290efca7627c8a1e46da25648383be2b867833d98f5a1bc65bf0ce89360f6659f0ff841e4ff64af13fa4ad3e0c80e3e0659b139a59d944c6c694464570e2a45505ccc1a05c657f161a599956c8d226264ef1c3a57d0cbc32e0f3642b1cfa5bd21acce221a635b343a559857c0d293b40bb02ea429110c33a8d6442310884414dec62a4de4b131e0a15d2a2cb122c38a0a2a2677f3d88f5a874a1264014adf27c8add8cbcc3e05cc1728cb526729d92653c8c7961e18eae3c8677b0c8837683da2119ddca768c867739dc901a40493d59dcd3da40893f59dbcb622688bf63d38bdd4fad3c640693e99dac2769d9c12a2d067633258c8a368a71a366675f0488d9d9d6cb3a2b4675723489919d4c8fa263674f3d3a5c19d2c92e2634f272678ca23228bea2e4a1860bc8f258eacf4e8ea67477659e661c19e198eae3aa3ff67430fb92f99cfcc8a3278c963f993259c6cb3e9c6673b26789a22fc8a659cdc3ee0fe92b59ccc3f60fb92cd9cbc8da264672b37f81c99c9cb62268a70f3d9a70d9c8dfda77c85da7e7671f26782b20ae8b922fa92e59c6c99e26881262fc8a5d9c2cb2e4bbc9a6268a3e13f9cca640790164098fe64bb947a4f5a6ea9c052ef4fd92ee4f64fe74098ca64078fe69c267172f98b919c4cbf62d889a23d5a70f0ca8bdd3f9d0163f993f64bbd32e3d383ee10193624bb83228754fe700a89a62d8804200f966a2638fb61bc89320e58c3e31183069c392f24ca8f4e0fd92ce2fd8f963f989919c3cc46263893259a83ee101935e4d1933e4d593424b48f4e22486c60b38bf67938fe63e5670b4f5a7029c1cb623d389a22fd8bde0c8a6819c0d2e69bfc4064c566fb0ce87ed9bdc44e14f66f32fba2399bbc3222f766eb3c0a6e72fda269303d3be26b93c52e2e5923868dba3ff486b2e289e9219c86a30388658decd6e8de60d305ba0d19b8d54e10196399b7c3ee101954d9b6d95219566d7007802e07049ef0238cda27b66d30fe9409393ce563938ca59b3d3fe102950d923c3ee0fda48d896c162896614302ba141467c42646766cb02f81319b1ccd202284719b0d04e97266bf34684b99aeceaa1b666b713f859a4d966b3064a4a59abccd214aa66b01f8471494c52699a522f48b92519aad06243466a73238e21968c58696866a30fd92f19a7c40655c669b02fa69734984c19a4ca5204e668f0fb97099a2c3ee61466870d395299a0d34a0fb931599fc3f654a667b34684c199dc0be02d865199cc406558666f61989ae616666b34680be130666761ca6630fb975d997c3f654f665b0fd9665995cd2612e66532948275464d076464664f03284b598bc05e0eca62d992cd1a98c664702f84b5990cd1a12f568359b81ea5a0663f1e8967598ece861ab503f40fa609215c8522156637107941998cc4be00d8ca598bd076065662b0fb986d97fc0aa97f6627218879e1b446b3431911a1ac662302a8495987cac291b661b09c8b49985cdb215664af32d8e8633ca4ae10f66133a18cf2353660f0568235982c0ae185a5fd981c6da005924d980c35603b65ff340849197ecdb290265f75ec83fa52165f351983e250d65ef0fb97b197ad23243b65e75a483ee5f065e31019549977c3ee54465db0fd9511975c34e54465d3176a40b90286a9973cd2686d65cb0188439971c80e7f365c32fd8f9d96fc72e1cd9ef196ed6b696dc3ee5f847c30fd95151efc7c22eb87bd96ccbee2fd813d90ac35e90a65af05b862615b65ab03580ca2c265a3054a5a189fcdb63498e962bea27d969c06281765a336c85de1aca40b9028559967c0ae33da14317986b28508491966c15217485591c5c7167928742) (ReplayFast.packedGroup 6 0xca81d294aa52695090166ba9a8a69a9ae26b68b5a0e28faaa6a8a76a2665430fb979994ad01e40498aa0fb97958b7e2de40790126436527629901662b62df64290166445ae70fb97a96b7e78e0fba799244c1262fc89129ce80fe9e5a0b69cb9ade0fb930a4c1932a4c0a47e4cb5adf4d890124d75a4f4c2930624392f1676e6aa10859d30fb9359244c1268b78912a4e81a55c6c3ee5a356f740490af4079795245c16e15d49139cb81260a28b2a09d81d233aa2dea41a09a0d9a0b60c3832a0bc82ee07d899221ea7d224589120fb90ae5bcd0125d050af0e2a47a95096fe5b096f242d96f5244c9120fb96c5244d71a244a68d245c9166749a4e2449719245c9166769a0e24390ad245c9169499ae65e69ade6bd838242d652794990af3ea838aa6a90ae45ca52a21b67d3a8d983a621989262b9662629985292197fe9f48faa0e1890a21b918247c6a37404aa3340798a95c6c3ee5c696c65c597225c2838a42d6a2f14f853202f84c5a8ae1824a1a62231a86d5a89c9322636a230c88f4e8756a1b8758bbea866a1f2fdaa1b0dd836e02d807a9606a1701faa133348475a83c16e1596a0b8e381220b6852da81cb6a2d78305a80dc623dd9ca58c2cfea8c269ff8e381220b6853da7ec1b20a269ab0e2831624383c1a16cfb68a161af1e0a85908fc0a6013823e03d602b2faa1ad7b4e9aa5f153b337485711c4c7127b4a0161caa0051c4c7127bc870680a47131c087127b8539b4db939a4eca9f71fd84821b19f25261c922261695f3d48f4a3299d3aa5769f3396a389282cb062c38a0a08869ef00b84bd410cbf63e54c831d785aa41086f600e8c81a7ac05e0ec8195a79c0ae1798491a78c0be147813da77deb27b784e67a05e0f78387267b869db73d9995a75cdd215a69d30a882f5a73cb5e2d98f31403cf6640369cb3d985763748ffda53cbd60f34e63398a94d301cc060f069c70c883d9a70d6ee0fb980d410c02600885aa4108571a6fca1a26f69bb16ba165a6dc6ea1bb803232484c5a6cde5a7998746783622f88b838e9de69af3d3a3a1375cdd615b69ab0fb9695a69c33e1f9688767d901667b4d7f69790166994d6b35f8d6a874526b3c18be649a417330d8171892c92e89268332cfa8859eac2669ea432f0e3832d246cdd6a0c48cf1f38622233891a15d62438f9a241981c42e981599f311999d81acf6681a68efa3b8ad1920cf4e920635f8d79009a68cd6a3e3699f2ad8ea1a66c76ea65ceae3cc51c32ee91c1a64d4ee4099501a63daba4099ae1a62cd723e65aef6bb90266b26987397a385a60e82a1726067334a065a5fcb6a2d986f1a5ee37a14e6977588901658669736b590166b3696f540901654267ff2a0a7fda5ae37a14f69672c8827d870cbe6870696300d803e26882222c2695f35c8f91a56ccde1138e21a55cd763588ca58f9cb628f963ef396a3eda54d4f23c694e5a53c2122c88a822c3694b2da8b661be63ef2a0a3ed5f5cac22ac8b05469d1a64954b1b2a08b1a5f563e33d989264024b1f2a08b1e8f869472cba3e1a50cc0a2b761fb2f3832687e693f22ea50da4ec3268855a2b68a889269d4f1337c8f12a4de1ca849693347991be288692f2269205a4ac31e0b88369a44c182a446847237a84548fcfb648f61bf05781c92e7e1be2e78be283e677f9df9001a49c62e09985c9a48c1a609d486b0258869a47cbba2c263772efa375a46d19a43b68ab0baa8a9a45c2760a28b2a08d409f2fc82ee027691309d81d22b8690f138a5fda42ccda86e69072cda8b1a40c212398a1f5a3fc44ea304a2327c8a21a3ec32a88568f703284c188ac316245a229a3cccda335a185a3bccda38768eb4008ffe3978945a21cbd22ef8d8ea2152a32c892a1a39d72ea38c40657d68df0fb9745a36cc8e38768d70488289a34c92626368cf0448275a32c0b601168c704383655ddcb3a0a254ff5e3976626b977553ed4fe53d89ae53e63938e48ad1a30c1220dd853e14b8326900411b046a8bf0ba83658edcaba8ed68bb04081a60a04f1f3d9893a40049db3c789da2e74ef73bd8eb9a2dd21e45f64f332d84498b5d5161139511274c9ae8b5a3a5027c9d249ca4d293c809da2cc1b60a248ab22a97414a2cb924a2a1bda20e3160da62d7a208b753dacf6a8b568af3eda7a62519001a2ae2120d94f173c58ef232968a731f8e79280c9a228068a33d9893a051689f3d98ffda26d21642b689704aa8933318d95a23ca769e84f231e58cd63c8688b3c58ef284f62eb24ea2e942dc1ea0f090b69f4688704a8a69a20d1ea4806803396a801a1fc28a2be82751d0e02a1d09ee11c5c7167b59ff61c79e59281c4c62818d262c5687b73d84c1a1dcc8a3258d99a09cc7ea09687314b937614f686f00781c1a1ac15a02d8221920c92e0514ceb049a48128fca4228f853e026c09a33a49df27889de83e8082333853da19ce963ff52234849221a18ccda277685f81f99c5a16c09211d68572948da5a14c42a10b8875)))) (q (q (q (ReplayFast.packedGroup 6 0xa6b9242adda0da79ea22a4d9ab6a11b8e323968ee63ab99165f397d27ff97c9645d91664d991a659996265a81ea27c8aea794a68e4785917645991e64e84821fd9f31645c38a0c59ffe645994650399417ffc6c61fd9ffdaded01a481aa22405a5b98f3cf4ea8fa3ce4006b773d3aa629706a833d3aa81adcd01a9d29205862c0868626b6f7c69de617f9f6165dc9ae65d6b6b995a83630aa385ad9c41a5705f137bf9f1a2139f11ad8cd222c08e79ad7c63e9956b5b2528d425456b5740992068fd83f65f76b5302589e1ad3c4060fd9639ad2e14e7c4623f9638efe3118cda88f47c30fb87c1ad1c406102954e514a6c72cfa6c58d4c932892a14a30ea351ad0d7ea5afc3ee5af620f88387bdacfd7e60fb96b9aced01e5c86b3712ea6563d89cc1accd392404938dacbc3da0f58bda30ea4458f9c03e01083968f96b2b570901256f50975688316553435b4258359ac9c3f65fa59bf406902666f6b230fd97e15add01e5ad6b1f4089206ac6c40e5ae64e73118fb693959c340899c187fcefe87f6b170fd97e5ac4ca12a18a3d9ac3ccc63a48e1d497c0a628680f64978d55420c70ea45423317f80ae08c81ee42090e9282ca0a08b6b0b67b90224069a068e29a09ac1d8d640698c589dcaba89d6357333a35503cc34603c6b032faa185270c06e270689b0a4a899abfe18249d6afb1e686f99aec2929ae6af733da5e9666c08266651a74698d55abcd0da43e6aef1dea159822c1228226aeb046804588ecbee3d5a239917e45e90463471108c3a8d165bf082a5bd8bee2fa2f76ae73d58bf68a283f23e56ae33d987eda44c9f229da9128256adf0488275ab6c15a9076ad744491f17d5c9ae7d55bbb7049c0e1e89bb9ab4cfba1b764434aca44248464d32fba269917d1f6895a3a549cc20a372a4d249c82758d7e45e8d761c33c3a1c1ab2c07604d802e06f6523364aac943ccf4e43c602b2fda22d697cf0e80a583701f83655c8d8365c8aa266975723103972173ec32283d9cfa88458379489835aa0c92e2fdaa818dae36a8e26acf2fb8f9dab2cbee29a61af339a1ada6fccb2a6f400f00380061e886d631a8495980c256980678f3408db2180a78d449e18283a8232319912597ac49297a8d49ab1ccc638669973d58bf68a28f96332a995ab0c12e8266abf0c782e28456abb75685ca4816973a5c90124079ad182fd79e9e9608782f8dc28216ab71b187fa1bb9ff5aa5ea9aaa56ab30c883cdaabd4ee6b3868267c6aab681867a5406aa7607984e1b19835aa8d39e4f587fe4e96a9faa69821aa5ea966096a9baa698ae3b3989daa6cec63b298a1aa5cec2606526f0c9926da36cc7ea3667c79f19ad66b18ece68d6a930ca832225145c72b085c587ec31e87e4dc73718aee2a36a8fa75906a3ff549f3678d9a3d5949daa2cbe6311aa55815cf7e3dda055aa1c50213a9e85a6ccd0e36d8fe5a17cac207152373eda85d1d0e9b248d87417b1c7467b1471b1c687117b2ea861c3873a7b26a877b587227fd6a5f9708cca9b964372fda23988ace9aa9854e70ca87e551ae1068b9807a0c1543f1fda229503c9f290d52c750faa5e53992c6503aa1a0fb9469a86c9320c8a2eea8683d9a87ea1e0f66a83402a26a4008f9e39c8cca8746a7f247898d503c40650367d70e1889a9f56a7b3ea889e9f56a773ea88a20e1886d648cbf66486a738a1aa6f30e8441a9ac44e42fe37a14c4c0747991f248490be3016a6703584bda98de7a3f0a385a97c40e50f6a5b8b9a1060ca8bf63d38fb68b8a26a8e1a28a24e8ee23be87723438ca61fa85267316a573fb8f923e58d123ef410b0c9810a8266a53223a511a93d79e7306a4b4119101a91cdf63296a433318f91239cfb6239692f221a92da8fcf4e4026a3b346a1b53dac32a2fc8f69a8dc16613080d22f7663798d901a40499f198dda0e40899f540fd03e111546751983fe0fb83fa50d546798d840e102946598de6365936a2b00b802204e693b50a83fa590413300b802204c42d70a482d5a45ceaa1b568ff32f874e01a8445676c05a67680f5a2accb6111689b1e8aa299f4c4d2111678f124800615664ff93fa4fa297500f0ce900e9b4cc3a0f766c7244a25d9aad1f6904571b5c697bd9a3cd5a0ac8b7d967c9320c8a0f6922a59d2a1d71a5efaa262a198f5967e8aa372652b02da4c573ec26e0e383cd2a1c40e5a34a030c981fe0f349cb0498bf231089ca73e8b360278a5e0b98a0206a8a85661c36e6618365949c5ba9b1636f102840e5024edb102840e5304c630a48b723aa82d63188ed982dc2920b45ae31a8a36e2d45563967a6d25585adb00f802a07046a32fb8b511a7c69e1a686a267b469f52d869e52c5a8b0a8839569ae8266714913244812682683660c79a6a06ba7560c15a6b69a8126244836682683260c7a0b62fca79609d9ada6a2852e18e898d6b6c1262fca8fea4580220c15a8b11384520c15a6b2448126a41a73a885831e0c981a633a82760a28b2a9cb8322) (ReplayFast.packedGroup 6 0x5fad7ea3dc8f767f39ede1669db55fad7ea6458f7e7b8859a76e59177be859a77457eb7fc8f7e7f457e737ea7ed5f8c0921dd84695f6e09a2fca2915f4cce6a66435b0d6a4115f3dd025f2c25272f57c77669d6615f9d815afc15aa1ba4c5288c9f226b8a7686c8a215adc77aa0156af0bca22150fd6ae267a58d3cdcf363e44bb327c8b5a26b903a4838bb247391b647a943d5abcbe688f524f45d91fe2df44271098d0249356ab082a45a91496aa30b83922f08bdaa8d8c8e349857219556ab082a45a192865a0e4a2715a6c52e900853d570c3228224a373128a3556fc80220195bd56ecefe3fb55b31349fcd56bcef2ab455a73d5a39d2e6c2f22e6559b250820aa71554f0bca1c14a6d29a065543f28880dea44540fad4a3160d9539336da8a68d9538f866a9d911be58e267846d4e2c40a4b153873618bf69708bd23e48a5a29a8efe3bea3e94dcca522d452fb0ca87731dc87e9451c32a0ddaa7e72c51433d48d5e3e750972479cb1350cf523d28d4138bce2e7f29f321339ed938bce2e7ae84de7a24e2f13484f67c74d438f08ea1025cc462d7a58e3bfa1e63e49d122678cce0258f523d2a9d28548ca52eacfba38ba43920ac6f61f9481745b837911bcbe63bfa2310f0c816481aa26181846e2059206a89966a0f08baa5f343c311b8816481a74aa898d420f09ed251e8829332c3fa508482b20aaa2633297e65f497ca58e8f133b287fe91c4ccb332882a9d2966a0fb96ba3c496a25a68eca1ffa9b68bca47a7e585fe7ce4ccb20a966a31b8cca0fb8f135aeaa2659a93722644ccb3afaa265f997d25f287fe1b1963a89388920b3914120ace7ea89a74a59a8f4e9b9a5c23c483ee4cd8cc90f0c46e205920659a8d4220a909645183c22eac3ee5a743c3350846e205920620a9096451898e23ea74a0c583ee4e18f4e8e2a6e6a97a6ea38c96965a892fa3b8969a0e2a02e5ab81ea50383c28fc96aa42c8baa90d915250f93654e1cd4211b8816481882a42591460fb9599451d01e26388faa89a74a59a97e65f193365f397d23d3a38a9b9aa5e9ba963a3af8ee25f2838680b86c622482ce5f6840a2df945247d920a45ba25645190aa88087560ed8c0a1fd81822b99366074aadd425c816481aa26181482b2059206a89a5b9205c46e408902620599ba3d3a2e20ff97e224f882a410841a56e482b409997e65b902266e894a3c08c6e65386c61fc887e2389ff5205c81611b882a1038f134bea13120acf4e11b8f924108d8a106ab59205d022ac6446f11b8f1248199be67088163d393923e4904288aaa6236295c2397936620a993219b9fc9205c46e3c4920667099be4e490963e2a22aa988d8a8a98e5e4d9995664c866e2059fc9425c46e3c492066708f4e970ab653c4cf12570898e24cab253c4d392a86ab41350d3864818d4211b8f1242597e94e1c46e35099b64e499be6708f4e2f9a28d425d392a869ecd3c4cd4211b96bd350d09635093863c4aa26569938a3c4537321e963a5a796a25a686c61ffa47a4dca5114e2ea263118fb68f99cb93c4eb1e4814d43425938a553920640890264e399ba5ae8fb63118fee8af8ffe37ca1269e98d42238aad23c4554fa89954e569d59a947901e96d559b5ad96b9553cc46a898fb68f98fee235966a9d29ed2553963a5a796a25ae969a8afa47a4df81ea5ab554f37faa265538bea66783eead1554fa89a6dd4e2d0964e1d9b24089206a8997de0fb96b1425cf4e4e29d12410938656d954e66b9096ad396b2a898d41553cf4e4e29d12410ab5656d538b8e28e328b888fa3d3a1fe3c08efa3b88efe65299ae4e190268daa02e481992666a966a8fd996a31b97de65e83160e290b650383fa66999a24b18bee2cd8f9e7ffa2254e0e4a24794f133ed95768af8ffe3948f123a4875ea8b53731769fb54b5c05aa6f509784ca3951f0c926a038e5281a446f3f2991a11bab2a404901aac5aa26481446f40692063d3991a11b8f9e91386071f0a6e111bd01a4819016646ab724258f8a11b954e4b58606332ccca3e2a3ce24c97c65f897d25f38d8a8a99e7a4d997ca3ab991d181cf4e00d803e00a938a4dc93369f085668368d8a24ca5964e0813e4d980ea181554fa3492054b5eb7264690960fd846d0d0c03601083429f0446f3328f8a3af901a48190163d392d656e9e7a8f3aa6288aa0da362a2a63b98eae9fc88fa24c8e329958e5a4d9846e645954d425d01a4819016646ab7289a8bee913898e23e89267c9a27a4b5959a569954e42595aea98838a38c8e5a50395b189eeb724069206646898e249901689aa44e7c98d8a9af93660fd97c64cd97ce88a880a89e5f27ac895b97a4cece0b1a34e1fe9e91659e44e3e759632f98f9d651cf4e2fb8d6a3e759433a88b3a38a593b7cd84fe7c55937aa19cdd647c79a12087f61b1ab6a7c9591badc991a4048fca4069206accaa1aacf591b646901a481aa229d09335646cf4e4108ebe4069206a97aa222fda74e8f38926ade88fa)) (q (ReplayFast.packedGroup 6 0x78653fb52d902652c539736c860297fa122156533b0a982f94bfc41a8db841e4fe458f5f1858e7ac85867a6458f166858e7d752bf80ba3892ffcbfe4e5840e4bf4bff2ff933a0fb92fd2ffd2be02c820e24c83da4bf83222ff52bf4af840a4bf5a4fabe883d674c32aab859c33d9aa8d66fcf4ea9759172da991566ec5ae84b59b71c9a6b966bcdb6ac359ab099a869270ccba27059a701fa9e1668c632823590b269990905ccc2605c4dd705e8dd549acc4249a52ef4bb80b1667e70a02c597b19e8666481596f9e5a8c1658e3028f8593b2fa999d28fca3e27759172f3a7ad642e96202c55b304aa4d5504c3ee5fb540313180d28665097346852642592514f9cf52346a5c14efcc7e3248f5235b93bb6588f314e8c07664f50f7190a5cd155cdb217790f6155539b10593994cdd336504840a54f533710593354e6c40651244ef13b939a73585121439ce54e6c4ee7369f161459f3513bc4ee4e684e21399d1d4e6c4ee73f84f27f344ef13784ee13a9d0d136d39a136a9de13784ee7af539b4e6993a13d85067c8539b7a09e7e1449e8d136c4ce13695b10f5cc4a23c4393a8385660e483d54d3dd52755870e75353371019441047cbf20478369462d18a500531f18da1a54c6cb5a48752fb0d3883941cc3a641c52db3de9909486d21a0fb83fe99f521b486964e106950d486c40e99c51cf2508e76087a35d1b2c306011832649240b302c921a4be86ca02c90224c7439f8e991e24738a7626ba45e9e8839e2a746cb1b292da02c931a4c7ea264ea531b655841a4b852fb02c93454b6c0b24d1921b0fb930946ecbee29950b324baa3d2ffc4064b646cb4ed80b302c8bfe4ca86ca0fbaa264d74bff1b28bfe3278ca23258c8a3f99326a8999d1356c99e26991b92ffcbfe1b28d5a42c51bb310a759403ea2640350b32ff91ba1b24bff1b2931e48692fa2ff4c070c8a4512ffe71a4c6802a010803e00da8d29e68f3ea89802a010803e00da79a4bc9a4e2ff81ea9d292fd2ffc31627ca9aa30190b22ffa3214bed21a1b2a8d2a8992fa66b83ee4cf8f124d590124d88fb6311a3e54becc9632280369d589929d284c6a8299ae0fb8c9e00f85724cd933a4cc8546471521b29f86ca00f803648652d324ca2ed486c9328d4822aacb51c7120865e7bf47577e89f6a1659ea11b2c75640886c944ecbf29c347571b280b21d54c0f65e90224fb47bb29d89f28e992fa2b8475710393291b2c7ba02c93d61b2921a9a087564eea73a9c047579dc8c8a3258a12368936a4f58d4600da85a4a493a61309f6e4e546cb02c931e2678ca23258c8a1b292c29bf92e64b49d5e4eea7724d3913a9a091c64e9931630380fe2fa8c46645939eaa88ebe1b188929c787554d3cdfe4ef8fb62679d5e4ee89f289592b29dd8e32a27934e4a4a6814d3cc9e00f8c9600d939615d84c64bec61617d860e7bf52d302c93d6486d01e4f251c7a16a771403cfb68f94f4724f900d3d0c93e8a1833a9b440b33d080b23d191bb4b3aa269a84b9300a80422e49d320bd4f4702c8f42356c406a898d592e4cf4e2678be62e48c1e400a44624983411c7c71e765870e1c89e0d3d0c0b265ba701356e7324b449977f9884e7ef40b3265aa2202c8a7f9cd92ba10292f129ec92e2604a2b096a5a1289c7122899ec67b24a271c487327b2499765b80b21eed2c21b2c40a4c540b365ba70665e80b21b28c96451a76e0c899ad1b2cbf69e599b65c840b365ba706263997a65ba706267802a010803e00d80b21b299b61ee8b9a9e7aa220fb93551eec7ba4c0aa220fb933d1eec042328879a1be8bf6a88892e1ee83ee4bd991e4bf47bb0108ca21e686fa4cc991e4ce46cb0108ca21e686fa32580364f999aa9d3892e74c8d92131939a4e840b365ba70602caa2266940b365ba70602c8b6e00a80420d983069b9877e26440b34c7996e9c1997a04980b24c6aa220fb934d02ccb6e1b28d3623e80b20c3a76d1b2c02a010a5c23e489928ad877e0c140b327c879a325803604884c20378b5a08e899600aa26e28991b646e91c63cea25635690423af89922df8a2a21e96b601b89b602c8c0a3e999a22b740b345b8f463d0921aa14887221b8a7a29f8c7a1b287aa1ee922a4459f167a080b2176857e1ad51472fd8f5684191464bea1f166dcbf68e88bda8df59af00a804200f80366b759ab2fd8b62268803e3258c8a00da6e69d3aa229c3a3aa3678fb6048a38e263899224b877e08d969a23c85ba09d59a70e283864bc59a338ca385303cc9e3288c9632291ca47d8fe64f28dfe4f193be303a49a904598b2d689ae6628a9b4728a9965fce020f0597b3278ca23258c8a3f9596f65b83fe10392f165bc41a655996b10392cd655c3229db594f26ba45e8e9834aa4c594b26793e696393f14f0c93e8b853533d3a1492e6cf0e2e6531f4d493c2103931d64ccebe2e6cbea2e6471f765a7461c2871e7b8592714aaa154d4ea264d483ee4c7591b370a5ad645cc46376a1862678ca5) (ReplayFast.packedGroup 6 0x2da86f61eb886a6fa9b326f89bee0009b922f28bce1c087ea2109b0a01f851ea0a47af1eb886a6cc494f2d78bc62ed8a6629a8aba026486b000a41a6e447af2d98b6a1bd9be26fb80026e487ae6c2807ea0a851e6ed9bea1e887026fb89e26d883b25b947af2d98b6a1bd9be26fb87ae210c0de6fb80026e48bce2ed9bea2109b620dc83b20d4951d210cb5e2da8bce2ed80920c0c3760c047af1c09be9168c76a6f8448b2d78b6a0be419733da9e5052ccc63a78d9d029c5eaa43406b343843d000c0026fa40072d787ad000c0026ed848a0019bee6f7895e16584f60298d1a01a90ce4319166446814a1aa85ce0659b4217d9c0610fcb662d88cc68ee41973469bee6f7895e4dda1b61e6852620e83566c2414b6f7814a6d082620979b0a7359b31052c23a091824e6cc9b0a6ff807602f85269a4406b6f784f60019bee165848a01a8439029dbde13d848a0019bee1659c0232d843e431911a25780a66c2806a0529cd66d08252277414b6f784f612280066fb859632d843e434907610c8b622da9b32172825e0eba6b65088196052a4c901acb5e01a40a77009bde13d80066fb859610c8b5e037853e4d980a61eb85c9125dbf22538bca2f39be21f988461e79a49111dc0a2f28bb67008f9a3de8a85015db326d8a7ba0e9a5d5001c48a0009bb66f784f625b80566cc859a097a5ca431911a1af80061688e8e70040076f79b32166825e13d896e122a5ca431911a1aa85ce434906241d90ce45980620009bb66c28356001883a03b8d1a1e680a213140576f7896e13d8b5e2f18bce2ed84966c283760d5826211189ee0159bf67008a66286958d111db0a6f784f610c853e015c0026ed8d1a015848a2d789ee3319bf6330844643390d2459906221080fa3db8a123658e9e6ff44976f7896e13d849612280026ed80be7359b42094886a25885267008cb610f90c644689df3a386bd258cb622da936623481a6521486b15e9bfe09ca85d1ebca122869bf68ed9bfd029c05612284f610e90d241880026eda4ae0299c0643d9b41029c0a609380f5168cd1a6f79b321668b662d885264d98cc65f98d9e2949bfd001dc026f79b3216680622d79b0a09680ee03e80062848a1a0679bf62a4a861125c4966d8834e125a7ba16845e33df897221045a312280026ed85e26c29bde13d957e149804a16845e31259b6212280026ed8b662d88b5e2f38bb603785020d4837255f95da0129c0aa3f8b724349bf641885a23468cce6f785e23299b32096859a03e959e2848dee27745e3023a2766ff45a37028bca2ed9c023e68f7a57744972d782fe2f38bb62da830601e8375122cb661bf87361c19b62a0e9be111fc086a81404b3f88a25000c47e00086fe6459cd9000c4d22d7804a43490620008cc232f8cb66fd9c0a70089ee9629b326c2806202a825603d80ee284835221a9b61003cac22d4400300087a26f88b661e69ce5000c00e6cc804a430a18200084d211f843216884966c280aa988848a3409c061789b421799bdd178c5e26f79b0a30b852e6ffa21e110826252045e309a9bfd125dbde178848a02b8495178c5e612545a3173848e1228d0202b9c061919b41125dcd66d0400f01285e26fd807243490764339282459908e4309286860800213484321eb8496168800e6f88c521e68b5e258895a20e9b620d1807a4ce4c5310c84d2000804a430a1824a190d241d85e26fd80721eb90ce423928212585a2003a94a6f8495b25892f9003c3ae1e8847e2f28bce1b087ea2569b6201e800e2d78b6a06896765c782fa04b89ae5c449e301eaa05256c87a2da82b20eca7925b944976fb8496702895a6f889e26d8834e0e9a0b5278c07a1dfaa05125dbee23e8b560b79b622789be21e890823aaa4ee0a5800a0a684963428d06415917e21c8faa49e49e32d98b6a1d886f50b7c34e0e98b720b7495b2d98b6a1d986f51ebc04a1789bf601c90d241884d21eb9b09178d0d241885e26cc8b5e6ff895a6c28a422ada315256c06213487af02aa601178d0d648c84d26ff808e2d7a2762ae9c0233889e233d9c0a2848f7a354404b2d7804a9f4806b01c80626fd89ee6cc404b1348b5e01a4003134847e2d78bca2f387ee736800243790c6012806b3309bf627b9b32972859a6f7404b00090e645990de4318bca2f3847e1fb9cda6fc87ae1348b5e2daa7d2012806a6d8895a20e83460be40032f28bce11f87ee7369bf21eb84d22d785e24a190c2000a2f61259c02314a7d201c80566fda58a6c240031348b5e00080aa9f4a8aa6c28cc2700a58a6fd5cdb1bf8706a5f9be1178dbf21eb84d273685e21235cdb6fc87ae1348c6a73f9be21b5800a7365cff2f28bce11f87eea525ce72da86f9736c48a178c5e26f75cd701d8b622da815aa325cbb6dd83526c75adf6dc83526c657c76d983526c34a27335a9cd088c03600f82211d0e89e25147331d0873290a9e121ce9e6d1c6d79a3b397891c4c71a7b287111c6c71a28947331d0a42a1ca8732))) (q (q (ReplayFast.packedGroup 6 0x1804a03b9c0a01580526fd9c026f78b5e2f28bb66fa8f9a1448f7a0c082521dd9b622dc92c664081220d3962d0c0c0023379b91094c0026e48006012807e85840ef2d98b5e2f28bb6339877a03b40570159b320979bdd03bcf9e3cb40570129bde7359b4203b825201540ef0009b92012807e00185baabb9c0a0149bf67008b5e2f28bb611f9b626fa8f9a2dc873e3de9a41015c0026e4804a01f800616eaaee70280526fd8b5e1dd9b622dc92c609c9bfd014c0026e4804a2d7a0f22909bfd012dbea01580026e4800601285be843404b6c280560149c020009b9200180ee6d883522ed8bce0dc8bc66fd8a6628695d61cf804a70240570149c026c280026e4800603b9b620d48bb62f383722d78bc62f2877a7028f9a3de962e2dc9bf6026a0f22ad8a69014db0a0009b9200180ee6d883522ed8bce0dc9bde1438b662d88b5e33480526cc80561488d1a5648ca60c0877a7028b726fd843f0268dee833430300180026e485be87b40ef2d78b6a2f38bb602487760c040576ed80aa0139bde096850e0d480ee416805610b9be21c2a89910bcb662da86f5015dbde14380060009b921bf875ea269be1014c0026e48cd26c29bde14380062f28bce2ed808a16ea52611e82da14886fe1d79b620dc9bb61fa9be20148352a2680aa1e8905a45695a203b868e20e4007015800600085c26e4400730a8c160009b921eb80061e08fee0009b921eb80061e09c0a6fa8f7610b843e1229bee125889a227979910bdbee10f848a125889e0009b921eb80061e09c0a0158b5e27b9bf632e899a1da9be23aa842e1bf8b662d88bca2ed8f6e3e6a37a3b4852201a8dae49d9bb67018d0231e44970009b9200180560228b5e2da8bce2ed84960dd82f9125c43e0009b921eb80069ab851e168448b12280026e487ae0018782702876a6f88eaa6fa86fe6f784969ab85226c29bb685e9132439806a0299c05125c4ca6fb9bde0009b921eb80066fa895e1e09c0a1da9be23aa805602286fe2d78b6a7008cae3de8ed2232916a528448b0009b921eb80061e084890b4c7a265640076fb9bde1259bee0b489920009b921eb843e11392062279b622f38bb66fa8006700a6ae6c283720d495f5001dbea0158b5e6f789920009b9210f89ee6fd84ca0b48fca2f18bb634d8cb20019cd61479b426ed8cf606590ee48c85e22848a5a3538ac239fa815178c43e1329bde0009b920159cd66d0851e6ed819643991661eb844e1bf9bfe09c8ac28cc8346178400734d9bea6d880026e48bce2ed9b0a0dc894e0d4800658244472a480990b4c0560009b9262e85c226487ae6fb9bde2f28bce6fa895e111876e6f882d29ab851e7009bb61fa87a26998f023df9a610b4db620009b921eb84461db9be20a4899201585c26fb9bde6fa895e4818b5e27b9bf601b98ba13286fe2f38bb66c283720d495f6588889a3c082d258790863dfa89a70085226ed44476fb9bde6fa895e0158b5e27b9bf60009b9262e85c22649b622f38bb670284462dc8cba585837213280561eb86fe6f780026e49cd69ab851e6d09c026ed8f7a065aafe3b7448b7028fd26fb44470d39be910fc0026e498ba015c48a10f9bde6fa805611184de6ed909625f44471228b5e015a58a6fd9bea20f843e6cc87ae6fb80026e48bca2f388426d883b25a18b72702876e6f8967a21184466fc48430009b926fb9b32122883e6fa805610f87ae2f28bce1da9be225f83ae111d0966ed87ea98f40576fa883e0009b921eb9bde7008512015878211140576f79bea7008512015883f1229bde6fb9b3216787ae0009b922f28bb6113851e14a9bea70085a26d883b220f876e7028f9a3de96b920fdbb66fa8bca2f39be21fa87a25a745a37009bb66fa80026e48bca2f38bb61e0876a7028f9a6f887ea3de87a265c448b1eb80026e48bce2ed85a211689de0dd8489168db326c2804e6f7825a10f894a6fb859e1eb80026e488426fa850e27787821da9c0a6f884466f7850e0009b9211986fe21a8f6e01a9c061689bb634680026e4806a7019bde143886a3db8eaa2d98b622d78ca65f98dae37b8d9e0268a126fd899a32e89e2416915a03d883e028879a99e49e310b92868378c7a03d906244886aa38d86bd277db0a6f79bea1439bee6cc859e1eb80026e48bce2ed9b620dc83b20d4a2d5168dbde168a18202945a302a9bde14386fe0009b92416915a03b883e0d487a21689b6121adbde8d6886a7019bb602985ea85b49630d2a2d521acb662d88d1a5f98d99210dbde4d9850e6fa443f6f79bee6cc859e1eb80026e4843e1189206125c95e6fa443f2d78b6a10f82fa10f9bde6fb9b326d883b26fa895e9a1443f6fb9b321259b620ec9bde16787ae0009b922d98b626fa895e481844e59f85121379c026ed8d1a10f97e67018e8a5d544976f79bee6cc859e1eb80026e48c2e3098b622da876a6fa895e1259206113884209783ae50d967e8848512137817e7009bb618eaa39210cbce2ed83751ebcb66) (ReplayFast.packedGroup 6 0x39042d70b59b99052c14a00142d71619c52039c5be0f0401b0069b6e161815201780e60a4805e16181521bf86da31c855e052c056440401b16181521bf801a03c906605282d301790710a6cb662d88d2612f8ca61178cd61e4414b1bf8586054801a03c90c20388b662d89b726d6877a052913243f855e1548dae1748cde6d78d26329414b6e28eaa1bf858605480f243080e26d691162f28bb693b86d29899b5e1e69b76153ab5e18f9b3a132852211385da8678f9a201992d03ce0ea4a1855e154a40e31c85d21b486da1e682926ce854e6d7401b006858605486fe6e19c7a0a480f26eb80e2430a0ea4a1855e31c86d903cc05e16181521de9caa66d80e744d805741d9071006c58605485421bf8b5e177800643ea0ea432912e4458972039801a6dc80e26d6877a6e2800a93b9b7a6d7a58a1488055038c06213d8439006d12e4328586054842a1bf805e0a499b61b386da1e687a21e78c5a31d844a00680a203884ca99e9bc66f6877a6e340e386780e26cf9b8e6e8863a4dd40e716185de054800683a911625c80ee43e912e4328db210a86fe0399b8271d9ca601782921de86da6ea8c5a13da05d03bc51298e40e73aa99b61b69b8200585123a18cf232b8f7a8c640e30388522113845a6f1aaee6f640e34d9a67a1189bc65ad9bd9024c95e2f38bb60dc80926ca9afe1779239024c586096850e56185560d49b85019ccd20008bca2f3804a0028066148844e02482da4aa876a7069c0e6ee85922139959024dc122d78bca2f38bb60dc80ee6d997c61d78b726ee87ea57a4067002804a0008152334842a038857a11c80922ed8bce0dc8cba019899a1bf8b5e6c39c1203b9b660d4875e2dc9592703829246b82d627090860399029038c00a012800233480e211c80922ed8bce0dc8b5e7049b665f1a0c5038c06a32e806626681521bf8cd210a8b662d88b5616f9c1a7098db203b876a703884e3aa855e43e912e46a927e49186da33b8cfe33e82960a697e63668d9e3db8a123b489be3f380e103bdc127068b5e2f38bb60dc9b665f18b720ec9539014c5860f0400b00085860128cba26681522d78bce2ed806a00284ca148844e01480ee0ac8b720dc834e56d40ef14884ca000858605480ee1dd9b866bf93966d740ef14884ca000858605480f236c800644180ee6bf9b061da84263aa9b1103bc586054825a03b40f311385220008bca2f39b8671e9bd64aa876a712884e0b440ef4e583022579bc5014db1671993966f0400b01a8002161804a32e806626681521bf8cd210a8b662d88b5e2da805201580ee6c59b6e7149c6609680921da8db2001847270a90fa2138eaa44b905e49186da33b800a5f98d9e28480f20be40ef0128002161806a014805605480ee0b7825a052876a6dc9b862578301052c04a01a8002014858601580ee0b7825a32e806626681521bf83a22579c7a70c80064e58eaa43e9bc671c912e4178d1a837814a28480f50e8ccd22d98b622f28bce0c09c7a712884e3aa83a236b8ca634687ea6f587a263843a30c0842a157a40a97490fa17385d26d592466f58cee86d4303177a5f90b7c00216181521bf9b2a6bf9b1a1778db2001876a257a40a43e9b12091912e2138eaa6bea62685e98c26c7863a6c140ef01a858632e806605486fe3348b662d88b5614384de6ca9afe6c19b1a36c8006024876a346895e43e910643f84726c497e6366912e46a927e463884e3aa8d9e3db8ed223186da9818a123f383a20a58cfe33e89be038ca9648840571dd85be6db9afe1439365014c5863af806626681522d78bce2ed82b22dc8372014875e16f95b64d9834e10a9b1670a9c660388292a928005014cbb62f382b20dc858605486fe2d7878e01483b2121968654e80566c59c660968006840a9e9015cb5e1439cba137880a6c187ce5c740532ed8bce0dc8b5e7149b1a6b7850e564404b32e800205486fe01fa6ae14a857a015806a0148b7201280ee2a4825271e9c720018a523a7a85605290fa3dba82649f8fca3b742532dc806600081522d783b209491b22708a120c0a9ea41b9066422a0ea00182de71943035a1823a19c813a99d96d5094c15241e907103bc066054883646891b283a907a00181a20ec9c79012cebe2f28bb60129c1d014c06a9ab805615e852a32e899a000815210a80527099c1a6d99c1e36c876a2949c0e052884e3aa8cee85d855d014e6ae15e852a3af8002054842a0148db200190fa03b9b7271c876a2949c320528eaa33b924503bc002054a6ae15e800643e916214a807e1bf8b662da80ee1da9b6e6df895e2948e9ea15814a3db8d1a6d784de69340ef00081520608c2e3098b622da8bca2f380ee34680be72c925201187e618e817d03bc00643e90e24418db2177842a03b8c6a3aa9c2a6ef9c4225784de294a40a124823a028813903bd2461098cee6f38a52052405301a852a2f28bb6726804b3a78f96a154007177a615000c0026e480060128052015c5be9ab40530009b92)) (q (ReplayFast.packedGroup 6 0x6400b0058586054800a006dc4a0529b69002c092006858605485421bf8b5e1db843e1138462109800a6db9c666f09c6a01783b200190fa44090e241d80a60689b162a482520269c59002c01a024842610f844e1bf8b662da895e0029b866f584860ec85d21379c8a59b844a59f400b0068092109895e1db858605485422d785de001910283a907644580ee0129b5e6f69bd201783b20028446068404b16185de054800643e90e22d98b6a34084de01244271db858605485422d79bc671e9c7e71484de109939671d9b1a002a58a71b443f024876e0068586054843e6f19c7a71f9c5213784264d9939671d852a6c6443f16180921db801a05486fe10f9b866db9b5e1778db225784de097a40910fc5862d98b6a12183b210f9c666f59c8a25785d2481844a5a5443f2d785860ec96b201781521508b662da85de0019696440864e41d81a22a4809a10f895e481844b24786f910fdc6a2dc9c59024c58605480926d69bae052c05e052409300686fe005809216181527129bbe6e58006133a6c1024c586018809243080e21228439024c5860548b662daa18283a80067199bd613d85d295f8c66012eafa123401b005858605486fe006804a6dc9b6a6e19b6e1d7800610f9b59012c016006804a16181521bf809203c847a1d99caa71a844a6ec447b161815271e9c526e7844b001843f41380e103cc76e1d79c7d024c016006804a1508b662d88b5e03c80921d79c763468522334800a329843e71b4093005801a03c805e16181521bf814a024442b2d98b6aa04409316181522d98b627199bae72880e234690c283a809236ba26503cc05e012858605486fe109875e03c9c660b59bad024c55a175809103cccae00190fa43290da11280f26e6442732b9c7a7148006abc80f1012c58605485421bf9c4a70c800643e90ca4369c2a0389b961de9c4e1099c4633c8cae01244271de9c4e148800a70f85be83340f333c804b1448f7a1a5401b259801616181520068d1a0129b866e085de001a0ea44580ee6db404b16181521bf848602485de001804a83a9c4644580ee70a40932d98b6a03c401b005801a1bf84862d98b6a02485de03cdc4aa049c89024c3b21bf8486017887a161815215081820129c4a70e80064409076a7a85ee0969b466c4863a5a58496172404b0ec86fe121805e16181521508b662d78b6a1be87ce7159c8a00190fa440a0ea432907644580e2a7a81a203b9ba20968a92721876e6c7809a723804a720401b0058b662da9b6a1be801a1f3884a6dd401b05485866e1800683a911643e90ca17780166da85421bf8b5e6db80e203b9b5a6e0876e1489b8a024800a9629b79005c58605486fe2d98b622f28bce1b0801621e884e10a9b6e1e1895e0069b86177800643ea0ea438911610980ee6d79b8234685220248496494a6ae3a287e624797e669f401b005884e16181521bf80f24618019116c4668ee442b21e8586054854206086fe0ec96a2172844e59e842a19c866ea7a9192231442b1618152154923a440869a98b401b2599091005c01a00584321b0858605486fe6db879203890c2860a0ea0019b8610a9b5e349829910ac5d211e401b0058062161815210a86fe0a4845a006800643e9102432912e10e844a13284fe1338c5a31786d6411879a0289bc299e9c61006c45a005801a018858605486fe13e848b1339bc1006c45a0068862715845a005806216181521bf9c6612284fb015a5c9122c63e34984ca13e9cb26c5447f32f8056112445b00580620e8c58605486fe0b5c0e2015c05643442d33498ac50a6cb662d8a3c1005c6fe0b580166d682920a69b8e17487a211f91321b58c7231aa57e84883a10a6c0166d682d61b0801a2189ba20a69bae017858605481490a6c63e01a82d202f8db60a642d36ea85126d68bce2ed9b020dc853e0d490f655e85da6cf40171b08b662d880160b4848a11644971479cb1122c586039445b1e39c7a3398d268ee42d30b5858605486fe0b485d26d7805e41c834e0e9906e422a0b50b4c2d61b08bca2f387ea005845a0b4447f43990fe11ec3a2319a57d116c7a21b085861bf8b662d88cde116847a36d8ca633b83a2437a0e2847a57e31c86d60a49b721de9b8911edc7a1de9ca9116cebe1e385be116806a9ab9b869ef9b2a0d495a1116cebe2f28bb63e699723deaa010b4c5860399bc5005c2d61618152177800643e9102438907600584260b49b5d111c4466f2442713787a2340848d0e8c4de1e8848d005c01616f8152161800644090760b49b71005c0160548586001910243e8db21509366833851214383a29ab9b1a6c8877a0199b2d0e8c15210a86fe6e09c76724805e0a4877a0e89ca5005c4ca148844e147a7be005877a71d84266c6401716185de054800683a911667290fa36c842a2f28bb63e695be0059ca66cb84273a18a29005d12e3aa908200582926e08cae9fe43a33aa912e2668cba411924633ba0dd0c0c44e0f042df36c80063a18cf2441919a) (ReplayFast.packedGroup 6 0x5c1819e68e89320fb9825067cfb6067901a103970511ec40e590446748b8e41117dcf6500445b02b8cf6179a5e9112cce6874419f406819d111c4827cb436b88483690ecc3b23fd819510fcaf2283443b2fa928910ac04200a899e0bda715109c40657e43eb30ea2ed0eccfc22fd832a74da83a0db43a34d898ae55ca37a970437317f860e7d3435317282d775683c10a4ccde8a54253a3b8e25067c40e06741ef1858602068ddea2459f79067cfb6052894a23a8fc25d0819e1bb972a1fc80f1067ea6e3ed83fe59941973f08fc630a832a2fda28a651ab768dea422ab9414f74084f27f8414b21f88a903ec8b622296e903cc6c67fd40ef18baa0d024cfaa0e1a8b621c400b002805730a8bca3ff40172d98b62005404b6e784fe71d401b6e784f67144017370a265002c00a0059b6d002c00a000931e012887a0ec8092015801a01a87960a68d266e384fe6f44057167801a01580161bf9b4a17b906e432a5ca6e64093005801a015859e03b84ce1bf843a431911a4349076430907e0249b4903bc59e6cf85ee41b90e201a9baa038c4e60654093053824617980ae17b81ee0faa19d012c04a005800a00085b2714404b00680166e6859a0f0401b0028002373804a00586fe2d99b6e718801a715809271485aa320877a834a53e70a9c6a6d29bc20a487b61398196839a915024c0160069c56002800221e859e25485ae03e401b0028002373804a0059c626db8b662d88b6a2f38bb618c801a714859e0ec805211384661188ca63499bc2139966e1799b4a05b804602d9b160dc8961006c63216a9069005c00a000801615e801a014c63241a404b2d98b623438cd2329401b30a8bca4004017005800a0008dce2d98b620068d2618a8ca61199069006c01600280023738b662d8804a329845e1198cd20069365012c00a0008d0e31f80162d98b62012844e84f9069012c01a002800216b9365006c4de1449bd1005c00a0008b6a014a792005800a0008dce0148796012801a0a68d26136853233b857a01586fe2da931e9e4879a02480e243090d2860907603ba9e617b9bc60ec9b5d03bc0e243391666d3895a6ce40936e79b5a6cf9b8e0ec85e659b40172f28bce005405f349862a12f802e8234053002800216c801b0028002373a0d2014801a1e4a53e01281a214c84da166805e6cf85e66e3405f6e38b662d88bca2f387663f88cd66e587ea8c48e4e1e898bd014c00a000801a1e1404b2d98b628f2401b2d98b6a2f28bce41a86fa005c62a18c87ed002c1821508586024801a00280163498b662d8845a0144017024805e03b804a005800a2f28bb6052876e014844e3a5806a3e6819e0b58512094968a0ec80f10b5dc766f483b21379689094c5124b6419f2ed8bca3e69b8a6d79b8213992d9052c182024800a1618542172806a068409301780ee012801600286fe1d78766015814a024896e06741a314c84da4d9419f1d7819e2348e9601a853213698f1067c5862d98b6a2f28bce48186fa1fb891e3a59929024c19e097895616181521ad911e43280e201a9baa1448091067c42a1619ba206880e213d82461ac414b005804a00285da17581a217480161d7805603b858605486fe6d782d66e3405f03b8016002805e1d780560678149068e27e10a9b51067c06a1d783a23a39ba9052c06a3a39b81017c0ee005800a1618bca2ed814a6dc805e1db9b8a01a8f9a6e085123de819e1138a85067c3ae5ae414b0608586150801a03b804a005800a2d98b622d7876e014844e1198db601a8ca6349819e0ec81a27299bd213796862dc814a72441a3144a7ba975419f2ed8bca3e68b5e71f819e71d9c6e3de8512958419f2d7814b2ad809903ec97e48140ef0128016002858603b9b6e05280fa7149b9a0ec83c22d98b62113846636d8e9601a8ca65a29c6234984e66f0414b002806a3a39c6103ec75e6e640ef018801616181521bf80ee1d99b6e11f9c6903bc432017c58615081820064057018805e6d6404b00580561d7800a16181521bf806a6df805e0129c95024c956175a40a3198c561af911e43698da6ec8f7a35240570159b7d019c7ce0b44057005800a16181521bf8bca2ed806a71c9c960ec80561db9c5e3e69c9e1448f7a5ae844e5a34057017804b6e9805693c401b17283c1005c01671080161bf9b6a002801a70c848670e83b201785860548182097a9ea41b907644891aa70c85423a5804a0198a922ad9c3e01a9c464b59b1209b9b46176896670a85121aa4067019806a711406743890ca1bf806693c9b95019cdb62d98b62337a95a3298d266ef85d2139819659b86466d1404b36d8b662d89422172844e119806a329941e7118d261399bbd006c05e1618152150801a6e580561bf80e270a401b2d78bca2ed877a70a9c4e0069c3e0198b723e69c461448f7a640844e66c401b0178b5e026a0f22a48a12006819e41b905e0129b12143835203e404b2909c41006c25a7108a426c4400b00585860548092002875e))))) (q (q (ReplayFast.packedGroup 6 0x4d78fc63ed892e39785929334557242848288344ff0fb8c3a4b48fc24d084fe4049839110c3a212380ce30e92d203c83b20fb901260843eba3480cd0eccc3a4b48fc230ca4829d3855a79e40f303c8c3a03392d213d848e0e88fc23f183ee17b935a40498a69d38bf60eca37aaa085b25c897ba64797f907be752880419f102945903cc3a212380ce4058c3a4b483ee60740cf03380f206781ee0ec8fb635f8f4e0ec93a63f0855507bc44203380f22fd8f4e3ed88ea12383a213d88a23f08fc630a879a1b186ee1b099560c890160fa8ff6250a0121179f2a07bab76ac246c312383a203c80ce06783ee3f08f4e4d2901661a855779ea5c10ece7120ec444303380f22fd8fb623a848e0e884f6228819e3f08fc630e8c2aa708eda0c884428bb8a0283d95c21bb9a123fd894215d98dea1e99ce1209f0a7d385de7c440f303c819e30e86b215595e51acc40612340f33f0879a1bb848e0e884f62288fb623a80f21b19c2e0338f4e0e1819e3e9921a10190168db961a803a14a2ce8b2e571960e584890a29da8b688040f3123819e16840cf123819e03380f2168c40657440f303c80ce123819e3f08c3a1bb879a16840f30338fb623a848e0e884f6228819e30e85a21b180f27fd87fe58746ab0b382ba58545a3486844210195e510ec02247e40cf1688c1e3ed8fc210e82ee0b98bea3c9848e0e8819e1aa8c3a30c8c2a30783228bb83ce47b80ce10290128b294ed168cfb623a848e0e884f6228819e3f08c3a9f18f2a1aa84421bba01640485a11aad01298a45a368d86c669844f706784f60e885a24049a81168c3a2123819e13d9a1a22f93aa17b9a7e3ed88ea3f08fc630e9e7a10183ee57d98428bb8bf6a6ba28a4d483223fd98e6ada9a4a67583ce12089167d39f0a1779f1913dc5ee1238c3a13d83ee61392d210195fd156c9a202c999e0888e5a2c544f712383a20fb840640484f6156aa224b885a1156cfc24d184fe55744f730e96024b49851123c3a213d848e549855a16ed0165ce455b4c28fc2404973e13fde7a9d3448f15683a23f08c3a30c84fe16e86ee12392d217b86b21aa86c240497251b0c89630c8fa61b1901259897920e2890e21b83fa45f944642ea9aa074a8025df81ea5b7892e397a01a70d8ada48746b326880b24c992f2a51a7351aacbf69d38fc23f1aa828de9e7a5b6968a64797211a6c3fa50b448f0e884f61a5855a13d84fe0e885ba548901255086c64b38fc22258fa679ea482546890a123aa3e24c950e0e2886e45b92a63cd448f123855916ee8d215644ff0e884fe13d951e0e893023f0a74e79e85b91a5d01654f455b06783a2156819e13d952a4c58fc22fd85ee5d585ff79ea38116ccf4e3f08fb61bba99613c819513dc5b20e8819e13d972e2258fb623a83463f08c3a4868442aad970d03cc7fa03c44f713d83f6a89964913de8d217b85b20e8a74a13d83463f086ee17f89321a587fa1b19e921a686aa16896d91aac90a7fe469b2e493211a5c4f65c8930616845ff17f9e920fd964517fcf4e0d18fc21758b922f983f65979e7a3e745ef40583a1178c3f659745d70fd965916cc3a216c85bb40596fd16cc4f606796ee0fd96424c085a33f08932a8fa1263ed85932628dfa23c455f0b1975113dc3a206784f6156d0125d64557110921913dc3a240484f63f08fb60fd966224ca4e20d183d330e8c1e0f4a48a2f0a4d913dc3460e88fc23ed82fe3ca84f61bb8556156972694c871a1fea005156cec6209847e801971e1b19735155c3a213fd0125c044f70e8901230e83f6110966111fc8260b18eca79943a30e88fb611f819e13d447f3ed83a211f9546067975e24ca65911fcfb60e8932e5d0819e5d7847e3f08fc630e8fa64b4966613f88fa2498ff624b86ee5ca96e2155979a9d38bf68de991e5a445571b1838a91ea432915914e21e917221d860e176899513fc19e3ed83a213dc98e5d744871b187fe7fe43a330e84f60e892d211f819e3ed9a8622488ea13d83a20c884863f08fc63e98c2a8d186ee69986c680484fe23e8ff2250837a67d81ee45d9f2a454845e1ef8bf61ff9ad513fc3a20fa84f50e8c4f6121847e0678fc23ed83ee61c84fe2498ff224b86ee60f855662a8fb661598020d18fc23f1901e62b83a22fd991e5f045573ed98563e988fa249983e880917645486c624b98024d8ab7662b87fe1efa00217a9fb5068e0127ee85de17d81a1154c40a51d44ff11f8fb60fb98564d8819e61c84f61218fc6307aa3e62ba3e260f8f126288beaa3ca4cd13dc406121847e0678fb630e960658883ee55c8932a8f963213f95f213d914e10283d2505830e91687c624295cd13dcfb658183ee55c8c3a3e9917213da20113fcfb60fbaa6e55c44fb0fb957113dc90a573a45a102941513ccc3a3078be67448f9e3439261123cff6263448b0fb9855121cff626384063fd819e3ed8c3a58883ee8bb987111fcfb630e970611f8486609a2ee10195e1121cfb60fb970511fcfb6) (ReplayFast.packedGroup 4 0x1ac83d20ae80f212383a20fb901655a43d303c80ce3f08fb6307893210aa4e20f4433f033aa260f843333f08f660cca3e234984be00c833e20a442b3d3aa3e10a84f10aec0cea8982b913fc90a88044433f08fc6849a4cd0aec0ce26480f212383a20ae84060fb901255b43e303c848e1ac83ee55542bb0ae8fc203c8c1e10a8be617f42bb0338fb623c83ea03c848e0e884f630c82fe0aea48215683e23f08fb63e48dfa3cc43e33f09e790ecc7f61b185550afc3ee0ec42bb3ed8f2a0ae83ee601981a55598222048ec20af9e650aec8a23f086ee3ed8f2a1c784320ae83e21108ec691f92de57a82ce1d695823dfa7ca79d444357b962e1b182ce3b39e550aecf2aaa682ba55b95663c495590aec2ba7959e66209a4850ecc40655540f30fa80f10bbc40a51c40f312384f60e18fa60e888a211080ce03c84fe1b18fc21bb83ee0ec901230e92d216497fe242886e45b92a63f18fb630785b23fd81a223c8fd637e8e0616f8ebeaa7871e2fa82ee86189e6102a6c651c45b312384f60e888a211080ce03c84fe1b18fc21bb83ee0ec901230e92d216497fe242935e3f18fb680288f216c8dfa84945b337ea4cd164c48e0e880ce30e92d203c83ee40483b2)) (q (ReplayFast.packedGroup 1 0x3342bb3f08fc684fa4cd03cc2ba03c84f612383a23e9833e0f483ea10183e240596290f8c4063b382ce2df901647d95ca5c8916e13f43d3) (ReplayFast.packedGroup 0 0x3ce4da0bf40cf03ca74a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,10492577332614666),(2,14524141822477),(3,16520778424461),(4,27960610824),(5,31333131947),(6,7436843799831081),(18,4186777297999651369),(20,32128194731),(21,122067),(23,32122949799),(25,16449637535366),(26,62771923),(36,1154401293196835181597),(37,17419503757464),(38,28507736741),(39,15146926027397),(41,20218437193225),(44,105667),(46,12528190827145),(51,128692),(56,20217631886863),(57,49629740),(59,25680762511),(60,4403268665779235474),(62,12386300099124),(63,14661586334353),(66,52769415),(70,24337789573),(71,13833189533829),(76,11565311006345),(80,13766483845257),(81,33080835247),(82,17333968206389),(83,4185964470067024423),(87,17209452206731),(89,26757124263),(92,32131618447),(101,8848420538773145),(102,32139219112),(103,6344063994313757),(104,2199384540940044624943),(105,6837676288580230),(113,27425579149),(115,17419642190012),(123,5663320107499940381),(125,6837813727534724),(133,6837815472627332),(136,13423693340815),(139,14179607584911),(140,941559976954068737546),(143,9293627406424585),(148,2328621457219003177100),(164,30780247176),(166,32946113747),(174,17279241256111),(175,12390752086045),(180,16449638321798),(181,12942391724172),(182,15693453019797),(183,2003295967061759498),(187,8736601314180125),(191,28501422229),(192,24337795628),(194,33483494071),(203,41756302),(204,4528417691002821800),(205,13357121608836),(208,8670225161075864),(212,25277581452),(214,785376304128700459016),(217,40183944),(218,1995748546808224752266),(220,4294052922707957263),(222,5660817893912503325),(228,13080099640991),(231,2201632750865519133),(236,1126334332071501910554),(239,1090234288351553554463),(240,88108),(245,15214568630444),(252,8636695169306792),(264,20075359784997),(265,14588952212509),(267,55404723),(270,24199113355),(271,8424898512916102),(272,17280995001534),(273,3392551656248598057),(274,17281532396709),(278,1108825958293239254543),(279,4439156313267195542),(281,12709269831470126),(283,34022482645),(286,12390729279518),(287,8595173534886425),(289,3429006858427067957),(290,17338547074077),(292,10351220965264902),(293,15828877396617),(297,2004972976303206110340),(310,31182112809),(315,31182098473),(318,8877339877325336),(338,24174422047),(339,32125832847),(340,8877338803584029),(341,576683178055931193479706),(342,16588557081758),(343,3825812288618639893),(355,11704359481389),(360,6767789364766749),(366,32245052444),(369,17349575277197),(373,14589757503513),(376,16513910192153),(380,45701291),(385,23126945836),(421,16513108293656),(422,12526286290460),(423,4330223018245905449),(424,8777430504675472),(426,3825818337415543317),(434,1792582160349298758788),(439,17212682104501),(452,16792832002101),(453,6626916070092853),(455,16791486146613),(460,16792828323893),(464,8812474077633694),(469,7331291516131882),(476,8672216411090069),(494,6022801863478645295),(495,10911423485731878),(496,16592046490295),(497,5588725115503012374),(503,25549431974),(504,4439156316898143369),(517,7444243346351219741),(523,6767926818665001),(524,14592735259268),(533,14536790617912883),(537,11052161512006698),(563,25682597543),(569,17274408102060),(573,16862091241644),(580,8739562842305169),(581,31452649103),(582,53304491),(609,25953398431),(625,5318192614606393360),(626,14664815948433),(627,4403973595556319916),(628,4088957734001225),(630,8072368135432852),(634,15696547383940),(635,55675533),(641,3736100264967216262),(642,2198916658883004014218),(648,2996110820121608),(651,8671395410446998),(652,8671395412546198),(653,8918854247750298),(654,4439754863674731657),(655,14596634151593),(657,22860613667),(659,5851778945556),(664,15970888681608),(667,13839371951271),(670,50690223),(671,51199120),(673,33330098216),(674,4294759445659458692),(675,16108059989642),(678,55317926980),(680,44592568844),(683,17208108747418),(695,22967089927241),(697,11759356201164302),(708,32928516757),(710,31998188233),(711,32400841414),(733,45664479812),(734,45656344596),(735,45664479764),(738,17350388730060),(739,3699787515171247238),(740,17139789300376),(741,17418832654996),(742,17139789556377),(743,8600133716494996),(746,8918446368716972),(748,2616245391560315414),(767,51207214),(769,13286388871825),(771,33349011009),(772,29703210046490),(792,586654382275300901792260),(795,32931145907),(818,11839088901660),(826,16588411839116),(848,4494292637446152386),(853,12674635349135400),(854,8494098487779980),(858,17282070057666),(873,17074703667368),(874,12393570708109),(881,2208356487588320457866),(882,13357121610372),(885,27291900075),(905,33885886636),(907,27960887337),(920,16589230792337),(942,17212950832818),(949,6767791511463976),(957,8813030684322482),(964,4263158111562269),(965,8918513877615797),(966,34013014681),(967,65629871),(968,4548368742477023380),(969,8883533780453017),(970,17350658468020),(976,48053902),(977,31991873166),(986,15902437633689),(992,13237654550507049),(996,65399016),(1000,12389920554524),(1007,17419776673986),(1017,16661580728433),(1027,34014856897),(1035,12390752086044),(1036,7081983121665035268),(1037,17208108725389),(1038,28603161545750),(1039,1025597568283200200196),(1040,33484826777),(1042,3681070253720017546),(1044,219983),(1045,29496514743318),(1047,203529),(1048,207625),(1050,32123738283),(1063,213789),(1065,219933),(1066,221981),(1067,17349552960028),(1068,33482703535),(1069,1043666891110413513750),(1070,219935),(1071,4494115953346694308),(1073,201509),(1074,203557),(1078,203625),(1080,203559),(1084,33484280489),(1085,32122162831),(1092,221999),(1097,13689750181400079),(1098,185137),(1102,14458119876249),(1103,213813),(1104,33483509464),(1105,8776740081848473),(1106,211767),(1111,1893767567580878885),(1115,211771),(1116,213819),(1120,222011),(1122,11565310955536),(1125,13214557417489),(1126,208751),(1127,20217631100425),(1129,11443182326026280),(1134,8776878598490248),(1135,215881),(1136,65392839),(1137,3068292138269955113),(1139,54353567),(1141,217933),(1142,219981),(1143,17419504545461),(1146,217935),(1151,215893),(1153,25814925356),(1155,28397003115542),(1156,28946758929430),(1157,28672417895450),(1158,50412696),(1160,2201914019010851862),(1161,7083676930625537058),(1162,276136600307031751799606276),(1165,17419376644776),(1167,17418428448913),(1168,17143547128473),(1170,7507623408116362),(1171,42309036564),(1172,31320526473),(1174,20493313791503),(1175,567718889554801260761604),(1176,2301041589711654978714),(1177,7569765862468),(1178,33480354509),(1179,8670227166728839),(1180,2033040465814479519377),(1187,27017947281),(1188,34020351647),(1189,193365),(1190,159786306414064146735172612),(1191,8777913276649094),(1192,14252498297486),(1195,195413),(1196,22967089928774),(1199,8918789828746946),(1201,28491950096),(1204,25945781401),(1205,22279223282185),(1211,63283395),(1215,25809723457),(1222,29497052402714),(1223,62740111),(1229,32252174448),(1230,14592593963652),(1235,4401786243832358924),(1236,33483480735),(1241,23129511976),(1244,8460289044455561),(1246,16448427742887),(1247,33619043023),(1248,11795095429090372),(1249,4566420320913822361),(1250,28491950109),(1251,4439156316495236758),(1252,8460700958678188),(1253,2001149307240846345),(1254,33860679705),(1256,11839114910345),(1260,33733826186),(1262,2328784010740611795124),(1263,8883605860083881),(1264,34022452895),(1273,33480855193),(1274,17345813512276),(1278,8457466832509968),(1280,4439649310553496743),(1283,14595962014361),(1284,6345165384997917),(1295,17419511114428),(1305,50412688),(1306,8775501788295826),(1310,66421429),(1314,3608800588281991696),(1318,17131724417160),(1319,1135521152921453744443542),(1321,34020383938),(1322,16447085301386),(1323,8811239545853579),(1337,16930540709017),(1342,2328115997146575047184),(1343,4547101556921633308),(1363,17139791915673),(1368,13215385853976),(1373,17419637979317),(1382,23529861777),(1385,17143552896681),(1386,7507624214211729),(1387,34020880053),(1388,8494304110138001),(1390,8918859485653692),(1392,17133874262673),(1434,66421431),(1440,3717099723945687055),(1446,6415535634976902),(1449,29039080072),(1450,1783539954434531475089),(1451,28635902614),(1455,3718155685171633805),(1468,33854616604),(1469,33885843996),(1478,17065020289064),(1480,32260022326),(1501,16588946610312),(1511,33213237442),(1522,3391712454533980680),(1523,6624438387745288),(1524,17350247147173),(1525,16383072373901),(1526,15970888659592),(1528,13011110677141),(1529,16662520235181),(1530,8600951756747309),(1549,22186109061),(1580,14539265597542934),(1581,16867732322988),(1582,44124813),(1590,529828537933653616107524),(1602,14319869312144),(1605,28368005286),(1606,23130361487),(1608,8918789685602969),(1609,31320001161),(1612,14663602745973),(1613,1736990112672211292710),(1614,8918442332754073),(1615,11839114910340),(1616,2328639613320301729937),(1617,33754026690),(1618,8777427529556052),(1619,3876132708717081),(1620,87693),(1621,33471413913),(1623,8460291861991589),(1624,15695874720439),(1625,17144228184735),(1626,26212336152),(1627,7611804286005905),(1629,2996110820120584),(1630,13217237851665),(1631,66445868),(1632,32139221164),(1633,3898158517912150148),(1634,2254795786663786015),(1635,4087238941247500),(1636,45788465164),(1637,2273100447006618365062),(1638,27432946313),(1639,63276689),(1640,32128194186),(1641,13766353039497),(1642,11978432912009),(1643,33885639340),(1646,33885869733),(1647,65391257),(1648,24607545515),(1649,17074703682728),(1652,25549425817),(1654,665327331016819347974),(1669,4474338760936452153),(1674,3717733872385948189),(1687,17140733536921),(1690,8883536470055080),(1698,21247109770),(1718,14044990873741),(1720,2300951269983241969800),(1721,6415121812836381),(1723,8882982945355860),(1737,14041897835146),(1800,17418571599042),(1836,15828877659785),(1837,4476030912020434056),(1840,66448622),(1841,16172475043465),(1843,12674429190720552),(1845,28357499529),(1848,65633463),(1853,15903245291158),(1854,7366886725853833),(1857,3446882592060413062),(1858,25543126155),(1860,33484826837),(1862,33484810933),(1868,65383093),(1870,8918790232984770),(1871,34021696207),(1872,29039080084),(1878,12942121703469),(1879,16588423123601),(1880,6274107029609003),(1883,8175715634696237),(1887,3212555566740691498),(1892,4401504215877573157),(1896,8175716446294061),(1897,4401293109648187437),(1898,3248858404953020971),(1940,14317584984117),(1950,17143693693634),(1956,4403895599917593),(1957,14592727389828),(1961,17416687291012),(2005,3753902445763531302),(2009,3428724833691392554),(2012,4401504215877311013),(2058,8774264563774097),(2059,16662251282114),(2069,8600954972960825),(2072,16654588274325),(2073,16035842443925),(2075,17068241526904),(2076,17418568697005),(2077,17418568702658),(2078,4476207521075644552),(2079,65655527),(2080,8425233371174022),(2081,17209452222635),(2082,17133872688273),(2083,32123737738),(2084,27836912270),(2085,22825489696780),(2087,1135576492449437673150094),(2088,45700746),(2089,45700751),(2090,17209454042763),(2091,33461973652),(2092,17210521779375),(2094,32930621074),(2095,8918238999184559),(2096,3665026206672904),(2098,11841933744778),(2099,26486067365),(2100,32123213455),(2101,17143558676681),(2102,33484825289),(2106,199467),(2107,45176458),(2108,28506688165),(2109,21380014731),(2110,27432946341),(2111,13012455741605),(2113,33468265108),(2114,8742249091680424),(2115,26488166565),(2116,25549422234),(2117,33460399252),(2118,15897598187146),(2121,16662522611906),(2122,8460704588861608),(2124,17419512177346),(2125,16860746438821),(2126,8777776389260469),(2127,16662251275439),(2128,1034856863838970322959),(2129,5318192614606395432),(2131,24474904213),(2132,31598945434),(2133,32130567823),(2134,16860476164740),(2135,65621655),(2137,24204364420),(2138,24204102283),(2140,17418166844076),(2143,24204365989),(2146,14592727390855),(2147,23399061130),(2148,17349581853356),(2149,44911242),(2152,12530343563431),(2154,7754814357316236),(2155,32927468181),(2157,15828877659791),(2158,15696548432516),(2159,4511354647745731204),(2161,4294045636832810511),(2162,64087730),(2163,7190004537305741),(2164,33749059778),(2165,33068236438),(2166,17144362944706),(2167,17418834507931),(2168,2338006959670036639938),(2169,34022468244),(2170,25250002992),(2172,33484288183),(2173,8495816743920270),(2174,4511353541383494276),(2176,5660817893913029149),(2177,7189451020506249),(2178,23380213668425),(2180,6836301899043977),(2181,27017948305),(2182,58027679),(2187,7613180284842641),(2189,65663678),(2190,33472999081),(2192,2338025219531826869386),(2193,65398935),(2194,33617707695),(2196,11839114384521),(2197,211791),(2198,45700749),(2199,7332395190661777),(2200,16588411839118),(2202,65399000),(2203,22553967759880),(2207,32132910735),(2208,34022478005),(2209,65629855),(2210,33481125529),(2214,3665026206698516),(2215,27019522705),(2216,66444478),(2217,17143552902325),(2218,22962928651278),(2219,2143214869714853450252),(2220,8670227180917398),(2222,8742729321386152),(2223,34021958338),(2224,5588619561984085017),(2225,5921439235773062),(2227,8777846453809353),(2228,17138985554577),(2230,17143547133109),(2231,17350657134632),(2232,66450110),(2233,33468265096),(2234,34020355759),(2235,25543128217),(2238,2272848033494997996676),(2239,34022448799),(2241,5851509723668),(2242,17414266387098),(2243,8493479469601425),(2244,17350254515372),(2247,7329981267219013),(2249,4566243645827679420),(2250,14321487286926),(2251,4512023838823888015),(2253,7365372880950404),(2254,7047339143139972),(2255,8776947720344196),(2256,38272275468),(2257,62484127),(2258,48063647),(2260,32397155999),(2261,16039071025805),(2262,33348768424),(2263,31998180494),(2264,4186388964260782212),(2265,16524812327084),(2266,17419512153263),(2268,29032788616),(2269,64828040),(2270,8777570231616681),(2271,14866129955985),(2272,65392856),(2273,65663726),(2274,66450158),(2275,22722979985),(2276,2032968233056112547972),(2277,33484300969),(2278,15965644468881),(2280,17144230531737),(2281,22967089928777),(2283,16864778488452),(2284,17419511098025),(2287,14539540475451930),(2289,16936995506370),(2291,17142482306238),(2292,8775778146021045),(2293,33071923887),(2294,3753903957592019516),(2295,33484294825),(2296,62489271),(2297,33612203678),(2299,32400841358),(2302,7047339142091398),(2303,8493540665006216),(2305,27025822361),(2306,501162027321578617839626),(2308,23376050819604),(2309,14246312750225),(2310,47270541),(2311,8918226896753796),(2312,16042699105430),(2313,15696548432533),(2315,2092665029426177044),(2317,17144220045977),(2318,32677927084),(2319,7047339143142025),(2320,3889065238356670319638),(2321,33619018399),(2322,6626642404384396),(2324,13286388870289),(2326,13286388872337),(2328,17211336000702),(2329,22967089928718),(2330,14038137640073),(2331,8460701361315983),(2333,529874654793837889986564),(2334,4261370867760654),(2335,4406369501080095),(2336,33483489967),(2337,4473986776815396382),(2338,49888915),(2339,39919647),(2340,12390725859353),(2341,14321487258247),(2343,1876493555806275613),(2345,4263160801694220),(2346,185125),(2348,14320673301134),(2349,32407396559),(2350,32407396041),(2351,15836132244655),(2352,16589230802089),(2353,7259957204163206),(2354,6837401410671753),(2355,16386702279870),(2356,65398985),(2359,4403268670215775896),(2361,17418430022844),(2362,8177090702156421),(2365,4473986776815134750),(2366,27417975433),(2367,1996002546301737705101),(2368,13357524263556),(2369,32003687614),(2370,4403688948722071564),(2371,5118802502559740948),(2372,2181857343817667615),(2373,33213237381),(2374,14592727393421),(2376,8775229331034760),(2378,7259957204163209),(2379,33327493240),(2380,8738255413470748),(2381,41492538),(2382,21244179484),(2384,17350626701343),(2385,14589757518877),(2386,6624298947344396),(2387,17005162877093),(2388,33213237383),(2389,8917408179119273),(2390,25953921709),(2391,6625946055496231),(2393,8601642183781028),(2394,7048439730082438),(2395,8736602387921949),(2396,8455127409114141),(2397,32265819813),(2398,31326309001),(2400,6836439740124292),(2401,33484819160),(2402,31328406153),(2403,34022468292),(2404,17349583161548),(2406,2021310365301481487),(2407,6839055379411601),(2408,2021521471400058893),(2409,10280714513697293),(2410,14321487269511),(2412,8775843361131652),(2415,24607800977),(2416,33484820633),(2417,8171103354380329),(2422,11565283687964),(2423,11565283687960),(2424,5921852599843869),(2425,17339898198056),(2427,6766965536346141),(2428,6766276462522896),(2429,6766965557329960),(2431,10351839440555529),(2434,20218434833935),(2435,7259959083211398),(2436,6489096157701104168),(2438,8458639374359177),(2439,8460701345586829),(2442,8738939655454749),(2444,4367733418490417319),(2445,17350644554798),(2448,16035036089990),(2449,12530342776457),(2450,4367733624648847527),(2451,12530342776463),(2452,8212348083182732),(2453,16448428265639),(2454,17338547058713),(2455,16513104887324),(2456,17343110479903),(2457,17343119423552),(2458,15691170269833),(2459,1958964517782580133918),(2461,16378768200327),(2462,16036109831814),(2464,26222869568),(2466,17063668118557),(2468,4204719950711295108),(2469,16448426692230),(2470,16448426692233),(2471,8877339877325853),(2473,16523738585260),(2474,28323853144596),(2475,31317904009),(2476,2182738330467457565),(2479,16036111405223),(2481,4476064309826630289),(2482,5922471102452356),(2483,10878116183064),(2484,17274131786894),(2485,14041896524423),(2486,16380782779533),(2489,65398937),(2490,34022451865),(2491,8670227178536601),(2492,33484804777),(2493,15967257449096),(2494,16930540702879),(2500,33471426201),(2504,3537448471198988335),(2505,29042241177),(2506,8918230654850180),(2507,66421421),(2511,32543704604),(2514,98991),(2515,65392793),(2517,50686637),(2519,2217814751798360351369),(2520,4402422312391178288),(2521,4330823359679242889),(2522,2217381560155772361868),(2524,33887979200),(2525,22962928652814),(2526,7613177330476177),(2527,17212275524798),(2528,33199056530),(2529,14252096430734),(2530,34021662367),(2531,5378642594998538279),(2532,6627193233942674),(2533,14868013200017),(2537,34021696175),(2538,13766481484425),(2540,15967122168456),(2541,6977933679333511),(2542,55390868),(2544,33074284182),(2546,17280996312233),(2547,11978433175173),(2549,5660817893910927901),(2550,4331843775197945998),(2551,7048441742037636),(2552,14250877465745),(2553,34020368066),(2554,50690231),(2557,8493755160682129),(2559,16383072345223),(2561,16860475116164),(2562,33886691532),(2563,62487735),(2566,65634999),(2567,5921439236297348),(2568,29175148210),(2569,33885900492),(2570,24203315844),(2571,6627123442307724),(2572,17006110003857),(2573,7614279934628007),(2574,32527967893),(2575,30780246152),(2576,6132957785692806),(2577,8918438029644436),(2578,24204364437),(2579,50157199),(2581,8742248280051849),(2582,66416287),(2584,28507738309),(2585,33619043025),(2588,6415535634980488),(2589,17074703664808),(2590,3898511325723962502),(2591,16451776092296),(2592,1996074603826924301460),(2593,8882980256251950),(2594,8918514539260591),(2595,14680278366460442),(2596,17074703682760),(2597,4476031122205385353),(2599,65658039),(2600,63270575),(2603,8918583526648990),(2604,14321211220616),(2606,1921962274406718053513),(2607,24333586565),(2609,20574184069),(2611,11633090435205),(2612,98999),(2613,14316374139532),(2614,33885900460),(2615,13769684058143),(2616,13214557434909),(2617,25809682490),(2618,8813030410382494),(2620,30793642197),(2621,15829951401615),(2622,27025814161),(2624,16589228957329),(2625,14114515919496),(2626,28507736708),(2630,188199),(2631,14940098106510),(2632,3500890259753341062),(2633,1765056935134679604873),(2634,14867740567176),(2635,13217241003549),(2637,8601580321473714),(2638,12390749988892),(2639,5118802021523403796),(2640,22968842886729),(2643,26751087758),(2644,1774153430327532486672),(2645,8531210907521730),(2646,8460357086827173),(2647,8918790503257282),(2649,7297272013985928),(2650,4494115953346693256),(2651,8883536446681104),(2652,17350657146944),(2653,8882980250484760),(2654,4494115953346694280),(2656,3393052018089203844),(2657,33619829423),(2658,8777846453816024),(2659,8742244651692110),(2660,8742242760060944),(2663,16593398635205),(2664,8777846451187913),(2665,16930540708999),(2666,19661703626254),(2667,33483477657),(2668,16662252603505),(2669,12531150970023),(2670,24204102276),(2672,13218340175924),(2674,16379843008138),(2677,33734351019),(2683,15828877659787),(2684,34022482639),(2685,3212407602299559465),(2686,14321203875973),(2687,4187375502147007121),(2689,28367202948),(2690,4113944548963070609),(2691,23399061135),(2692,16035841395332),(2694,26088914585),(2695,4492424075128156822),(2696,33470889625),(2697,98975),(2698,13766481745545),(2699,8178604277584548),(2700,8882975679771166),(2703,65395902),(2704,65399013),(2705,8531210906737346),(2707,17418032892098),(2708,2181821884297139231),(2709,2338007311237534287036),(2710,17419498778265),(2712,17143558689474),(2713,15832234676391),(2714,2300987368115119936166),(2716,93855),(2717,11056491107476509),(2718,5660923447027194394),(2719,50687663),(2720,17137238630041),(2721,3392558803611570697),(2722,4566420529758962876),(2724,13219820810903),(2725,2328764795595381860894),(2727,2328764795595381598750),(2729,4329871588737443358),(2730,2291725852774743704113),(2731,2291726488158248927281),(2732,21381067406),(2734,6768341562759232),(2735,33467740819),(2736,27022144150),(2737,17349581853388),(2738,7191376240384649),(2739,33484820681),(2741,171823),(2742,8918226897279620),(2743,11634164964492),(2746,3501173316352808070),(2749,1108825958292836601350),(2752,16797136160921),(2753,8879679303867432),(2756,1959109057245781201468),(2765,17410500939943),(2766,32260026934),(2770,3284965143146422310),(2772,14595962014357),(2775,16449638322343),(2776,8460704715463823),(2778,8775776530419879),(2779,3392699689545523247),(2781,17143558669465)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33306,get4 s33306 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33306 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2638df21d689222479a8a258882a2ed8b6a88496a520ae2422cb82828cb8ea1152c8da03b947a8e38dfe37698b63fa8fda85f882a152a7baa31a1be0f0883e117482b37f8dda23698b603b947a20a8c5a27288da8e3947a85f871e117482b3768dfe23698b603ba38e51ea17e272845e20a871d211dd4a2119e0520ac9ca1178fea3f688da03ba38e51ea17e3768dfe62d882a20f49cb23683c106cc0ee049836603b8cea283947a06c89ca0c1831e8854a0f03b8b3e4e1a6c603be72e0f08c5626488d603b966a1178a0e37f8dda62d8fea3f6858e20f8c77853870e31cdd6275f4a0f264845e31588d659a8a0e3168dfe873871d31ac58e1c3c70e1b34c67993a64609d470f1c1870e2224c5f02c89e6083a3e5316c6ea00e80269ca4c5726488d685f8c562638c5a007802201f828a09d8b2e3a7853a18e893208d4c5b26488d68594c5726488d69064c53007802e0724c2b740858a73a4bcb32b8f721164b577759eb61769e9d2c1dfaa17d9de1016c05a49749e726989e52bcd12a1ae4adb73c9faa2b1c0a67c24abb72b9dca0299d75160c7561609eb92addfa215f9fdd10ec9a22698b0602c40ef2838992235a72e59a882a26380ee27a88d610e845e0f04aaf3958d623a84a270588a252a1c4060fd963529aca6a7b59f8615f9fc529aca6a7d785967a64a6b16285827ac4a673118fba3bb8fed28bca2e7c2857e7c64a2f165858a7bf49e726889e602c49eb90689ea8594a2b00e80260724a2701d81c9283cfe226449df1799f09212c2be40b483f163857a1c7883e10b884a277483f1ce883d1b9cf5e1b98045175c5d654e4a0310183ee55946e71b98eb927ac07e09d49e72cb8b09278cb3e8974963a3e85f225889e23d5a2b9278d916a3e832a41087ea3688c92a0e86f6a31803a072858e212883e277c88a7b049631f687ce3aea6491d6cdf23f68fe223681221d6a9fe359a3761f38eba708495f2fda79645147a72fd914274ea95e410454b263891e17c445f23689be15288d69d287a65b0854659aaa2659080022578fa2235845ea4e495f5b096e62709671117c98e9d2966a3ed88da235a38e048875a8dda15e730845e15382d22faa18aab747a7a8988d61e982be1eccfe29b947a70fb88d6a89933e258981e52988d60fbaa261019556258981e236a74a5fb895e26f854a151966a6018e5a279981227789e27e487b21e99f0ea6d9f7d279ccea898810a98349e323583eea8989626078e5a6058e32236a74a5fb89be152854659aa4f626388fa27c89de6fe903a4849172479a9429f549df23583eea898962607898e3fe8fb6a1949d700c801e0c149c3acd91c526fe74a17c4997101955d0cdc2160cd496f96f96aa082a8cd259c4361a29eb1258c3eea8988d60af854a2368fb659aa74a6019412151866a40798229d38bf68e18f4e1c68d0e41a9f5a0009f5e1e894027bf446b11a97e2a31495f0fb819d256c9ae2a949570fb98190d2c9560d2834e73b4957732835678b4953159aa0e253c1760f3454b235854aa899809152c8d6152490f01fa6ae8568f91232c58678e9e461c39e3d231c8c678b9f961c99f75231c8c678d870a7e048c71cf870e78a48b7379a0768768eb922acdfe071488b75c85867aa487721b871d10ec71e10ea0ed21ac86a6e6487373da42213641bb00e802606e486f0089e9521adbb210b88631c39b95213cd5e74e484b1ce873e7819d4a82188471619e01210c74e78f857e78b483f1cd9e46166857e755995278d483b151866a78948372fda1f120ac6ee1ba8c9a00e8571209e55a1e4480724999d11f7cf4eab3436f0db831e9e447831f78d261e047ef2758a610cecf660ce87ee1ede34643d83d91ebd90e34e98fd1e0c4ba12f8f66a69476b1e0876a513479f0fe97c10ccc332738479707ba5e51e4cf4e03390011e0c3ee0fe941d1dbc322a87a2ed07bc76e4cc9636101954a40490162a197ba2fda26a9d392423af9e7a5e981ee3b991765ed91fe0b38b7d07bc76e58d840e5ec97ae3ea97aa07b97a51dbc3ba1db90125c6476f1e0876d1e3c8d229e47830fb87811e2ea7a45b92a63f547831e0967a264878a40596891e2c87a976878a4bd92411e2c90e0e28faa59c86c60fd886e544917e42ea9aa4bd8f4e033aa824df96811e0c3ee0ff967d1dbdae659d476b0fe840a58d475f2ca8e791d6c1220a4aa091c6c6ee31b8eb241046db84c86c11b5d38e1fa45ff558841617f46d30bf933a1e246cf1b386d27f087067b046d31ce870e7ab46cf7f49eb21c89fb51b0cbee3d3a2cd1ace37a3e445ff558841a97c45ef05b822916cd74a1069531164cc7e9a944ffa37985913dcee23ae44f33338a2e2f78d962f989e9123cd0e3fe8ff6333848e0f280c69f3816a30f8aae7a9a591123ccce28b8bde3658be627aa8629f383c62ab442b2f780c70319d050fac3ea67b902268143eb407902667c43e33128ad10f4cbee29743a3a21901a4099a090cfc0b292f8e790b6ccde16f82d9) (ReplayFast.packedGroup 6 0x3d4c1229bd4aa33d48aa13d7ccdea8b4f37704a8367c546d70c88bf69de86d60e3a4153cbcf565394ed300b84c50c9c32604083752dacc4a86a49f72f79cf6a9946d70c88bf63d589f6841946a8a78b6a0a986d524dc93684443f33e583f23e747b70c8a0f60f3838e8848275036c32a24f8ed20f687b608380b20364eef0fb98a53b7c9ae61d4d7b3128fb63828fee379a88aa93467f19faaa91a9cc7e35eaa2d19fc67e1a994b93b6c56e008847117bc0b617b4ed33d9893e9be433725091ce92280b20cd4ec77308dea5e74ec3779a1c67d8465b25086593aad00a4018bda9b446572508655116ccb2116494f823931e253495f0f1895d3a1c0320c7999539ae7124904e5739592426678a7d395d956490455b269855935ccf923578d7279ea1d21b748af24fa34622b8e5a02c4dcf4f8a02d35fcc9228b4d6339d80b284f4d3b874a385341c482ad29e1d085c9420854c2f30b83cd2b9c1ee5f041df0778ae533fc20e89183cd31dcbee3e34b8f2eea26928bcc9a39e4a0f00784520449699258c20e4a8495f313a32d247d02640698a9129c40e6b140db9e58bba8e381220caa0f604682e237284a601187ce07f80d91f6c42628345d71339ee9109c962109aa265964427257842603b891d109c9625e185d6257932210987da5cd838a407978a59a898e9d2a38a9b999be5c788fa5b58ee280b831642d9779257c91e25897362588b8e31d85d62fd91422578a2d31dc9625e28962404978d2e3c9625e390165e14963a8989612a8cf4a5f9476f9c4876d258caa2258a5462e39389317cb2e9fd4b8f31785d62a8a74a667a8d20fb98325fd8c762fda9ae490ab6a07b981a1c6a9f52a8ea262a8410f043a8bd2a8e5462e38d7e9d284261f683ee5fd966a60c85a69cb97dd169c192226854619a85a6442910e45b91da2a88d5133ecf4e8f54ce33d38cbf9618b89280e7da2d245d7a898a021754c573068c323fb4c03033a819109ca921094ab724c876d272c66a1519f591e2cfaa1e2495704997d9110c4429df4887a75a385109c7da1098886255978627290265d449cb2ad89ca5c789565e1932240790165e2978eaa08e169baa38a5b596b25be871a41a8ce12add53a175aa2631549cb2729752a9c8cfd272c9565e1966a405978d255c9565d4901a37f978d255cdfe5e389562ad8dce2724ab737f978e272895628bd71e4c8aa829b9a74ea6b92425b58c6e9af9686a7d96f9255cdfe5e385d625589cb4049789255d32224c88ad221c7da30a895622189c927de71280a49cb10393c628b8e5628348872218c2a33e89561f6840e4f1893e3419389085e48a08583d9221ccfa2558c2a10987da22189f6103a92e34e920628b8a0e3128fb68e2a2fe9ba906a35889ca23885461b18fee31b9f7927dc8862558ab61f6431b3008fb248a831a27d920d2adce1628b4887109895633e8c2a1f68e6a0e18d3a37f888623b83c22ad93ea2fd9352a6b8cbeada901a6419a02add8482151906a7c24e6b38187d932fcab6a6b93ea6b299ea63b92423ea83b232f4cfb2558cf9395cbf68e2a38289a8d0e3b8a075393cc1e30c8ad138dc02215d4cfb10383ee6194c7b24285467d949571f6842630a8c7a255aa260fb989a407989d255cc7aa888cfa2558d7f0fb8d7d37bc1269d74957a88a6e69d2a6ea385a38a31b83c241aa74a0fb89565fd989a60c8ce3151866a1b19f5931ecc7a0c8a1d62f48b1e02caa1931ecce22588c79338ea2237b83ee3384cfb2fda72633e4def37f899238188f1373e28a3628bf64509145368c07604d4d7f62690166284ccf24f84428a1488722888866b24a0f3338a0d358d9ea40999fd30aca0230a4d53242a7d534ec40e6964a03a898a01109c4265cd4cff0ff96592c3c0ce8e144271098cfe2c34d0b0c89d0aaba4d072ce8dca043a9f933fc3ee61293aea864cfb2498bf68f48791339cddea914ce34d59241333d0224099ae932fda2e4069a45320cb1602c4c7b0fb8c7762890126274c5f0fb98a12e3c3ee62641ab06a8b8d1accf4ea8f900239c8e6a3f086b1316c4821979f1d315c41a5d44c2b101953a10396152c3c40e69e4ab72ad901a4049ac52addaf24089ac928bdaee40690166b044271099735283dac24079ac5272da3e4099a2d258c0ee4e2491f0fe92c51f6c7da61f83ee5da47dba8987da6a946b384e86b122be2da1e4486f048a3711f6c40e5da47af1eb99111f5c7d61f6938d20fc0fa20f46ab75685ca4d9414b22b814903ec0fa5c18886687455f1aa855e54a483f6869a3a22896ed20ac406582475b0a180760a04167995816687d4757396820e2cb8b0e87d8c36a53459728aa519162ca2e13384d630a4583160858a165859a773458b7699fe9160def27b0859e75c454b781874a7b041b31d581b21628ab506cc5827ba40ef2648dfe23683c215288da03b947a37698b606c993a21b9b2615ca84a117858e31d80ee51e854a236a84a37698b606c8fda64e886e6c9845e3fa8c5e)) (q (ReplayFast.packedGroup 6 0x34a8ed215955cf4f995cb3e78bee05055bf40598d556dd01ea5b55ab407901668354bb40794b9568df467e88602813559f13599367cb44d756784d6aa19ed5567dcd21349d15564ca8296a558f470a521552e056685461373c954a74b4507184850680884d27bb5587814925a77e55575559d2d560dd467769dfa55e9dd5142c7061cd9e4d141e55e18445031409eee734851a7b5450314285021419d29142e0221429d15090c2420959cbd12ec4ba12d8c7e0078471450ddca75d8602761449701f849602fa5b2450557f6349012635444b3d3a3863e491c234c844955eccf632d8d4a92aa5a5559c9168e1430b0c291c22c58b454cfc4b612e802e8465007a758ffd183c60e401803a4cf556345084c5281ca061318c3234a8ffd555dcf24969cbd552c602737460b552860a7d385fa7ea554b7e6a03a1809f3d4eccbf217f500b015a80e4028bbea0d4b279ea8b2694a46137d29e861419f2d182c6121829f0946ecb1646e8b45183d3b240143730dc9f4e7c2860e776437355283721809dfd552dfaa1859de154ec6320ae546b173862a7c6a55e51a54e75a496e2120972952bc41a55154a359f901a5a4549b399a02e520cfe64c8546b02baaf5513e55eabd523f48fa23a4d2541f76794170909de5504c27214d540340797594fad68e408967d4f1d0165d753bf39d80b218ca3cd4eed79640697554ebc02e008813d4c0cee674440134d580114a8d2a24089301461c12e17f491f247986934fcd0e3478f9d19ccd3e461869e19c94e934fd48e34f98f1463c07e4638f9284ea805463c07ea84918e295a13a89a46830e893ae40986761a094854ebd33219c93a14e9dfa21749f454e8cff253a538f409a9714e2d3be3e453873d3a0d94e0d60e40696254deddbe0919df148fd1368a2934948ed23e98d523348e92314ddd9c24de537377184e675d49df2779de21749dd9277c5da277536772f85da73c53570969dc1093c24e749534b14c8d26a8b53437a19dd67bb8bca7bc533f3ad86f944dd13614f523f4cf866e48f533f48c86724bf533b01fa6c94ccd8f2406990d4c8d3ca40693f14c1e972408901a6bd530340697994bfd23e63e901263d449334084914bec1ee5a452f75b890125b752f3408968d12acfc6874a4ce12a84a225140f752e901252f404f01380f54b8ddca17a9d754b7c93aa0352db2ee8bbe4b3cd328f1400b0029b354aad756408979117dc5f67d385e677f52a35d690125d7528b05b862e03152877d49f422dc9e214a0c25a74b527f6819012682527b3e4a3863d38fc24ee526f04e81422fd926d49ddad66b29a9e6afa4a66ac451714584e27d2525f1379d15143c50e7cb52475419012540523f408901a64446af73c9d2e73785d21ab911e44590e283aa78d48ed01a408950948cd4f240494ed48be0267e1925a77b522b48a9d2a143a02148ac5161449d15487c2625f24b075e883fa51f45df2c185de1769dfd483c2727f745f717a85f677651fb3ff91ef34a84c5320c9a2320424f0939df5476cbf666a8f4e9bb519302d919146aca5246a51b318f833d052ca2a05251af026957684351ab3a6918d468ce9e4dc512701d82729a450c344990c2108519309b8139001c152001518f343852a6575187252866e1a7517754685465454eab5b391765cb4dd35d297465d3994e42549072508e5e3aa490301da81d23fc90624096ca23f96c5241d72e5b3890a5c3490324089065c24917374891545dc5464814edf6218ede627516b370891a52b8575459c5da94451632fd8ce132fcf4e1a88cbd456c99248651531de87762e7514799b985d44dc0768d8513315e845e23c50a3099852d318cc6242842a70a9a51944bda2626b9a211d4da9626b9aa9061c40e0618192537443310c87511dbc9221db512b76c9fc61669ed5448dcb209f511b11385351b4c44e23786d1115c4561a950772a08b229259075390cdb202a8d021808493124a91a390510f42d815a832852d442ce9a3ff510735189ae927510326889a602ca7c20838b163fe83d943fd99e41b49d327493828e950fb12087bd439c1b65dd47ef04587ed34fc67a63346d31b4a84532ee8ba0a14c634758aa519fc67eaab4c273098cb92a2cd3eaa7406f01b8c61052c43a2a240fb05280f90cec93e0ce50d725292fd434c0ee48f50cf1d8a14d13dcf4a13d50b709993a1425c4265d450933948e4a39680b2329508f8e28e4a394a9f202c9d39422ca92ac44eff3bfaa89371ccc6a6c4cbb3068dc5318ccba3184233055823134fcf6eaa547af34f87ad421c3225ab508325082b941fc60e9dd507b1728de215d507706a827d0dac32283d836941cd79ea19506f0c895a9419c9a22698c810aec2ba82c505b89a903b3d3903a3c38ee68498b0d413ce9e0a2504702c8b2e10e503b2f98f06a624b9b3c3a2462e6502b84ea3952e6cf0e0bc8b9a553949a95e8f913fcd02640695053f3e1ca3584fb32c280b13e8cbe63bfa2693e6e1523874f7b308a1dd) (ReplayFast.packedGroup 6 0x15e823a39f85ce08081f63a9826e3a88aae04f831e0b8927e1ad925e44584de83a9f4e7c2800675d4ea706285ea4bf8a0a13b4bd701c85ea06292fe62e8cde0f0847201f92a21038a0a3a8a2ae2ce81925774a0b62e904d062c5ea4bf98ba48c8a0a38192a210395de0629d9e4dc8e9e7704a0b33783c211c868601f9f1a053860b3a79fdd17acdda380a54e73042d7180914216185e9029dd9e0299d75098c26272b428f022aad901cc2d60d480720a38a0a2648609282cd8a5048ea1194c2723a8428f264828d17adf0a17a9fa90a3c0720d482d60a3860b42886a90a3c0720d482d641180c209a82660a481bf3a896fa4118de233040c32778652529a63501cc99201ca3863f08dba8e280c20d482d61aa81be2b0828d06fcf4e33891622e28bee90f829101cc0c20d481be19380722ac8ac22f589de182815a24c8a092f5c3522b0843a46a9cc23798e0a5e7407306f864e030835201c91aa277860a0568932412407306f864e0d4aa2601c815a9f382223b181c101cc1be19380c20b589de089824a14c84ca01c422752e94b506fc0c201583521aa9306056a2a23ed9cc22f481be3798e0a40d97d695483c608941bf03083521aa82d606fa4fa14d41bf33180c24c19cc20d486aa05681c637aa51606f4a47a248bd22efa4fd266d79e4b340c326480c11f8df627f98e42740464f24b864d030c3520b5899a362a386a6b8ea214d8ac201d8a46030a33a92ea529030cc323d380564198bd60308bee1f840c304d8b460308b1536fd4b240694bd291c076194935299d815a8cea4ba089499b2668a4637f8e0698d923265e8601291c99a0d482d6291a636277a4fa14d8e9e568499b26682d5330d79e4b84a473809cc26b6a2bd266c352194852e93e8e06443407395e91a201c428f10e90bd055cb1a0d440732919f467ba9fa28139df680fa01e3408db298280ae055899a01c8cc2437903e48990321bf87063a9828e1bda00d280ea3e5a741cf2808dbe3068c3207355033b88ba936fce2236f8a0148ed4ea408950134ce0760714bd73d38bc22f5a58634ca1d115fcac232f40036e79c1a15f80012c1c9322c142d726482d5449ccd6a904f8763395be407a38a634466f74eaa550b5c2d619b8ed28e2933119bc3520b5959e19e866d1aac9de19496c919ec0b699d89de5b2466f141959e4498589134c4d27c642d70b5866e1aa867a4118f86ac192fe277a38609a8fc279e8ea13e1c2d619b86aa19e90463768df248e467b5c4ab0627786025688b261848f8619e971b40694955c4cdfe3768e0237c9ada48ee38a1e7d79e524466f0b5959e1418e9e10e879e48e97122778602099866eaae523b1418e9e10e94a51e7c5063a7843a0b5879e5c48602a989239180df1a7d886027f95713a98a6351e7c5063a7843a5678dfe3768e020f09d5a01da6d604ea9563d69cc10b5c6520b586aa1e7904609a8ea25c2aa624bf570b38096fb06c83c11e7c2d619396fa250a5f6406879e52556fb0b586aa2c6cdfe175ce0207144d7357884e8c942d7193865256784d6a4982660b5458b7f785d67d144d713585ca5678652381a4f9135c65219383c275684d605680b69ea80760708b1a2508225135c4d61629e853b1ce0e3b156d774ea3255b2c3ea8e283a15b1d01653c456715990055b0cd1a67156b70fb98693b0c05e8f8a1a1177c5de3b0522b3468d2a4f9a6f244d451b48a9fe27f1851a74049f79918501006c9f60069c19016dd027799fc67f69fe23df80594d9d366740424f0939fdd5acc24a48c549f346a6429af80d60348cc652756af8a295c952acd26a7b94a93dac07e02f933a3da81395aae5b23e756a33d9ab35143c50e20d569f8a893055a5e28a4f984c55a1ea6248c568310294ed515c93251556730338ffd4b8e7ca3ff52d730f8176823424b09297cd271c9de58940a74b889c672b80a6772445b7719d469528459124c40e1019409095c25674040ab02a8491487ce5e98d45e71799df5092d21e0929de5469ca1a46992d558cc3ee51b52ab4aa840e6b3562f185aaf558ad4b21039425589d6da10399ed581d44210394e9038c5e685180e1277c9deadb560301fa80557fca7a4bf55fb24c8795095c25676755ab24caa3d524dcc24bf536f52490125254f87098948528ed8da7ba450f3e18f8a14344d31349eb5143ca3a49b44eb13a850d053c14e13984e274a527f49f9e41143df1a1439cdd49fc3a6767525f76c9c5290883620e99e5913ad25e74084ea7f1525f138925d134c4d21339fc5013c0aa01342430909d460929cad46ad5aa49f4cd33f9936d0dcccd28428da618283722c6893208b519301f91aa2948b4e04e91929ff55f32f98bee83c491f0fb891d57bc3ce48655eb103953d4f1d0264f155e359f90265a255df6ac90126ab538701f938649b55db103840a52c53eb63c840e5a2538f25094654ccd3ea10398f240798f53b4ced24cc53074e39305575c40a0fb9455574c9065194ed3409901663e4567))) (q (q (ReplayFast.packedGroup 6 0x2085ae3378dc239f86ae18ba0ee38a9066008816211c860a3a8a99e2ce844a13292320978255020c00605b8a02a13816e0018dc2419808202b93068e18fc242f40af13290663709cc23b18f5a3d8979e0f0a0760a48cc63358a2602b9d6d020d06605b80560018dc21ae8ed24c18506ab1959e3d3a386331a19235a8c1e30ca1d216d8d162c5808203385625b285f613445634198562196921aaafa211020d26e0208b4e2b446bb05ba38a162d236141933105bc006162816e18b8dfa83b458b162800637090661ae40af02b8f7216046bb14c860b3318cc1162c60a37e800618b90661ab858aa9892da8e0462f1ab86869dc956618baa3d1a1e84e941458b4bf85063a78589182c0061ab8dc20f0a0ee00f816205b860a1a192fe3dbaa6202b99411a1c5063a78281182d0660f080061ab8dc215c99521828f6ea9885063a880ae38a8b32a8a82425c69485182d2fe48c85061a186091abd4a6380a2a200f89a6320862e863464f048921902bdd6e0308caa3358582193859a7c69fe677980ae58b459b1669341116c64e16042634498e1d095dd9e75d845a76f418b095818a09846ab00ba3f919ec5067c69eb655e9fe1097c25e505464f7679d762f29d45184c24677d44eb25ea1e9119c162881421f6e79c1a1669b35072dfde4d59d25062c25e09540c306280c101ccf4a334a1d9001c992001807233781ca087807e11986aa19e80563d3a3862e28c1e30c8c3a3e685c2180852a64984ea09b843a2b48d6a9629a5e04f46033d3851617ac44e49e451701f96a913ae38601f852a04e919210e9945119c07208780061199046a988449119e38630c8f4e015807e4e1852aa6b844a1f7a33a3204373170815a8cd42d701f8cde11ca5b22a88f9d096cd8a3618139087c072072821e33780068e18c1e0158c3a3e68dba096814e3b4844e033425b3f0825a35b94828de425b13a8ed1087c1ca0018072087814e14e94a2103936a112421f00180723378e9e357843a34e41cb8e28005054ccde38084728eca165053c14e0549f19029ce028a0a17d013e282906400726481ca0298072013807e0018cde1aa9306080826609b8fb673083c211ca16610ea89e3d68f620b584ca04a957681d821e062897a6aa9a964229ac1072c99201c804e01f80061aa93068a89cc23d68f6207282020f082d64e396c9087df1a7d89fe67f89fc636c8e8208797227fa87a284d9fb9080d3067308f623d68cde37a8ec607dcfe630393c9072c5c205681c22b0843a81d40c37f98e827f840a7013800601c852a62e99c6369a856292923681f8e4e69a400b0029c19013c07201381f6054818a072823a080894a09680c2029425b14e98b9080c04e07d8152001853a4cc41cb013853a072864e01381f6054800601c98ba2638f868b789320dc41cb01381f6062815200180721aa828e48e8202119825a1849cf20729d290a3c08a170993d07ddf1a7d89fe67409fe20538e82390418b3a28e8e81440a7054818a0294153053828d013c99201c800607d8152013823a1aa93064cc8fb681f9cb6145826a2ca80b225e8ec60f080c30308e8a7ea8586772415313299c63699236323a826a41a191013c1f608e800601c8cde7c69f627f9860274085ea76781521ab84ca4e5a5fe15e90ea418804e284a8923238d12730a1911abe87648da5064c1892e46a45eb07d80067f7826a26486a9137d5b649141f726481f50dcc9de0b582223b183c107dc4de01c8372132800633793063ed9cc281f8f5a07d85ea3a28fe67d39faa772a0261198dae1748152161897290245eb48e82020969cf2745858625c86ad145dcc23d68bd22ef8fb610e8a5e3b1a07646b41f77c69f627f9860274081f6340a5fe36c8fe643b9fde379919a2d28ad639144df2648072170808a001993e1aa44674a09dc90dcc00601c8cdea1d9236941930669a892e0dc91a90b7ddca761925a751428f1459cdd072c15216182dd062c6be1ab911e438818a7d39faa81485d2467418b9688ac5030c2d61ae911e4388aba1618ad9004c0127f74007264800502ac5c222a400739f8072337800613280c2062904607294a60a38ea209b8b3a02a844e378979e59c40ab08081f60f08e2a0b5858636b80a90a3c4ca39f8cde14a8cc207d8dae37883c20b5820216180ab7c29faa02a9cf1080ddca75d9d863909cad072c072337818a41180c2001808a170826a0568ea23308dde07241f71f89f19062c0c20018072337818a07da77248c82023a8828e0f082d698d9082519428f3378e06378979e2668ffe2bda1d227f8b45087df1a7f99fe2340846673342031328e7e14a8e9e00487e27d141f701c8006030818a3809cc20f0a2be0b580b22ff821e29f418b337808a170828e056a7720708dde2b08cc23a840c341980c1001c07217aa772030818a001a63607d826e56841f701c85ea001a63618092fe06286122828515001c07217a8cde62e92fe9dc80c20628bd6378979e3ff92a210380ce118a1d2) (ReplayFast.packedGroup 6 0x14da4fa119c99227142ab0018db60f88e7a00282aa2648fb60a481061198b0215b83ea8968ad915bcd9214b80768ce9c72476446700283e289682aa0018db62648fb60a4810602089de0fa8f4e364852eab29d3a41043e30aa800636d89923ed800a0a483e214da4fa002853611989924e38649119c5b611943e300182aa36d89923ed800a0a48106660857a16d83e2191a2e229190010f8c4ca19289420f88d9227a918609343e38d59f4680f9eea77d90c27e842ab0018db62648fb6002829204182aa0f8865a14d82662b496250f8c00636d82aa39e800a89689923ed8292041998206b83e242889dd0f8c3ea589a2d28cfa58e40999e2677a3da67a42ab0018db62648fb600282922bd800604189928bfa2e2191829b19382850a4ccde90680123128fee3c58f023bc81f5041c00a0018db62b080120418d0e39ba61a14d41070028ac2264800636d81062d2a46e2d48e7689689de0fa8bfe3d386a2364a58687841070018db60028ac2004827214b4013a56a419002c992001810600280120d48292343865a4c783e10a4c0120d480064c7800636d829239e800a0418992020859a0aa89e9004c00a0418292264800636d801239e8d0e19683e24c782990f8c59a5814013337800a3ed800636d8e6e0048c4a3858a823fb86e60f840130028292264a576004825f2b683e9004e5760018e6e00281060a489920978b022bf8012002865a264829295d829b2b69625004c00636d89920a481060028cde95d825e8b88f4ea568fca364852a01a848e20c80123bf9d3a4b190424fe82fe174425f16689de4fe400b04182923ed89920018db600283522438b4a91b8b5239b8aee15b89ea09091a20978fee0a69169097c9ea3f7825e767a50a19f456f8b88d922a88fde0a68ac5002c1060a48fb6264800636d8cde15ba3663128aaa29280b239e8b4e5e78d0e400800a1f783ea27a89de65e822e70683c630f4a4b001899236d8afa15a89de0fa8bfe54092bd15bc1060a489920018db638585ae2d2a46e2d48e6e27783ea2ff8d9274e8aa1041c00615b81062bd456f15b829226481060fa8fb60018a4a2c4a0d22b64b1316b8ad9292c27e277811204aa57616ba9ba3128dd655da3911b9c99a2678f1515bc2920018db61b98e7a343856e243a76614d456f3ed800636d82921b98e7a3479002343899204183ea00289de09b8539002cfb636da57616b8c4a2aa856e3fb8ac60088b12002a1591b9c29226481060fa800639b8b222be8b2a277a89295d8531164ce0e07da071087cca207d410708e8292132800636d8f6e08781060d486e639e8d0e196890e4c78591243c3523858569164ccee164857a7f795828509f451b9c1060d4821e0018db639b931e02082ab74e8c56081cb8e2c2410708782923ed800636d820639e8d0e0a081063128e163fb8f0293aa165041cdb639e8d0e8b88fb60a281068e08f922ed8fde8cba0aa0f18235081ccde0878292264800636d8e6e0aa81fa3128b6a26796d507ec1fa08382068b48e6e337a2e23ed8fca36da36683e845220c9d3a4af86e625148333288fe64f8994a8f693dd0aac08209f9d3a14a8f91087c2923ed800636d82aa0d4883239e8d0e14d812a2d08c4a3858aaa4b5821e0f048330aa8292264800639b8aee2be8276048835200185328b880162b18c223f7a24657b42ab0a48fb60018db60aa80b239e8c923438aba3128e163fb8f0224342ab3378f4e264800636d8e6e2c8a2d22bea95a95da36683e89de114a58e2ff9d3a1ae962640999de67399e267a96ce26b82ce20c9e690a4c9920018e7639c82aa0a489ea2cc8b4a292859a1918a252ccce7239d8db6382833e3858e7602c864618c82420d4807e35ea16527ad23a407a9910a4c00639d80b239c8fb636d829227a90022898f5a0d486360cfa0723318cd60f0865a05849eb19182810a4c00639c8e7636d89ea0d486320cf8e0a9d9829127ac00639d80b239c8cde28986462cca36635e89e92ccce169da42ab0018e7602c8e723ed899236da2fe3d3a2e2191863224e83523378d625b59d3a2d9950213d8c4a11386ea0aa8b320a094652cccb4228c86792c5cdb6343819a39e8b020f441bb06e83952bdc53214b8d0ea2545e71799f452b6d3a67f7490f243a9792b4c9de8968281174e7624a185d27e79e322dc9fad2b1cff64b54abb1f78b412abd1263864aa33d38c75292c35218d8599289cdb6337833d282c2aa1ba49ff0138531269d0d61059195266e10e0f8a36522acf162ea47e38129d26286a03d1aecfbe3aea07119ec0b22d0a1da31d465b7f78e8e812461330696d501cc0723e38ee23349d39182deee108a04117ddd6a1089dbd166ddc21849fdd158c5c214c447719e9d9d116c506053807e11d416375b9d5a1418162160859a3dc8cae51a9de5112c0ee07142577e98586771416f3a48531058c5061169d6d02bcbe63b98f8d020c9a22698fb1001c992015800602085ae02ba57666e8c4a3eda08502bc006)) (q (ReplayFast.packedGroup 6 0x39e8afa5268a8232881168f340c71668a52090407301c808f26480524c18f4e0008ed20018db6141814e66e851600d80b627783a239c918d01cc006000819a36d8052ab18b362648452343930601c8e7a27e896233183ca2cd828901ccd0e3318db639d82924ef80b209f918e0d44053000899201498ba162800201498ba264800601c80c61418262023a61e19686727f740c701c899200080528b88f4e0018db6343819a2fb817239e83d205680c601aa2b10f4e25a62e808e277869e134417326480728bf946501cc992000805262e80721418262023826a05c4263264800201498ba1418fb60018db639d8e7202c9d3a3fb8aa22b38b4205cc65a4fa408f89689de633902663140732648002014a2e23ed8006331807205c82661918b1627b808e09841730018992000805201c80820668d0e3318db605c8e7a184a78505cc0520018d0e331800262e89928bf817256783cb37b921901cd8ba09c8072567a2fe05c42637a995b905cd5e2058c40e97b41070208e7a8789d3a041413b30895ed01ccdb6343875e06640533ed8002264800636d805201c92364cc85060538cde01f845a11c957638585ae02681620a4a46e02da81e04e8bf2ad88a59058c9ea16689de2d28e760fa4073014800226480068b8816201c817291b83e20a48f4e3db857a045865a19c847609880b61454263072814e52341170a48f4e36d8d0e066806a39e8bee2c0a2b212383d24a283ca0d4990a46340730018002058a2e23d3805201c8c7e3378cd696183523158bba1a88632827407300180020588052264811601c859a097c65a58140733d380020018db62d286a239b80723e38f02116411700180023d380522648db6343819a045808274e8c56519a78a8ca8e79045c00600081628d980522648b4a4688e7609093fa27785ae56795e21039485014c0022648006014811648d9332141814e337807e11c85ae098829209741170008006058826204583e3834a3663378351045c052001899200081620988292045865a3d38f6e15e83e202d8516141847625e98f10f8c0520a241178b88db6343819a6608e7a2fb820e0a281160f8931ea6043e34778945098c282014c002264800601492364cc85060538cde01f826e11c8e1616b89de0fa8e7619289422d081264864053000800636d816201482922be8e7a10a8b41058cfb636d8c4a3828e163fb8f0285f83520f8890d014c0068b881628d98cde0148351058c00600081622ae8006000816236d8e0e0988e6e2ca82761198e0e8b880020018db616b850601c8bf64eb99a1119c0020018db60d489de2ff918d098ce763588ee219e41639948199000c002264930605884660018db61588261119c0022649306058846615f800636d8cc634399ae16d852a14d8ada0e8456f4f193b914dce76191833d14accc6264930602089de8f3938e0e84467058899200093060018db611981b609844672ab9305114cdb6ab181b666b429b4e88ff25b1416305880060a682ab4c783510a6c006000899205882920e8829a66e8ad90a4ce760a4429b058899200093060018db62be80b20a48e7a31f8c923438e1ea9a93890a4ce7219186362898351058c99200093063d3800636d82920a683c266b8e1e8c4865a31f8cde96183520588bba375a09d0a6c29226480020a683a21799fdd0a6c0060008292264859a0aa93a219680823319306364806a3438dc63d38e760a693be4208352a0b84524c085fe2fd83663a183050aac2920a0429b331852a4ef83510a4c99200093060018db6098829200089924c18cbe2aa8abe3d3800636d8e120a683a227782aa0f18b4e39e842b2fb8d3d0f1ce6e52642ab2d98fc22b190010a6c29200089924c18f4e0018e760f8864a2d3894290d85fd0a4c99200093060018db6098899200093060018db609d81220a48e122af8b222aa80b20a683a239e89de324aa6a48687922b18bce253429b0489082486429309d812a26480024c1800636d8e1aa028ce22d08c8a337aa6a2ed8be639d8aee0d480ce31392d508cdf468129df67e88cf608c42073858b526b88aa22678ee281c4107315a91d002cc1a3f78205000c992001800a0008d0e39b8e728968106277853a06ec26694a410727f83e9000c1060028fb6264800636d82920aa8e1606ea25a000865a14d90b611940030aa8c4a0028fb638583c20018db6264829206ea25a000815e40d810639e8fee0a68b02428842aa2483ea27a997a7c69f6217e9fd63fe80c60f193b28ac442b3d3a2e23e284290a6c00636d8e7a3128e0a020a0925b5a89106ec2aa385800636d89923ed800a0a481ba14d90b6002800636d89923ed829206e85360aa8e0a0f8864a250864e4e341bb00282aa3ed8e160018db6264829206e86468b88af644341bb0aa8c4a0028fb638583c20018db6264829238283e2000815e40d864a25081ba26481060a6a4b2a2443e339d80b254e429b8bf82990aac00636d89923ed800a0a481060f8a25a0aa865a) (ReplayFast.packedGroup 6 0x4c08e00480020688172149865105cc1a205c808e00489e606c8ea214f8b3a33781f2370a25a82f8e2907cc00200489e6023817206881b214f8ea22ce808a26481f233785de529a63619584aa3ffa37648641f33378152075ce2a32380e106cc0123a78285068c1720f0808e004800226481a214785267568ea23708b3a13a81b238a8c8633591265fa81d667086a5075c49a188860e959871268d41b30f086ae75641a3004808e05c83c239f84ca08e827e8ff8e9e2cf853e83e8cde05b8dc21ab8e2905bc05a177825605b81b23df89722bc8cb23558d4a2868cf274b416f05b9dbd05cc08e00489e639f84ca08e800215e8e0237e8de23818172147852604a81226668ea209c835226484ea07584425e788ce3ff8fa687484aa15d8cee83d80ce2f0830e1bfa2a698d92a257781a220a806226c81f244786be7059d9e7f89eb67f18a96285839a45787aa48841f343290da17d860a9698d4a3df9ed5075cdfa188a505018ddbe7b9a0420189fd905cc0123788dfa02389e600081721708cc214f4173381857a39f84ca08e827e3a78b3e14fa0fa16b805a05c897206ce02676ca5a27e1417339f84ca08e835209f85222cfa0fa01686be4479116436905e83a82de555814e05b8cb2286a61208f9dfd05be0469689f9d053d5867e9408f0048e92023853e0488e5e4d28f42456413b77e85da7e94063018a475023c0120008e961478285004c08e0049066000813a2648a024c183a28e1912603885de36e8d1a4f999ba23385763e4927a1e1802200e8f0e0be413b12880e229e9305038d12634e408f0049066000a38a3ed9cc23b1a89e34a899202380b70fa84c6177802e863408f26480020049cc28a88622195921a048a375004c0020048d2636d808e4c191269648e1e06d80aa39e8b222a0827e2c2852647040ab3498e7646c408f3498db6260863e2498e7a0b4803200d80be41d8e1aab18f5d004cdb60008d2626480e23ed80aa01480124dd8e0e16b85925e78b66400813a3f79169014cc8a08740133ed8db60148e0e004a461014c0aa36d800234989920388e7a3ed83c2014835229a808e3128ab22b0a0923fba5aa81e84c63d0864d023e3666608cd614fa05609c865a4aa40533498db6337851e023a966388401326480e202a83ea36d8002349823a15e8e161648a66014801227ba72204e80a23d0921a048a40681e40a32d58d2613282d24d280a202fa89228480b504ecdb63498e7a315a1ca9e187cea249349014c0520d441174aa90221d49ac102ac99203880023498db68b89126045937623380aa00f8575045d12636d800234989920388e7a8b48fca0458ca226780822ff8fe62c8a722373994a26b93dd045d12636d800234989923d38fb68579d3a5b5904204e40e30008d2636d849a39d862a18f833e289a2e23218e0e3358e0a0d483c228a86fa331a5568e6954a29a40b7676936502ae1da74e86b9023ccde90688aa32940732ee8bd296140531478275001dd3a3e4400300180023978e5a01c805202a808e37e8df65af408f00180023968e5e01480aa06e8e963a48072931815a007a41e05c822e023850689692ee3948db6874979e911823102ac0060008e920238506397805289680723968e9639f89de02a947e6329fde77da04a7ba81b27d181d632d80e2408944d02ac002001816e023c0060008e5e014a25a01c8e964bb8e523968db662ea41a02a817240a81ba2778992487405301c80060008e5a397808e02d835217b800600080b60d48e96166805102dc0020018e964bb8cde11080b63978072396822e24c931e13a8ada031d5da5b340b700180023a5859a01c8e5e36d899202d962a15a89dd023c0020018e96072808e0d4931e014c0060008e5e3a58e920149069023c0060008e9607280724bb8e5a3978cde110808e4c7822e24c8ada58a408f33780060008e920538e9607280723978db6023947e27785ae3b640b738085ae2778dbd023c00605c800101cc0060008e5e3a480c6023807262ea25a0998506277920e264897a631407300180720aa89920008cde031808e01f847238080063a592ee3a4807202d82d616b8115023c0c600180023978e963a4814e02398ba89681f25c282332b6ab0507cc00600080c63a4814e03b898a9fa95f9014ce7e15e8051031c0060008e5e031a25a05c8266277812226484ca08e8e963a484ea57183f608c41733a48539031c00601c82aa01c899200080063a592ee3948db6337979e87490922d9808e04a8122044a156031a16640a921a07ca4ca8be86e23bd8bf9031c0060008e9638085ae03181172b6921d031c0060008e923378e0638090922d98e964bb8442394a1d236d979e8e0a39602b8bc25f487ea257a8e9023c0020018e960a2407300080063a58281014dfde77da04a9669f45000c08e001805266b8db63438cc601c80022648ed24c180c662e857e16d84d214a85361a040c700180020668db6014aac63438cc626480720a693060318292)))) (q (q (q (ReplayFast.packedGroup 6 0x9f78bf202a9306241a8a2a1ea15e02e831e9e480cd02ac01a04b817262e805e264817e14080122c680a905fd2fe098933105cc002004805e26482aa04b85ce09080be05ca7724c1921ea2880561308c7e34a84423ff862230c8c3a0d4817e4ce807e011a7de0c78bf2a1e4173004805e26482aa090812e09880ab0008172337a66a37a80aa08042ab27a826248c42470919dd5050ddc60919df9012c04a706412f017801a17380120008142264a7724c1921e3a889060aa851e04b99520a483c27688a6a3dfa06d0a4cdfa378829104bc002006805e126814226485ce4c1921e0aa851e3a8a77200483523708622933a35e3218cd637e8df62d1a5660f0812e55291290aac0125ac429312a907109fccde1708e29073cbbea3c41430988002073851e128805e004899209f83520a490667308f5a050429336d80aa0148c86050427f18a86228a841cf07382633978271073c05e004a74a27a824e0908ac22d28e764198ec60734073449a1da836405f00080120068072017826202faa3e3d386221458352970a2c5001d126001a1da573426302f862a9a5a28a8b1933a0d4405f017826200495d109cd0665294263920805d096c24262e850108cc57e09341978e8a0da44d407300080120068072065823241984a203842333e4851e1278e9618a808235083528e8a0da368419700084a20659066038414381c8d3101cc002128801a004805e0508ea208c8ac2419a98634e8c32336807246e4233050aa3e00084a2050906618883523378d3906ccea24198df237f8dda11b819a8788bba2fba86246e4143397805f26480d2017a389034c0120a6824e15f8241017c00218fa2e1006c012000801a3a48e9e4198992017823209392de494405f0068e92419805e3318002346801236180d202f8142494825a20d807e01d835237086223298eae3cb40d3004801a3a7824e3a490662649686264801a3a490663318012376884e1358c22034883624d85fd034c01a0008e924198cc637684d63088e020178262264801299e80d206c87a618883de17f401b017800234699c6331801a4198d39017c0120008526264805e3a48e9e362906609382335299231017c9920008526004805e419813e27a930609081a30938ec62b081cd04fd0660008cc63468d39017c002006ccc60684013004805e62e801a279813e09fa25a17782323a8827214094a6264ab0508cc01209f80020068e9e346823109fc13e00689e6004805e62e829209f8ea209c850252995fd09fc01a0008e9ea28827d0a4c13e00689e6004805e62e94a6241a8a2920aa623a8827214081ee528840e63e427f4948285098ccc63468dfe3808dda74e9c223efa1da3ae8c5299e87ce9b6413f00680120008d263a5813e08cdcb20a1419b74e8c5504fce5e006408f8a29219006c01201798ba000819a896808e177823e5b28f8646aa3e200689f5023c19a004805e62e800236d8d2639e9cb212f803200d907604f850208c9332023898d08ccdb62ab8d26001413f36d8cc604f8451006cd1a331a6429af8d9e0348f562fb8019066c01201798ba05c819a41982324c1892e9b64233000819a62e817242ca3863d38ed2087850202f80765aa421f3468cc635a8d9d066d8ba05c800218f819a2629305066c002065cdb644980a905cc0029d28fb6857817201592de8e29cc24cc92362ef850202fa87905ccfb69d2800236d863e02aa2e24008cc64cc8f669a68501053c0722c2413f349a35a05c8199017c19601790660048002053821e3a88b3a529813e08c8352670933d08cccde12e8e2a36ea89d04fc14e0178012000900a015906606594a60878ea22cb8b3e2648dfa378979e3ffa1d208c835286885761f584b200882621e7850204f8bea0d88f220334263065805e0008012053821e3a88b3e378906637e979e08c835215d80223ffa1d286884b24028b2e01587d696c827508cc002065805e419814e00494a626485ae177a6361258275053c19601790660048002529a8a2053823211086220d48472007807e130a3fe3238e2908ccc7e33784c20d4802e83b414f065805e0008dfa4198de25e78ffe8748d1a3a88b3e12b8c32110862230e817e0d4857a52985ce2648e7e004823a08c879e14699a601f84ea884a82a05392a20b8927d095cdda001421f3468e9e44841970178012000899208796ca177823e065930508fd6a273041970008056527900a23381f2419a38a8e1912603887de8688ed249e819612c850295a878508cc60209d421f000805e2648a02188835233792de419801208e81b23b182023b480e23d384ae346851614641f337085ae3378ed906cc3520f08472833801e01fa67a030851a05b414f1ad911683a814e144922d017c0120008d260178e9609f8e5e72c405f00080120178db60d48cde06c80aa3498e7a72ca96506cc05e0d48cde36da5928d981b2349a65612fa63256b801ea6041b333781a336d80a905ccb2a9e18bee0208c1a19b408f249ab5d) (ReplayFast.packedGroup 6 0x5a7807214f8cc63a7843a0ae40735a78cde8a8a7721104067000800618e8642a8f40370228371002c0020028005006c0020018626004821202c863a0ae8cdea0f4013099851e0d4400b18e8989001c006002801a004800200d9cb29918d2634b806601ca6361778056a72813244eaa2901cc002002801a00d9cb234a80be990a64600496ad019c002002801a00d9cb2349a3e2991405f72c8d2a02fa6425a595c900dc006002801a0048002149806600d90663a8805e264923298d85de01c99c23d1829101ce25a1498ea239f851e13280bea8b8a0633b8d2a401857a3818b462848a4250781424de8cb2353925643185f61088245017c036419806600280020068012147852602f805e0d4922a4a78195017c0be149969637080720174037019800600680123a58036264923298d859a8969fde7e885da77d4037000800a149801a1478db60048035019c00601980a32649305019c002004801a0028006012852602f969626483a28e187de1778dba017c6aa15d404b147852636d934a00da7ea4c140374d2a28a88e923e1aa85760d44007000800a006800672c8d2608f400700182720018e0237f800a000851e00680124dd85d60d44007001801a000803641989923ed8ec6730a89e34a80b500dc00a000851e149800602f801a0048d264d28f6659a8fb64008f4227a83ea0198036896804a01783c265e8a6a7799f623df81da1519851017cdb60148e1638385921ae8b663f7815e91a4037149851e4d28db659a89ea243859a4618b51001c00200280be006801200d9cb2731a642325800500dc0020028012006a38a003c0be14996963e4851e36d8d264d29d3a88e802a04d400b0178036003800a00680a60288242093a25a62e8e9e177850255f40a3004801a0028036017800e000923202880f5029c05e00d800e002801a00091aa4c180a33b085dd017c036419800e002801a0048002017900aa9880a2090825a89685de2c1ab05028c03601780024198012006800a003aa620288dbe17781f286885028a29189028d066a98900a9d38ec217794560fd9405017c036419800e002801a00480020348ec28e185de0878f86030825a52d4037003800a00680120008d2699584be00d805e8d680a23a5824e4db92321408cde1f040a3a349305017c002006800e99580120178e928a2a7ea3d085fd017c01a003800234984be00da65636d800a39e80d24499961016d4da40694f5003c00a0068012003a25a01685de017824a03d405f006800e896805a177906600280128e18dba3f0a37a030805e3a88ac209f853d017c23252d405b003800a0048db6016805e3a5824e2649231017c4de0938ac209faac614f405b0008d2636d800e00289920348e923a5808240aa7b1003c00a0068012000824201680a248c80f68f885de003805e15940a30169066090800a00680128e18dba3f0a37a2648dbe1778886017c5ae14f405b090800a00680120008db634989920a6923236f8e7e3a48e96020902a01783c24dd9d5a337a10e38a8a92016405f0028242004899248c829a3d38e960208e920008d2636d97e602b853e00280120a68e06020801a36f923216b809a01c804a9c8a31e53e901a536405b4d9804a1328a629c8a31e469901253d400b016805e3768e0237f8df2002801a004800202980a262e9ada9b5a64212f8502349879d029c05a0178e0237f801a0048002028a6d659a84b5028c05a0178e020f08dda37c801a000823e349a65652aa63256ba17e756405b01780122c6805e09c824200489923ed84ca0178e020f08dfe39f801a0008e923a59376756962a46b804a298805a9c886628c794d9017c012006800a01780025b080a209080a6096a65659a9331028c9ea59aab35017c05e002801202980a209289e9029c01a896800a004906617781a208940a3006805e896800a004800236d8d2639e966a2638fb685782d202880a69b58ac256440a7170853d028c2d2035801e36d8d263fe8e7a331a892148806a8248a3213c8e22093857a08980a29c8405f0028012090899227a404b04e9fe1003cd1a14884c60d4802e828400b004800a37f8e02071800e0028dfe0068012000804a99084be12d8d263a880a60c2891a0d4404b380801e00b81528638351003c00a3808dfe00481c60028d8a000800e0208ea23498255003c00a3628e02000943e37f8e7e00680123a581b234b824213283c228f91ba375816d002c01a000800a8b8823eacd8fb636d8d2639e87ce12f912613d80364af400b0038992012800a004824e097400f012800a0048ac26b8899e3368efe27b400b00680120008d1a3318d9204f800e36d800a39e404b0068002012805e020a38a36d8d2639e8106066814d017c04a006801200082428e28db63498e7a08195024dd835233792be3f992c9012c01a00480023468cc61488d9204f835236d8e7a012800b00280825b5404b2d48e1617c401b0068012000805e04b899205c98ba05f850201280be01da2c6)) (q (ReplayFast.packedGroup 6 0x9d297fea34983a21e81522ce815e0bc815a1098a724c6415f8e3836607ba646316415b667810a2cea8d2a89810e21e82b21d8877e1dd83b687281825dda8d68e483620d781ee3058872339410b2fc8cea049810aa4a81a9054d8869b181922a98fd626a99323b7414fa89814b0fb82ed051cb2e396a3ee052828104bd012029812e04390164fba5023bb412f40480a6405812e4fbaa1904bc4de405812d04fc40a517413b89281423078f25044c68a97140a723483c205381520569546029966604489325d088d28d4aa725b8839204f9729044c9325d0932e234939a94081465b88392151813a5caa34a0ce87620448349051d32e051a501056c1520539012a899661055d0165e44147234820a05185c61d6415305383f65509012551414f101814e0fbaa2655c414f10183ee404aa2655b414724b896e0cd4143892892e05182ba30781cd04fc54604ec8122429f8904dcc4227641330c58bb104bc3e662940b70d18b6e02d411739d92dd041c546a9440f726b89f227440af26b80ad038c6921a39441035c7828f840d3064a34294340bf02f951e1fc9521030c2b2879855d02fc80220696e502ee3be472a09502dc2fe3ca847d02bc9f249940ab29d9989029c8d65e640a30e2972d023d79a1039ad5022d7821039abd01dd8721039665019ce0623b406324e82b9016d8661039659014d4ce1039431013d85a1039651012d4da103943900dc38261040133cfa2c1003c7621f9400b4aba209001cc2a42540030008006032800a43d8036003a1b69909cc631f8c96264804e004804a3a8826e2c980620d4404b43d9306387804a1a185c9013e1b634a80ca990a64e43d851608f93060158ea209b8f69012c2662409cd601d804a0ca850e8a2404b09989024f9a8f500dc002001800a43d80ca003a64286d8d2a3258c7e993899200d8cce146808e5244037004800a0008006032800e99089921468ed1004c002002800600390f608f400f000800600290f64b7800a000800618ea8f631f8c960ae400b0008006002800e012851e2648036018835200481ba055a772930a4f900dc51e26480ca4c18fb6829835266aa2861538035012c00a0008006032804e014805a01280620d4a8429318e5a8d19699012c05a013800a0008006032804a019a841016c052013800a001800226480620d4815a09a805a3a88cc606f405b0328059018d91a37e931e18b4053003800a0008006032804a014a84202293063eda286018408b012800200180ca0028052a10804e019c986a1c405300389920149305018c54e47e4053000800e2648fb68578006002804e14fa8723468cc6365aa728859219012c04e002804a001404f002800200180ca148804e0228052018837292da4c5018c15a032826a3a8805b153aa723968235014c04e001815a1708002148800e832800609a865a26484ea6b3a04a3dfa01d013c00e014804e264818a48c404f014804e0008522337800e002800603289929dc80623a88b3a0168e2a3238dbaa2784c5016ccde378844e5e780cea194053013800a000800603280520168fb6529a89e32584c5016c54e396a85a08b4053013806241194a5013c00e028800a00080060328fb60139cc2a2791ed013c00e26480021488cde002800636d8d2689f8e7a1538afe0148ca61968a6656b899a385809a298811680f403747b9cc1003c00a0008006032800e362803614796960168bee013826644d404f000800600d800a147804b829835100dc00e362800614f80660138ea200d8049013c0660038d8a14f80060a3804d019c00e362853e8e59126001806609aa41a3a88eea424405b5699561012c00e36280660008006032800a5a58992012404f019804e0038d8a14f8992001800289f854e072958e569805a57c87e1019c00e362853e01380623a890462ce9126075912636285e9018c002001a27e0a2404f003908e8e5404b06284ea006c49250d400f002800200180ca00685261479696013800e01287de8e191362458351003c0020068526013800a00380c200180ca5a59335013c00200691261498f9214784ca001823a004826e099812a0448dc2646899219684ea15e93ca6a5a1da3e78be68eb9ac201889ba26d8a3a7f7401b002800200180ca4498066264801aa1c804e8298352931a8428d1a2863f083c5013e2e20028006006a87201980021f3a38a3ed893e36d84f6088a969006c002001800a019899203285223e4804e0a6801a3d384c63e78be65f4a82224fa842062404f000852201989920138006000818a13a94ea8e2a27e196406700280062648066a1ca2e601cea724864067264800a00085223d38f9e57c806601c801b4498c8e006938901ccf4e4498b8a000800601c80c24c880e101ccdb689fa8b238740670008522001804e8e28db6349a27e39e8b6a07e401b1138e1d002c0060008626190863a006800a149851e0d4898201d815aa8f969e3a8a41e2b0a7720708dfa0ae400b0018002190863a0028066) (ReplayFast.packedGroup 6 0x8c3960a9298006311915252999824d241cf57995c6562ab36120882e7c141cb00288d6070d61e4078135003c07200288d6006921a07084064c5a38a38c800e4348dfe1b69d32374400f00288d6486801a01c81c21018f4e23781463ed8eaa5b393163c09206022866a07290f20039d1a3e497464258d6e0028f023e48d362359f5e0d383568309e2616c876222d41cb5c396ce481ab36471967d070c00a23588de48195c657d95e60518546072a3b207041cb00288d657d88de48195c6151a38a579952a4b98f0204d81ca169a26a3e4960e2ee8d6e2588a2e81d41cb57995c648181c3acd91c6562407300288d601c410b04289e105cc0ca05c41bf59283f654941bb4eaa02906cc3661dda87104fc13e59141a3575963e0fe942505fc3ee51c415f103965d022c41a022413757a9619044c3ee26540a7029a65e59740a70fba571022c4065d5400f3c2a3dd002c00e3d3808a2fd800aa6b80a5002c00a103894a15b4093103841a54f408b002840e52b901a00240671069525003c00a252815d002c066003800aa88808a920855a490408b019800e002aa22022a5360028066234800e9b9a74a0228ebea88887a024898e23e811204d817359983fa5124137036838a0fe878a50940db405965d024c08a0028066003a6e69d28ebea88898e0e188d221e88fa575840a0fb94521e29475022c00a01988d2003a6e61df8f4e2fda38e4a3a8da0fc406700280920198e6a022975a98a800a024806639a808a5d680da5a04067024800a0198bf6a6b8f4e029d042836877e02999866679241029c02a4904067022975a98a80a604d92060229ad6024800a01981720e18faa5a082f26b18b5a0ac87568a78e066ae9a9a6aba3be9aa417305c968269899f263d84824f5a29e42183666a69ac63819cfa9919aae5039f5505ce38e5a04067002808a0194093024a666024856e405891d059c3ee01d40d70fb9841029c08a6a04093002a9720c88f4e845877e41040675669681002c00a01980a605fa482a89855a0248d7224987660354093019aa2605c806605faa26234800a18180a6234a48202481a205981ee565416706c83ee9239176548951a471865e993816677781ea54d41b3554955a5438546197840a47193fe12d8c667da8b3a31441a302988d292080922a184060fd964658f880a151865e7d7417f05faa26019d21a019800a0ce416f3088bc249c409341a8885019c1a23d3816e579a97674ca0da48696162d6960a588a97654a887a4d495f65718faa0e1890a0199382102940a1d596120e78a76a238092478907d05bc1a23d3800a06c9d32836921a4d488ee15e84065d1930e4c4970e59f90965b380ea0c4880a10594361d5974e019974a288835a65d81e607882c20ad9299045cf0e2f98f8d002c16ea348009018c06204580b1062ceea1b7416f00288d2029816e362a3969208eea3c2877a424818aa8b8ea23238e2a2ce8197923a6ce1058406506418b3d3996505cc18a0fd817105bc16e05fc17e065901655a83ee54f417f05f90160fd8406597416f0298f4e65980a624caa3e3d3a4463f18fc230e8d6e360816e39ea7e206e8fe64baa3cd06ed3364059399002e8e623b81a274c8f4e21e81ba58896164058faa586a3968368ebe5828e063f5800a4e041bb74c8f4e21e81ba3af84065d7909615b8faa83697463818fd6002974906ee39606cc40615b41a3022961e10192a1066c17e065c4fa551418b54983ee557417f101a65905cc406592416f3d3a3d624b80b21ac415f10392a104acbe204a95b23638a6e446408b4088f6e04d90120f0800e5d783ee101840a61c962253c90866b2a29e6a7a9721d58e06022927657789f20e991068a698fa34d8f51014d72e1028051006c9a6006415b15e88ed054c3ee61c414741a89522f6900504dc57a00388ed04bc2f204d400f234800e0f041133329639003c0a604b800e5e693f604498ae102a59e542411304ba542003c12e02988d20039742044a8d25ca815a512a74a5b8814615194e65a4880e1978151056d32ea8683fa599411304b90ae003c12e029800ea348112a89a74a051848a23483ee60f98021518ae6203865e12081537d7933e7c54147234a38e0488776a1c969a0a1827600b8b3a6c94113a8980cb0fb8551003c0a6003810e04b83ee40793f294098a9003c12e003840a535400f029812e00383ee154832223480ca254811224c840a52f8c7a53240cb04b80ca044c40a54140cb04b800e0fb855202991ce02c89320c883da086a48a10294ca0cd8d0a0ba811e5258da61eb8111003c12e02988d22498f66201832a00383ee15492d2742a34688683da30d836689480ca190822a8208afa094412f02988d2404812e4ca973e4059792a8696620e2814e043a8d2263a74a5c988fa5b7aa7a45f90baa6a81d207a81465df414f0fe944504bd012029812e4edaa1a9a2412f04b901202983863ea814ea89a8d29d283ee60e97fe354917a45f916e47592a6429aa26))) (q (q (ReplayFast.packedGroup 6 0x90b87f61f78d925624213a89840e07e85a1082c40e481813222e8001081c40e049800220f88be080c8926a141fb103804e006840607e408f1039a82228808d07feb3a69841fb07e804e10381fe58781c24048e0258841ff07e804e103800600095f6228962274c961637a8e0e3c08f7a380961a385960e8e2a2fe0ea81fe3248cfe39e41ff8e292e64af8dc65848aa2293960907ec40e01392060018002226a8e107ccfb68e28fee85c8f9107bc40e230889a6a1416f24aa45205ba45907ac00223083c1079c00623d41e3001a79102fc40e02f41db1ca8509075c00644c405b1098059074cf4a4c041cf00183d5072c00623941b300188f104cc006238412700188e9047cfba13d411b1b282f5042dd420db40e30018469031c73a21040bb2498331022c6fe21a406f7648889014c80e43e404f0018991011c89a00040132f6aa92400400f361a281002daae4079aa9001c00a235800e486800610383fe013400700288d6003921a3c6946600188de9a08012593909601b975601480465d397469e9a2ea37f8f3a5c381325d2406f004800a235800e486901e9ba9759004c00e00288d69a088de481921a3c6946600183ee016801261a80466168052618806e61ba6b237f985d01bd9220024053398a9022cb8c5e0848bc63068c320a0875a86f404700288de042401300288d600383ee004800a235800e9ba9219003c0060029292003841e103800600288de23580460c8a6ea473959a02c9422038960651182160ba811a0478da65228b4e7fb4047003841a103953e409800f00280064a4800a235800e5d5800a235800e001a2fe500400f00280064a4840a00288d600389ea002a2fe001400f003959a001400f101800a23580068bf929207040070028006003840e0ff8046013e6ea4089661011c00e107840e001804e001800e107800a103a6ea011902251140470039022002800600380460c8a29e9ba88de254840e3c6978a5b797625ae8dfe151977226b89765039f8d013d4324c2a02a408973d011c00a9ba902200288d640992a9003c00a0018f1a23788d60039466011804e425a6ea434975a5d38dfe5d2805238c80f62789745014cfb61d0a2a1013c04600288d6003946623792060018f1a0fb805a9ba90d261b986237f985e9ac804e0498bf288596a62f6a8ad011c00a23580069ba8072001800a235800e9ba83ee61a8013407986d003c00a23588de48180060c8895200480c60148546003804650d8dfe19981c65d2818e75e404700288d6004805200388de0018f1a031920615183222548fca102a95237f81c60619d8e011aac2521865e75e404753794da2d189ae74f9d8a2efab52a20400f004800a235800e01c840a27a4013004800e001800a2358f1a8a7804602e806e4c590965d190d237f974e5d280f638c9cc22efa22d01bc00a0018f1a00380128a7804602e88d6237920601b9a6e69e90d237f9a769ac9a7101bc0060c8804683d806e0f3838e075999e884800a23783668dd9b267308e9609e406f00180120028f1a003a29e01181ca02e800a237832225488d6481854607581ce8a781da3c6808a064a6b201b9a59022c00a23788d6481854607589f26679a5624281d200288d6237920688b8bbe7308e32022865e63a812206c41d737f8009073c00a2378322254a29e235920615181da69481ce37f819201bc90a074800a66783868a78f1a0d18fca21e86fe88b940e2ef81d67308e323948e4a9198f1647891f2427917244483b6219861e01b87a27e541db00290d223588de4818f1a6ad9a9237f9aa206489aea1881d7762826a7ec41cf00288d637f9a8d02ec1ca00288d6237920621e975a6a093ce4f49ac66989a9a15183862d6890a3ed90d237f9aba6ab89f229d819226b8a9e02e998e47291d23eb916e89591be47fa4422198ade2b88a1e2de8bae0a58e3e0788cae0b28319072c00a23588de48196ce67c99ea67790d237f99e69ac99e1011c00e00288d601c804669f81374079a8101cd4025d54047001800e004807200288d623792061518f1a0c8895283da29e1f681ca40793ca5c881ce8e3811a0b8804607f81366aa87525039b260649d89073c9c24cc41cb01c800a23588de48185468a792aa6989a9a19a890a1699aae07281d2083a98e27c8e3a02241cb00288d64f581370c8a0f60f3838e884800a88b8bba2ef9cc20d982ea1df8762011a1ca9ed8d2681d408b186aad62ba407300288d60fa4013a168009003c00a9ba800700288d64868006103841a0039022550400f002840e54988de45d951a545800e54880128ec951205189c1004c00a235902604d400f4f08009001c00a235921a237801a01c800e00184065b38eaa5d6970e23f814602290d237f974e5d288123cf83126f99f922cf974627c921241591e6455a3a68aa8616004408b00288d6003921a006807200184065d6901e022400700288de05181ca00288d6237920654a8dfe5838192434961257d95c6151961e4b981ce) (ReplayFast.packedGroup 6 0x405804600080cea3498a6244983a921814261d97fe24283b20de97be45e812265ba37e8dd91ea16aa15e4df87ba624416b04b88a2001800104bc00a0fb821e023c10a044800a2f9808e0fb9362070820a338408f0449d321e488fa033a81a8e182262f9810a002812e405a26a0748f060fb808e05a8faa0e18e32002aaa6620935aa9da02e45e918262391ea29d92b22e88c11023c3ee0448be689a90162e4903a023416b156820904bc1122f9800a0fb9346416820d042c40a002812e032816a04b810a07a8112310800a40480ce8f9817e082d03a9b9416b04b800a032800a405963104bc10a011800a381816a04b81b70fb820904bc1ea0428046381812d05ad016404800a3bb810a01181ea04bc1120028bea0c9926a06d8c429d280ce9b9a74e8f9a38681f8dee09da87e08d816a498410b04481ea2fa8006553812e0bc8002042821204694d5084d01222894d1011c1b2084804507ac3ee0708112310800a404901607a947251b92ba49a9d3208b41eb405901204481ea00181b206d808e356823208a41eb00281ea00088a2381820d08cd26a310822f2c38be640ea4dea4d42130848001089c92e1e441131028111011c1b20f081ea0119a1d04dc00a0af411304481360fb800a51880ee615804e101955e07f821f404985104dc3ee01381360448426002821e03b945a51c8f1259a945d087c04e04d8112109800a2a280ce892a81a08790126098f1260f421f002982260e98ae5ffa4860b3890a08b41370fb8112109804e04d81ff2c38e929d3413700281361e488fa033a81a3ea800a10182be55682ce3b3924e880413708780ee04d41a786b96020d9411300281a604483ee613901e61441130fb804e069800a602820e044a6e607fa72e084c8ba0f041a701380cea06842600282125c881a60fb981e3c498a5069c3ee089a6e63af804e1e488fa08480cea068426002981eaa981a60b3822f493aa75084c04e10982120fb901e40580cea06800a608a48608282ce224a74a00097fe23683c226f854619a9e268539f59084d0160fb81a7089a6e60138792033a3869d399be2fd81a6084889207f42270028226043422b002a56d089c04e0bf842600280a6405821e0fb879224b80ce8e1800a10182be55482ce224800223683c241a8839087c00a066420f6139016615420ba8c98ad043c0a6407a52d042c006043a7568e384720424207075899107fcfe200041a724b80ce81f800a3cc8c9a3288e7a51d982637b88920c980020dd81b20c781a6a1f41c3002a69d06ec3ee6134113002811104dc4064ff408f95c800b10281c20238136002aa2610390fe533408f10281ba04d800aa89840e686808e08241bb001800204d81ba002aa26070840e6a09a7a53390128a787566a18dfe69b9a7669c83ae9294137002aa261039a7e06e800aa89840e04d41bb102800aa8981c207f840e53381ba3e8820507fc1fe070800aa89840e5338fb6012822107fc1c2002aa262fd832210393aa6a194ce04986d606e95c2566821e6929a1a63999d622f87f6111418315e81c5002c40aa898182081800e380aa2606082060028fa20708bea0c889ea83d91024924183002aa260708f1a2e6822a2e68f1a9dc8bea88b408f3808205002c40a002404b2fd908e89a400ba89800e0028206380aa26070804a023a29e27a408f00280ce8a1804aa8982060708f4e8bfa436acda29e10392c653a94c253194b252186760b386c6341404b002aa2610380ce8a1804a3db901e1f681fe3c49a31012c00a033a286a89820600381c20c8840e012959a0238002385a8622249a2e68d939e44b9a126738bf65708f4e8e2ab363b582261209bca2f7404b00280ce8a1aa2608181c210394ee4b194c201294c61e48f4e23e90428e28e320b3840e4b08ebe3be8ee22df92be47d94e245ba2562b78c0a880408f21e800aa8982060e181c2103808e4f59ac668d9a9a0b3822e6ab8a4e904a98e482820e42a83b606087b508bce16003408f0338221003c132a4b8001002c40a023800ea898006000a92e380901e3db8006000aa26070840e08b87da3859a9600287520ea83ae664a411023c00e3dbaa260018002a4b88a2023822b1029231023ea264c1840e00180020708e061d5a29e0eb9275003c40aa898006000a92e070840e023822a08b800e8a794ed08be29e9ba89e908ace16001aa26070840e9ba9ac66ab9a9a00083aa0eba41248091d6256408f228840e02394f1089c32283d8d2285583ce0e3a2120daa51a275843e09e42230c8a08a3d38bf68a78f9e81f83f107ec042267a58e0c1408f103808e22888922fd9a3a4f6a22d046c6fe9d581f900cc01e00c8119087e64e30ba835086c1b2264421731c858e3f8870d084e72e07ec3c2011c1d601141c3101840ea8981fa033a2865798212081820a57d88921b181c215796163c4961e3858792085960e23e960a90491f645b837a302a305070c212103aa2607e820a0818fa238081c1085d5e69348ebe)) (q (ReplayFast.packedGroup 6 0x1183c2117887a26388fa1c782b206e800a01183c20e186c6a4f909a45b83ee21985469d297f905ac2da2e7408f05a808ea34800a0fb982d023c16a0118e2690e80061e686ee023800a0fb9881023c0460f0845e02386c6069408f02381a700283ee611408f01183c23fa8fda0448b5e9d2808e821901e27299f905ac0460f08e26117a43a001976e5cca8d21bb97161b1a74a5cc80460f085f227296d101bc06e7dc9ec1053c04607583c104dc04606c41035bf800a60783ee5bf40b7106951d02cc40e002a9c1010c042103a9c1010c0b6590402f040802e0d9403301183c2117899100bc02a00b803100fc53a819852d00ac0b2010802a3278ca23258c8a3f9803e04d93f2311900d02cd01200a8c9e3288c9632280b23f993ed02ccfca05a804602c8c9e2688c8a053416b00a932a10393d5053cb1e38a4043010803f053816a103803d05ac02a4ca90224c5414fa89a74a156404300a8c9e3288c963228fe604d81124c9402b0108046053802a3278c8a388414f010814e312900d053c04e010c02a3288042103a73d010d31600fc00a9a0402b667803e00a804265a92e5010c03e01092b610392c1010c40200f84124c5403f02c8ca23228cfa00f909256a855900fc0b233e8f4e00a8b62010803e053aa263ed966a0e5990a28d86a20d0414f0118c9e3228e1d00ac14e05a8a7e00aa0ae51e81f905ac04e053ca7e002814e4ad415725a8001053c41e4c541373278ca23258c8a07d40cf3ed95b9023c1123e8808d032c0063c081f102dc3fe5bb40ab5d596fe21f9739017c8ba22388a65cb405300280c9013c21a011c04e01180ce04d8046033951ea89a491011c05e01480ee01180cea898199011c0b60178052053a39603b8046033aa26667a8d240e842602a950e055964902ac05e01480b60538d8a2c38e06667a39640e842639687de03b804603383f6549953654b80aa54c414f017805203b8046033aa26a3481ad033c05202d805e048a3768e890e68e380eea89a74a156a8d203389923ff845628390cea81a9363ca8b862e082e60c9a922960a32d052c9ae79740b702d8226053805e01480b603baa262c3879202e8046ad787960828e9a052972a53995462029f31052c05e014aa2603b8046053902e014805e02d8b0ea8980ee02e87961e4ab5e0118f4e05381be05b814a31b816a069963d05bc81e1fd952105ac05201780ee011814a31b83f65469526a7d9521053c0b607f805102dc0b6017805203b804502dc0b607a8051052df3a7f484ce13884e67b89d22649a03502dc0b6017805203baa2602e81c2264887a05292f605a901206640b7264887a017805203baa26a3481c202d814e1098bea05292f605a901205b970505ac0b605a416f404972a539966691e91663cd414f017805221e891203b80b605292f6053816b5e6966294c97263ea838a155414f2db901205a972902dc0b65b988225c940b71fd880e5c040539cb89920018c020538992001805224c8792011805e92286ea4cb972a5d097065e6848624296e2301816e55180b6109405305380460668992053800601482265b880ce8e187925c1972a074820e1c681c2ad7a9f5083c006089822e01741bf3af8ece083414f264800608a80ce3d3a44608c804640585e205341af06f81ae94b950e91f952108cc99200180ce017822a089a3862fd99be9d38d3e37b822e84aa906338422f2fd85be65b422b0118051087cc42ac040830208cb9076c716076872e1c09e09084e4faa1c41a7591a9f6592405f9cb805ea898171050c6ee31b8eb23e540db1c4a14e1cc405f011a756a8980daa34805e050a9ae065414305083fa4049661050c14250b40db03689322098051036c0da0fe81a5083dd12109420b3e484ee58084d907ac78e033a249074c5ba5d041a75129016510414f1a59545017ea26065814e01781a61db8769069c05e053aa221e5405f0538bf6069832a841a2e63d5a1f2a9f805e1dc41a7011814e069932e2ad8171069c14e2fda26a209aa2224ba74eada8992001871a03381a694ea3860748e9a38b41d307490165c8a9f65bf41d340596d9053c046053aa26598901259941c301192f9053c14e0ee901205c414f0fb814d06dcdea81ca1daa6841af94b9012996417f001802211881ae41e416b5bd9012381970653f97663b28b764a58f81055de92591414b5bc973d050d44a506944650ca47e50a412f052812d04ec1125a3412f51183fa598411b046a5e258d411b2a1a5dd042c3ee1a640535bd81565e640470448b5e002810a023804604b816a0fb988a62b811a60988920508bea05f983e1ff86c604e980224280ca9b1987a014914e455913e45c9052219854206da38e65b82b210c41b7600983e5f0a83612087ba6258b2e7cc405324286c61f180520c3a37e5f0417f300811b046812d05ac046023800a06d41430028046066412f011800a1224047404840a05a812e3ea88a20e183ee023810a044800a621935e94b982251c8bea) (ReplayFast.packedGroup 6 0x27c046027aa2603bc19603b813d090c24226441db00ca0ba076424301581c1040c0e651940b304096ed00cc10200c80b25bb420f2cfa0d5040d0260408042103894a40680025c1812665f40db8e2a26a34f8e6603642072528269027c09e00441db21e81d9079c1e600440cf31180cd068c1a201141f726b8a99074c00a59f41cb3f8813d053d75a02ea629049c05e098889a22096ed044c00a5c340e7002943502ec00a5d6408b00296b501ac11225140130728011018c42e06e403b3aca839004c1c2083811a3f8814e039800601081f602e808a00481ae89a871e2ed86ea049803a8c28c26090401307080423f880e6011808a0048006053820e02e81f63f68062074934a01aa07e365820639ea2b2a6d8a5614b41d3acda35a1369331022c1c23f6814e08380ba40081f63f8806203980468a181d202293328d684da1f38d26081408b08380ba40081f609b808a81f8d2614c426f3248b663ae8d7e1f387d214c852e3658a568ac402b2fb802909ad02640892a9067d74a409976d018c19e018424301080067948c6e042412700182ae1ba40630728061042c10a7859ef61cf9ed9042c10a79c873a798410b1cd874e80c406307080623f8816e3f381f5018c00610b80621ba86ee00e82aea028eb63fa8109018c046049816e01841d320d9219042c1f639d8109072c04665f8125069c00a0fb81d1067c11a070414f011816e06940b70728f1d012c11289a4043053804a0ee8041008c242188802208c8531012c19e002804a001814e5bb404b252812640880061039702409810201280b5010c006010419f001826e590826a067426f001847a603426b001802e21242635ba840e68640bf02f952a5bb87fa5c341ef07b82625cb889e5d742670b8a38d098c8b22209741054c00a054410f15e810d00fc57a00f409f15e809d032c57a032402b00a83c105fc17e0f0425f91283c1003c57a003404701183c1096cdfa0f0414715e814504ac12a0f0420708183c1095c57a660425315e8ea9093c6d20f0408302083c107dc1f60f0424ba1183c1091c57a821424315ea0ed073c57a07341ab06a83c108fc57a4e4423b15ea365079c57a079423715ea10d072c57a072423315ea16508bc57aa12422b15e85f1089c57a41a421b15ea30d085c57a83f408b02283c1083cdea0f0420b37883c106dce060f041b315e8e29068c57a15c416f38383c104fc57a06c413315e8131046ce160f0402b3838029042cc3e8548a8d029c046001a17e04280ee00ba8d2a8980460f0845e046813e25980a504fc16e1fd881e0fb9559042e8d2a8980460f0845e1da84360689eb21fd810a04f41a301183c2263aa261da865e24b81a1015c046112805500ac02a06d420700a86b907fc02a52941fb00a908107dc02a3b141f300a87a507ac02a1b641d700a844106ac02a5f9419300aa4e505ac02aa96414300aa7e504ec02a9f2411f00a8dc9044c02a8da410700aa02d038c02a84e40db00a9d3902ec02a5e7408b00aa071013c056264402f00b803301182060f0402f013a8d200ca38e1bf898e00b8046048803e8dd82d273040330368032044808a5a2804e264901e1ec813900cc02a013808a036906e00c8fa20fb97ba40797bd00cc02a41b804e00c808a01183c258da8d259da74a3e8967a59b81065a3408b26484ca001808aa9f80b9022c0da132804603881363f880563128fda0f0845e10d808a8218e0a001802e05a8c9213084da3668bf6050811d05ac02a01183c205a86ee06a90360a8871d03cc54a7ad40db0648991004c0da2f68bc21bf81d63f68fea7308a0a1c78eba0a781ea3838d6200480f107ac13203641d707080db1bf80d9074d85e1039655006d0d600641c71069511070c13604941bb06e9b9a71a872270a41bb06e88626ec41bb1c1873a713408f231808e06f416b163806e025873e1cea06206e816a781408f1cf872602341bf232934d06ee0621bc9e2e78d80261cea16678041af74490420bf41a74499305064c04603b81b1031c58e3f8806e031873e211416b1619d49043c02aa368e1e36d8d39034c0061e4409f00182da60da165023ddaa7ed40570118e26001808e337a166388a3660088026a898fea0e58056854408f0238006011a43aa3486ee38983c21178fe2027887683b409f0278006011a43aa3486ee0f08e26085845d027c08e001804690ea8d21bb8e260f0845e3f885961c7408f00a80463898fe23fa8fda023993a02780d2071a1fa88540d30118e263fa8fe2023993a2738dc205a800690ea8d21bb80460f0845e025cc6a31c408f02383ba0118e260018096043408f02380d2a89965d034c046389808e407aa263e89661023e8d202380460f08e261178fe23fa8192044800a03483ee60a8386101955a2e5ab020ac89aa318a93d034c0463898fe2023800690ea8d21bb8fea044816a069898e00280460f0845e21e88fa1b3871e19a82b20fb81ae0e186c6a4f80d24268c0a20541af9d297f1069c00a))))) (q (q (q (ReplayFast.packedGroup 6 0x292a200d800a008802e0258112013805e003806e0128f4e018935205c8042028880a0c480ea10580e61d5808a000801a06d85b229d807646d81f689b909634d811501dd14a1f287be2e9885500bc036008802d013c036008802e00d802202580aa250800e00081ee013808205f830206d800a02b821201d40af00d8096008832e07882fa74c92a1020c30221b81222ef853ea1c8266020813a44240ab00880a9013c02201380ab002803605992a1013c036008800200281ee0c0800e25092a20188d8a44da3620828e3601340970038022025409f00d801202e409700d88ae00292a1008c00e00da85a4a48fb601b802200480ba01581128e1997e00e8226151a3b2270805d008c06a00d800a3db804a008809605d9095008cdfe4088021025d02207f8e3239680ae022c036002974d01ec036068407300d817101bc03600280125cb404b004803601284fd017c00e017840e071805e10392f2018ce5600e405f00d8161015c03600296cd012c036015403f00d8135001c06e1d1874a001859e752403b00d803200e997e017800100ec03600bc02e000402b1b08e5239280e1008c0360029749006c036007401700d9465003c0360059306006811a081800e011401f07b8001005c036005801a04680360068c4a0008fb60188f02049401b004803600f814e022801a0078bee012401b00d801e00880722fb809600d802201c807a007808a35f801a08f8029008c03600296b6002809e00e80360598ad6008894500ec09e01e801e0228d7e00e8f023718aa100ec03600e8001008c0360078bee02280024778096008409f00d803e053407b00d803e0228fb68e1814d00fc036061901e00f401f00d80120078072002813e00d801e004814d011c036053401f022a38a0118db63c0a6ea0278fa20598fb60328f924498dc681f8d9e062a95a093824a007807a0b4852d011c03602a80120228fa2a1881663ed800202c812605b807e8a181fa00d82fe251800a05c804602f974642582c605240b302280363d3801a41040ab00d8012029c1a65d2409f00d801205e4097036808b00d8015021c03605e407f00d9219001c00603c4077001825d01bc006160406b0018191018c0063fb40570029745003c20640780720039a7d013c0060d4404700280b1010c00a23f403f103808900dc0062644003001800100bc83e03e802d006c00600080d23c0803a02a9026006803e01a964e0fd816a54a401b0018f023eda3863b88efa04180020348d6200e80aa409972e0df8036214885a24f8c6e00180d224f8002049811a0338fb68e180420068b4a0c8819a7df40430108322aac95c206690f60289f01010c04202c403f0018f0200080d2033803a02c80aa409972e24f81121b18c6e00f80430bf80c202f9e4900fc00600080ce0348f023eda3863b88efa0418d62049811a00e819e02c80aa409972e5b3974e24f8c6e04486c629d90962d6832206682220408b4a0779f7e478885e485403b103800a0fb9842224980d008c40e68a401715b83ee15b800a103986a4058075004c156001c016004804607280620108006300802208b803d008c0069068015004c0560058012337803a0018016004823608b8056079823201f8026337a41a0188042008a782730821608e86f602d8d7e2da804d015c012015818e04c4057004815a027801500fc216008403b0439305005c0120708fe204c81c20058056010803a2b0810900ec132070801601581ce00180863f68aca06581aa0a881b1005c132070898e0298062010800616380c60058e0a3f88dfe025806e853a83a00e87ce3dd892232481ae14c803e94b8dee04b41b3018804202581ba40d41ab0bd821e0c1419b4c783da18c894d04dc00a5d540630048132001819a04d806285aa195018cfea3f88062091419b3f681c100bc02e080975d034c0d206681b28b89ad269f81c206a800106ce2e2103856d06ac8a215b419b8b880d240990160669872068c00a5d7419b409901699840d301180d2066416788d8fc2a8fa2e2070819a070800201181a215b840e05988a24059a7d059c046068856e0028165068ce5206a419b000a2e225f81ed065c0060a9ab0236a418f37f8015029c0a607041730029529028c1d2002817100dc0a20e18035028c0a25934187407975505dd02205d40d700280d505ec08a5d54063010800601841771299789058d67e074816105cd70e12096cd04fd01e5ad40ef06194360639749023cbbe2f48a5e8ae404f0d9801900bc89622f972d008c08e23181be00885867f0870a7f440230239dba023934e1c29dad005c0220058135008c0ee370804600581b23358cde090898a16080220008fd205c802e0664017005804d008c04624a8229005c0ee37081a205d817a011899200180a608a898e0088d66005a30903bc992065804e0908046163826203b813e00b80463f88dda07c806e3dd812d098c1960108006090804604d8fe2031898e025892285340ef03b8045065c04e) (ReplayFast.packedGroup 4 0x363a832000aace022400300f9d5e00a8042250800200c801e05f825a04a81b686e400375786fe404807a37f806a336a426a42809a65f89ee0098002076800500ac03e00e8066103997e021802a02a4087103820e02a40671038066220800100ec03a00f401f0078219019e29e019405b4088019010c03e075803e2cf8d761fb811d00fc086016803e02480860108059021c3fe021405b057805900dc03602840b700d80ed02cc03603940af00d811102ac0364a840a700d8251027c0365d3409700d970d022c0365d6408300d975d01bc036593405b00d9869007c03637f801d011c036593804600d964e519921a016800e01b8d860068082023405b00d964e519921a013804a025801a022805e048a38e03fa3760ac805a404800e00b8a4e74f9861025c0364868063018800d022c036593921a006808a3c6808f404802d022c036012801a35184ca013964e01691066188036451805a006804e012964e519800e00090122cb83aa00ba0c2a188df274f80de023a059020c0364869466003807701b997e09581fd01bcb3e255404f00d80a5011c03600c800222480d5010e29e004402f00d8151008d97e003401b01183fe011840e0279661004c01200d8022)) (q (ReplayFast.packedGroup 3 0x4c0160038e7e02a840e0044017003800b0188f4e8368009004c002006400b004807d001c01600380b2004800607a8059001c0b2103944a40680b1000c03e000800600283ee0118dfe02340073d98f6e00f800601280aa37f806a7309d3e013909638c80f60274007a9ca8fa01f400300f800201f800637f804601383ee0258f3e0c5801e0128dfe01d401f01a90962d689ae00991f68828f720ef801d009c06a4258b5a62c801f050809d001d01200b8081000c012010894200f802a000803601780ae2cfa29e01c880a001a6be7cc400700d9f329958ea1000c00a00a803e) (ReplayFast.packedGroup 1 0x6840a00380124088dfe02d818200183fa01b929201580a6199814675e40030038e7e006902200040170088013005801a02a80124048051))) (ReplayFast.packedGroup 0 0xe00280020018016)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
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
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  intro h16 h48 h64 h78 h81 h88 h92 h93 h112 h118 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u46 := (R u64 (R u48 (R u16 (zu 47 0 [45,63,15] (by decide)) 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 (zu 47 0 [43,63,15] (by decide)) 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 (zu 47 0 [39,63,15] (by decide)) 16) 48) 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33306 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z788 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1419,(zp true [14,22,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z172,(zb 20 4 (by decide)),Z172,Z172⟩,⟨Z1003,(zp true [7,55,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1574,(zp true [19,41,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z332,(zb 41 3 (by decide)),Z332,Z332⟩,⟨Z1161,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1161,Z1161⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 Z2775 118),(zp false [9,17,20] [] 0 0 (by decide)),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z509,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z509,Z509⟩,⟨Z1308,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2041,(zp false [3,17] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2985,(zp false [18,20,24] [] 0 0 (by decide)),Z2985,Z2985⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 3 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z906,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1439,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1439,Z1439⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,39] [40] 1 0 (by decide)) u40 40),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z192,(zb 25 4 (by decide)),Z192,Z192⟩,⟨Z1042,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R u127 Z1618 127),(zp true [21,25,35] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2647,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u16 Z355 16),(zb 48 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1193,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1876,(zp true [25,41,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2809 u63 63),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z559,(zp true [14,26] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1324,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),Z1324,Z1324⟩,⟨(R Z2096 u112 112),(zp false [6,20] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk43.2.2.1.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z941,(zp true [7,19,26] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1521,(zp true [14,37,55] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 28 5 (by decide)),Z247,Z247⟩,⟨Z1097,(zp true [11,19,26] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2669,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 57 3 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1211,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u64 Z2845 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [21,35] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1353,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨Z2197,(zp false [9,51] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨(R Z3076 u44 44),(zp false [20,24,57] [] 0 0 (by decide)),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z986 u81 81),(zp true [7,25,31] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1539,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1539,Z1539⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z296,(zb 35 3 (by decide)),Z296,Z296⟩,⟨(R u118 Z1140 118),(zp true [11,21,61] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1755,(zp true [21,59,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [5,29,39] [] 0 0 (by decide)) u40 40),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨Z474,(zp true [7,31] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1254,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨(R u118 Z1985 118),(zp true [31,41,55] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2958,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R Z750 u47 47),(zp true [31,38] [32] 0 1 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1382,(zp true [14,19,61] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u64 (R u48 (zu 63 0 [61,59,47] (by decide)) 48) 64),(zp false [24,29,54] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R u16 Z794 16),(zp true [7,11,55] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1423,(zp true [14,25,35] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩⟩,⟨⟨Z179,(zb 22 5 (by decide)),Z179,Z179⟩,⟨Z1007,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1586,(zp true [19,59,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z336,(zb 42 1 (by decide)),Z336,Z336⟩,⟨Z1166,(zp true [11,31,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1837,(zp true [25,26,31] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u118 Z2779 118),(zp false [9,17,29] [] 0 0 (by decide)),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1312,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨(R Z2047 u111 111),(zp false [3,24] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2989,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 10 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z921,(zp true [7,14,21] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1472,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1472,Z1472⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1063,(zp true [11,14,22] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1627,(zp true [21,25,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2652,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z361 16),(zb 51 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1197 u88 88),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1882,(zp true [26,31,35] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u127 Z2818 127),(R (zp false [9,24,39] [] 0 0 (by decide)) u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z579,(zp true [14,38] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1328,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1328,Z1328⟩,⟨(R Z2101 u112 112),(zp false [6,30] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 9 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z959,(zp true [7,19,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1525,(zp true [14,38,59] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk113.1.1.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z267,(zb 29 4 (by decide)),Z267,Z267⟩,⟨Z1103,(zp true [11,19,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(zp true [21,31,41] [] 0 0 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2674,(zp false [5,20,57] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1216,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1216,Z1216⟩,⟨Z1943,(zp true [31,35,38] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u118 Z2867 118),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [21,61] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1357 u92 92),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2203,(zp false [17,20] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [20,27,39] [] 0 0 (by decide)) u40 40) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z991,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z991,Z991⟩,⟨Z1556,(zp true [19,22,59] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 37 2 (by decide)),Z300,Z300⟩,⟨Z1149,(zp true [11,25,31] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1772,(zp true [22,26,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z480,(zp true [11,14] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1276,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1991,(zp true [31,55,61] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2968,(zp false [17,24,57] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [31,59] [32] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1398,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1398,Z1398⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3171 64),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (R u48 (zu 63 0 [59,47,31] (by decide)) 48) 64),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1428,(zp true [14,25,59] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z184,(zb 23 4 (by decide)),Z184,Z184⟩,⟨Z1019,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1604,(zp true [21,22,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z347,(zb 44 0 (by decide)),Z347,Z347⟩,⟨Z1185,(zp true [11,31,61] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R (R Z1859 u40 40) u44 44),(zp true [25,31,35] [] 0 0 (by decide)),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R u118 Z2783 118),(zp false [9,18,29] [] 0 0 (by decide)),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1316,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2079,(zp false [3,33] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2993,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z926,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z926,Z926⟩,⟨Z1477,(zp true [14,31,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.1.1.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 27 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1071,(zp true [11,14,31] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1637 16),(zp true [21,26,35] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2660,(zp false [5,17,24] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u16 Z370 16),(zb 51 5 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1203,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1203,Z1203⟩,⟨Z1886,(zp true [26,31,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2823,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z2823,Z2823⟩⟩,⟨⟨Z606,(zp true [14,61] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1339,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨Z88,(zb 13 3 (by decide)),Z88,Z88⟩,⟨Z969,(zp true [7,21,26] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1529,(zp true [14,41,61] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨bk113.1.2.1.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z272,(zb 33 0 (by decide)),Z272,Z272⟩,⟨Z1112,(zp true [11,21,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2678,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1220,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1220,Z1220⟩,⟨(R (R (R Z1967 u40 40) u46 46) u54 54),(zp true [31,37,38] [] 0 0 (by decide)),(R (R (R Z1967 u40 40) u46 46) u54 54),(R (R (R Z1967 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z679,(zp true [25,55] [32] 0 1 (by decide)),Z679,Z679⟩,⟨Z1362,(zp true [14,19,22] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u40 40),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z149,(zb 18 2 (by decide)),Z149,Z149⟩,⟨Z995,(zp true [7,31,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z316,(zb 38 1 (by decide)),Z316,Z316⟩,⟨Z1153,(zp true [11,25,61] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1779,(zp true [22,31,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u118 Z2764 118),(zp false [6,20,29] [] 0 0 (by decide)),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z488,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),Z488,Z488⟩,⟨Z1290,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨(R (R Z2018 u40 40) u47 47),(zp true [38,55,59] [] 0 0 (by decide)),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2973,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z778 16),(zp true [37,55] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1408 u92 92),(zp true [14,21,55] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u118 Z3202 118),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 0 1 (by decide)),(R (R (zp false [27,39,57] [] 0 0 (by decide)) u40 40) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z883,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z883,Z883⟩,⟨Z1432,(zp true [14,26,41] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.1.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 24 3 (by decide)),Z188,Z188⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u127 Z1608 127),(zp true [21,22,61] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2626,(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),Z2626,Z2626⟩⟩,⟨⟨Z351,(zb 44 5 (by decide)),Z351,Z351⟩,⟨Z1189,(zp true [11,59,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1869,(zp true [25,31,55] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2787,(zp false [9,20,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,19] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1320,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1320,Z1320⟩,⟨Z2087,(zp false [5,20] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2997,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z932 u81 81),(zp true [7,14,59] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1490,(zp true [14,31,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u40 40),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 28 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [11,14,61] [] 0 0 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u64 Z1643 64),(zp true [21,26,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2665,(zp false [5,17,57] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z392,(m.conC 9 (by decide)),Z392,Z392⟩,⟨Z1207,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z1890,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1890,Z1890⟩,⟨(R u127 Z2831 127),(R (zp false [9,39,57] [] 0 0 (by decide)) u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [21,22] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1343,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨Z2175,(zp false [9,29] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3063 64),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z113,(zb 14 2 (by decide)),Z113,Z113⟩,⟨Z982,(zp true [7,22,31] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1534,(zp true [19,21,31] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z286,(zb 33 5 (by decide)),Z286,Z286⟩,⟨(R u118 Z1130 118),(zp true [11,21,38] [] 0 0 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1743,(zp true [21,41,59] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z459,(m.conC 6 (by decide)),Z459,Z459⟩,⟨Z1224,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1224,Z1224⟩,⟨(R u118 Z1979 118),(zp true [31,37,61] [] 0 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z688,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z688,Z688⟩,⟨Z1368,(zp true [14,19,31] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(zp false [17,57] [40] 1 0 (by decide)),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [20,33,39] [] 0 0 (by decide)) u40 40),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z163,(zb 20 0 (by decide)),Z163,Z163⟩,⟨Z999,(zp true [7,31,61] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R (R Z1570 u78 78) u93 93),(zp true [19,31,55] [] 0 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z328,(zb 38 5 (by decide)),Z328,Z328⟩,⟨Z1157,(zp true [11,26,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,31,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u118 Z2771 118),(zp false [6,29,33] [] 0 0 (by decide)),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z501,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z501,Z501⟩,⟨(R Z1304 u81 81),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2028,(zp true [41,59,61] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2979,(zp false [17,29,57] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z782 16),(zp true [55,61] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1414,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1414,Z1414⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u127 Z3250 127),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R u48 (R u16 Z790 16) 48),(zp true [7,11,22] [] 0 0 (by decide)),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1420,(zp true [14,25,26] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z173,(zb 20 5 (by decide)),Z173,Z173⟩,⟨Z1004,(zp true [7,55,61] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1577,(zp true [19,41,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z333,(zb 41 4 (by decide)),Z333,Z333⟩,⟨Z1162,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z1162,Z1162⟩,⟨bk107.1.1.2.2.2.2,(zp true [22,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u118 Z2776 118),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨(R Z2043 u111 111),(zp false [3,18] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2986,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 0 4 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R (R u65 Z34 65) u81 81)⟩,⟨Z907,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1467,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1467,Z1467⟩,⟨bk109.2.1.2.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z193,(zb 25 5 (by decide)),Z193,Z193⟩,⟨Z1044,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨(R Z1619 u93 93),(zp true [21,25,38] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2648,(zp false [5,6,29] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z356,(zb 48 2 (by decide)),Z356,Z356⟩,⟨Z1194,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1877,(zp true [25,41,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2813 u63 63),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z565,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),Z565,Z565⟩,⟨Z1325,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨(R Z2097 u112 112),(zp false [6,24] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u40 40),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 9 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z956,(zp true [7,19,31] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1522,(zp true [14,37,59] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z261,(zb 29 0 (by decide)),Z261,Z261⟩,⟨Z1098,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1098,Z1098⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(zp true [21,31,35] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨Z2671,(zp false [5,20,29] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 57 4 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1213,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2847,(zp false [17,18,29] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1354 u92 92),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2200,(zp false [9,54] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z3080,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z988 u81 81),(zp true [7,26,31] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1540,(zp true [19,22,31] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨(R Z297 u78 78),(zb 35 5 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1141 118),(zp true [11,22,31] [] 0 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1756,(zp true [22,25,26] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z475,(zp true [7,41] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1255,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨(R u118 Z1986 118),(zp true [31,41,59] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2959,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z764,(zp true [31,41] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1383,(zp true [14,21,22] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u64 (R u48 (zu 63 0 [61,55,47] (by decide)) 48) 64),(zp false [24,29,57] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R u48 (R u16 Z795 16) 48),(zp true [7,11,61] [] 0 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1424,(zp true [14,25,38] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z180,(zb 23 0 (by decide)),Z180,Z180⟩,⟨Z1008,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1589,(zp true [21,22,25] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z340,(zb 42 2 (by decide)),Z340,Z340⟩,⟨Z1167,(zp true [11,31,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1840,(zp true [25,26,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u118 Z2780 118),(R (zp false [9,17,39] [] 0 0 (by decide)) u40 40),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1313,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨(R Z2048 u111 111),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2990,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 2 5 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z922,(zp true [7,14,22] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1473,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1473,Z1473⟩,⟨bk49.1.1.1.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1064,(zp true [11,14,25] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1630,(zp true [21,25,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2653,(zp false [5,9,57] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u16 Z364 16),(zb 51 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1198 u88 88),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1883,(zp true [26,31,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2820,(zp false [9,24,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z582 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1330,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨Z2102,(zp false [6,54] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,33,39] [] 0 0 (by decide)) u40 40),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z960,(zp true [7,19,61] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1526,(zp true [14,38,61] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [39,51] [40] 1 0 (by decide)) u40 40),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z268,(zb 30 1 (by decide)),Z268,Z268⟩,⟨Z1106,(zp true [11,19,61] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1678,(zp true [21,31,55] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨Z2675,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z2675,Z2675⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 59 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1217,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1217,Z1217⟩,⟨Z1950,(zp true [31,35,55] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u118 Z2869 118),(zp false [17,20,24] [] 0 0 (by decide)),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [22,31] [32] 0 1 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1359 u92 92),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2204,(zp false [17,24] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 17 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z992,(R (zp true [7,28,61] [] 0 0 (by decide)) u93 93),Z992,Z992⟩,⟨Z1558,(zp true [19,22,61] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z307,(zb 37 3 (by decide)),Z307,Z307⟩,⟨Z1150,(zp true [11,25,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1773,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1773,Z1773⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z483,(zp true [11,21] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1278,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1996,(zp true [31,59,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2970,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1403,(zp true [14,21,31] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3183 u46 46) u54 54),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (R u48 (zu 63 0 [55,47,31] (by decide)) 48) 64),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1429,(zp true [14,25,61] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z185,(zb 24 0 (by decide)),Z185,Z185⟩,⟨Z1025,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z1025,Z1025⟩,⟨(R u127 Z1605 127),(zp true [21,22,41] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u40 40),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z348,(zb 44 1 (by decide)),Z348,Z348⟩,⟨Z1186,(zp true [11,37,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R (R Z1862 u40 40) u44 44),(zp true [25,31,37] [] 0 0 (by decide)),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R u118 Z2784 118),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1317,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2081,(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),Z2081,Z2081⟩,⟨Z2994,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 5 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z927,(zp true [7,14,31] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1487,(zp true [14,31,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 27 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R Z1089 u81 81) u93 93),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u16 Z1639 16),(zp true [21,26,38] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2661,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2661,Z2661⟩⟩,⟨⟨Z380,(zb 54 0 (by decide)),Z380,Z380⟩,⟨Z1204,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z1887,(zp true [26,31,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u127 Z2827 127),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [19,21] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1340,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z970,(zp true [7,21,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1530,(zp true [14,55,59] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [51,57] [40] 1 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z276,(zb 33 1 (by decide)),Z276,Z276⟩,⟨(R Z1119 u54 54),(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2679,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2679,Z2679⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1221,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1221,Z1221⟩,⟨(R (R (R Z1969 u40 40) u46 46) u54 54),(zp true [31,37,41] [] 0 0 (by decide)),(R (R (R Z1969 u40 40) u46 46) u54 54),(R (R (R Z1969 u40 40) u46 46) u54 54)⟩,⟨Z2893,(zp false [17,20,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z682 16),(zp true [26,31] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1363,(zp true [14,19,25] [] 0 0 (by decide)),Z1363,Z1363⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [17,39] [40] 1 0 (by decide)) u40 40),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3105,(zp false [20,29,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z151,(zb 18 3 (by decide)),Z151,Z151⟩,⟨Z996,(zp true [7,31,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R Z1567 u93 93),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z319,(zb 38 2 (by decide)),Z319,Z319⟩,⟨Z1154,(zp true [11,26,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1780,(zp true [22,31,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u118 Z2768 118),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z489,(zp true [11,31] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1296,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1296,Z1296⟩,⟨(R (R Z2020 u40 40) u47 47),(zp true [38,59,61] [] 0 0 (by decide)),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2975,(zp false [17,29,33] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z779 16),(zp true [41,55] [32] 0 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1409 u92 92),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [20,27] [40] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3203,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 1 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z894,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1433,(zp true [14,26,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.1.2,(zp false [24,30] [40] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z189,(zb 24 4 (by decide)),Z189,Z189⟩,⟨(R Z1038 u88 88),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1615,(zp true [21,25,26] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2628,(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),Z2628,Z2628⟩⟩,⟨⟨Z352,(m.conC 4 (by decide)),Z352,Z352⟩,⟨Z1190,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1870,(zp true [25,31,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2794,(zp false [9,20,57] [] 0 0 (by decide)),Z2794,Z2794⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,21] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1321,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1321,Z1321⟩,⟨Z2088,(zp false [5,29] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2998,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 5 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z933 u81 81),(zp true [7,14,61] [] 0 0 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1492,(zp true [14,35,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk49.1.2.1.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 28 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1094 u81 81) u93 93),(zp true [11,19,21] [] 0 0 (by decide)),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1644 16) 64),(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2666,(zp false [5,18,29] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 57 0 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1208,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u127 Z2833 127),(zp false [9,51,57] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [21,25] [32] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1350,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨(R (R Z2176 u44 44) u46 46),(zp false [9,30] [40] 1 0 (by decide)),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u64 Z3065 64),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z983 u81 81),(zp true [7,22,55] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1535,(zp true [19,21,41] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk49.1.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z289,(zb 35 0 (by decide)),Z289,Z289⟩,⟨(R u118 Z1131 118),(zp true [11,21,41] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1745,(zp true [21,41,61] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z463,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z463,Z463⟩,⟨Z1225,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1225,Z1225⟩,⟨(R u118 Z1981 118),(zp true [31,38,41] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z696 u46 46),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1371,(zp true [14,19,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩⟩,⟨⟨⟨Z164,(zb 20 1 (by decide)),Z164,Z164⟩,⟨Z1000,(zp true [7,35,61] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R Z1571 u78 78),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z329,(zb 41 0 (by decide)),Z329,Z329⟩,⟨Z1158,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1158,Z1158⟩,⟨bk43.1.1.2.2.2.1,(zp true [22,31,61] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u118 Z2772 118),(R (zp false [6,29,39] [] 0 0 (by decide)) u40 40),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2029,(zp true [55,59,61] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2982,(R (zp false [17,39,57] [] 0 0 (by decide)) u40 40),Z2982,Z2982⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [59,61] [32] 0 1 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1415,(zp true [14,22,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.2.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u127 Z3252 127),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [24,29,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u48 (R u16 Z792 16) 48),(zp true [7,11,31] [] 0 0 (by decide)),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1421,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1421,Z1421⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z176,(zb 21 0 (by decide)),Z176,Z176⟩,⟨Z1005,(zp true [7,59,61] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1583,(zp true [19,55,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z334,(zb 41 5 (by decide)),Z334,Z334⟩,⟨Z1163,(zp true [11,31,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,55,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u118 Z2777 118),(zp false [9,17,24] [] 0 0 (by decide)),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1310,Z1310⟩,⟨(R Z2044 u111 111),(zp false [3,20] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2987,(zp false [18,20,29] [] 0 0 (by decide)),Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u40 40),Z35⟩,⟨Z908,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1468,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1468,Z1468⟩,⟨bk109.2.1.2.1.2,(zp false [24,54] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z194,(zb 26 0 (by decide)),Z194,Z194⟩,⟨Z1057,(zp true [11,14,19] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1625,(zp true [21,25,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2650,(zp false [5,9,17] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R u16 Z358 16),(zb 48 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1879,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1879,Z1879⟩,⟨(R u127 Z2815 127),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1326,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨(R Z2099 u112 112),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 9 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z957,(zp true [7,19,35] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1523,(zp true [14,37,61] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk113.1.1.1.1.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z262,(zb 29 2 (by decide)),Z262,Z262⟩,⟨Z1100,(zp true [11,19,31] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp true [21,31,37] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2672,(zp false [5,20,33] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 57 5 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1214,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1214,Z1214⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u64 Z2849 64),(R (zp false [17,18,39] [] 0 0 (by decide)) u40 40),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,55] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1355 u92 92),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2201,(zp false [9,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3092,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z989,(zp true [7,26,61] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1541,(zp true [19,22,38] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 37 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u88 88),(zp true [11,22,55] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1768,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),Z1768,Z1768⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z477,(zp true [7,55] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1266,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),Z1266,Z1266⟩,⟨(R u118 Z1988 118),(zp true [31,41,61] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2962,(zp false [17,24,29] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z767,(zp true [31,55] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1385,(zp true [14,21,25] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3158,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u40 40) u88 88) u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u48 (zu 63 0 [61,47,31] (by decide)) 48) 64),(zp false [24,30,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u48 (R u16 Z796 16) 48),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1425,(zp true [14,25,41] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z181,(zb 23 1 (by decide)),Z181,Z181⟩,⟨Z1009,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R Z1594 u63 63),(zp true [21,22,26] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u40 40) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z343,(zb 42 3 (by decide)),Z343,Z343⟩,⟨Z1172,(zp true [11,31,55] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1853,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1853,Z1853⟩,⟨(R u118 Z2781 118),(zp false [9,17,57] [] 0 0 (by decide)),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1314,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2076,(zp false [3,29] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2991,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 0 (by decide)),(R (zp false [33,39,51] [] 0 0 (by decide)) u40 40),bk1.1.2.1.2.1.1⟩,⟨Z923,(zp true [7,14,25] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1474,(zp true [14,31,35] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 27 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1065,(zp true [11,14,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u16 Z1631 16),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2654,(zp false [5,17,20] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z365,(zb 51 2 (by decide)),Z365,Z365⟩,⟨(R Z1199 u88 88),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1884,(zp true [26,31,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u127 Z2821 127),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z589 u44 44),(zp true [14,55] [32] 0 1 (by decide)),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1333,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1333,Z1333⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,17] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u127 bk107.2.2.2.1.1 127),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 13 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z967,(zp true [7,21,22] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1527,(zp true [14,41,55] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.2.1.1.1,(R (zp false [39,54] [40] 1 0 (by decide)) u40 40),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z269,(m.conC 5 (by decide)),Z269,Z269⟩,⟨Z1107,(zp true [11,21,22] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,31,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2676,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2676,Z2676⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(m.conC 8 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1218,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨(R (R (R Z1964 u40 40) u46 46) u54 54),(zp true [31,35,59] [] 0 0 (by decide)),(R (R (R Z1964 u40 40) u46 46) u54 54),(R (R (R Z1964 u40 40) u46 46) u54 54)⟩,⟨Z2872,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z673 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1360,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨Z2205,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2205,Z2205⟩,⟨(R Z3102 u92 92),(zp false [20,29,30] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,(zb 18 0 (by decide)),Z139,Z139⟩,⟨Z993,(zp true [7,31,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1560,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1560,Z1560⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z308,(zb 37 4 (by decide)),Z308,Z308⟩,⟨Z1151,(zp true [11,25,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1774,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨(R u118 Z2762 118),(zp false [6,18,29] [] 0 0 (by decide)),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z484,(zp true [11,22] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1279,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2012,(zp true [37,55,59] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2971,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1404,(zp true [14,21,38] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u118 Z3193 118),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 0 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1430,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1430,Z1430⟩,⟨bk109.1.2.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z186,(zb 24 1 (by decide)),Z186,Z186⟩,⟨Z1031,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1606,(zp true [21,22,55] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z349,(zb 44 2 (by decide)),Z349,Z349⟩,⟨Z1187,(zp true [11,41,55] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R (R Z1863 u40 40) u44 44),(zp true [25,31,38] [] 0 0 (by decide)),(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨(R u118 Z2785 118),(zp false [9,20,24] [] 0 0 (by decide)),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1318,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨Z2082,(zp false [3,54] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2995,(zp false [18,24,29] [] 0 0 (by decide)),Z2995,Z2995⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 5 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z930 u81 81),(zp true [7,14,41] [] 0 0 (by decide)),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1488,(zp true [14,31,55] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 27 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1090 u81 81) u93 93),(zp true [11,14,55] [] 0 0 (by decide)),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1641 16) 64),(zp true [21,26,41] [] 0 0 (by decide)),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2662,(zp false [5,17,29] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z383,(m.conC 3 (by decide)),Z383,Z383⟩,⟨Z1205,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1205,Z1205⟩,⟨Z1888,(zp true [26,55,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u127 Z2828 127),(zp false [9,29,33] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [19,31] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1341,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 13 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z971,(zp true [7,21,55] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1531,(zp true [14,55,61] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨Z2522,(zp false [54,57] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z277,(zb 33 2 (by decide)),Z277,Z277⟩,⟨Z1126,(zp true [11,21,31] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1731,(zp true [21,38,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2680,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 7 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1222,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨(R u118 Z1972 118),(zp true [31,37,55] [] 0 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨bk49.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1364,(zp true [14,19,26] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z161,(zb 18 4 (by decide)),Z161,Z161⟩,⟨Z997,(zp true [7,31,55] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [19,31,37] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 38 3 (by decide)),Z320,Z320⟩,⟨Z1155,(zp true [11,26,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1781,(zp true [22,31,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u118 Z2769 118),(zp false [6,24,29] [] 0 0 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z499,(zp true [11,55] [32] 0 1 (by decide)),Z499,Z499⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R (R Z2021 u40 40) u47 47),(zp true [41,55,59] [] 0 0 (by decide)),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2976,(R (zp false [17,29,39] [] 0 0 (by decide)) u40 40),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z780 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1410 u92 92),(zp true [14,21,61] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u118 Z3204 118),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 0 2 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z904,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1434,(zp true [14,26,59] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk109.2.1.2.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z190,(zb 25 0 (by decide)),Z190,Z190⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u127 Z1616 127),(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨Z2645,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),Z2645,Z2645⟩⟩,⟨⟨Z353,(m.conC 10 (by decide)),Z353,Z353⟩,⟨Z1191,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1873,(zp true [25,31,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2797,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,22] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1322,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93),Z1322,Z1322⟩,⟨Z2091,(zp false [6,9] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2999,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z934 u81 81),(zp true [7,19,21] [] 0 0 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1519,(zp true [14,35,61] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u49 Z2505 49),(zp false [29,54] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 28 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1095,(zp true [11,19,22] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2667,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z401 u80 80),(zb 57 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1209,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1209,Z1209⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2836,(zp false [17,18,20] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1351,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R (R Z2177 u44 44) u46 46),(zp false [9,33] [40] 1 0 (by decide)),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨Z3067,(zp false [20,24,29] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 14 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z984 u81 81),(zp true [7,22,59] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1536,(zp true [19,21,59] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 35 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1138,(zp true [11,21,55] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1746,(zp true [21,55,59] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z471,(zp true [7,14] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1226,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1226,Z1226⟩,⟨Z1982,(zp true [31,38,59] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2942,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u40 40) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z724,(zp true [31,35] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1375,(zp true [14,19,55] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z166,(zb 20 2 (by decide)),Z166,Z166⟩,⟨Z1001,(zp true [7,37,61] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1572,(zp true [19,31,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.2.1.1.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z330,(zb 41 1 (by decide)),Z330,Z330⟩,⟨Z1159,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1159,Z1159⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,37,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u118 Z2773 118),(zp false [6,29,51] [] 0 0 (by decide)),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2032,(zp false [3,6] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2983,(zp false [17,51,57] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1416,(zp true [14,22,55] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R Z2294 u112 112),(R (zp false [20,39] [40] 0 0 (by decide)) u40 40),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u127 Z3255 127),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127),(R (zp false [24,29,39] [] 0 0 (by decide)) u40 40),bk1.1.1.2.2.2.1⟩,⟨(R u48 (R u16 Z793 16) 48),(zp true [7,11,41] [] 0 0 (by decide)),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1422,(zp true [14,25,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z178,(zb 21 4 (by decide)),Z178,Z178⟩,⟨Z1006,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨Z1584,(zp true [19,55,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z335,(zb 42 0 (by decide)),Z335,Z335⟩,⟨Z1164,(zp true [11,31,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1833,(zp true [22,59,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u118 Z2778 118),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z512,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1311,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R Z2046 u111 111),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2988,(R (zp false [18,20,39] [] 0 0 (by decide)) u40 40),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u40 40),bk1.1.2.1.2.1.2⟩,⟨Z920,(zp true [7,14,19] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1471,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [24,57] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1062,(zp true [11,14,21] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨Z1626,(zp true [21,25,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2651,(zp false [5,9,24] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z359,(zb 48 5 (by decide)),Z359,Z359⟩,⟨(R Z1196 u88 88),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1880,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1880,Z1880⟩,⟨Z2817,(zp false [9,24,29] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z577 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1327,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨(R Z2100 u112 112),(zp false [6,29] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [18,29,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 9 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z958,(zp true [7,19,55] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1524,(zp true [14,38,55] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.1.2.1.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z263,(zb 29 3 (by decide)),Z263,Z263⟩,⟨Z1101,(zp true [11,19,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(zp true [21,31,38] [] 0 0 (by decide)),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2673,(R (zp false [5,20,39] [] 0 0 (by decide)) u40 40),Z2673,Z2673⟩⟩,⟨⟨Z406,(m.conC 2 (by decide)),Z406,Z406⟩,⟨Z1215,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨Z1939,(zp true [31,35,37] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u64 Z2858 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [21,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2202,(zp false [17,18] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3099 u128 128),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z990,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z990,Z990⟩,⟨Z1545,(zp true [19,22,55] [] 0 0 (by decide)),Z1545,Z1545⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 37 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1148,(zp true [11,22,61] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1771,(zp true [22,25,31] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z478,Z478⟩,⟨Z1275,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨(R u118 Z1989 118),(zp true [31,55,59] [] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2965,(R (zp false [17,24,39] [] 0 0 (by decide)) u40 40),Z2965,Z2965⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [31,59] [16] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1397,(zp true [14,21,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.1,(R (zp false [18,39] [40] 1 0 (by decide)) u40 40),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3165,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (R u48 (zu 63 0 [59,55,47] (by decide)) 48) 64),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u40 40) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R u48 (R u16 Z797 16) 48),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1427,(zp true [14,25,55] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,39] [40] 1 0 (by decide)) u40 40) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z182,(zb 23 2 (by decide)),Z182,Z182⟩,⟨Z1018,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1603,(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),Z1603,Z1603⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z346,(zb 42 4 (by decide)),Z346,Z346⟩,⟨Z1174,(zp true [11,31,59] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨(R (R Z1858 u40 40) u44 44),(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R u118 Z2782 118),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1315,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2078,(zp false [3,30] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2992,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u40 40) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z924,(zp true [7,14,26] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1475,(zp true [14,31,37] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp false [27,39] [40] 1 0 (by decide)) u40 40) u92 92),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 27 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1067,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1067,Z1067⟩,⟨Z1636,(zp true [21,26,31] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2659,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u16 Z367 16),(zb 51 4 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1202,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨Z1885,(zp true [26,31,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u127 Z2822 127),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z593,(zp true [14,59] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1338,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,18] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z87,(zb 13 1 (by decide)),Z87,Z87⟩,⟨Z968,(zp true [7,21,25] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1528,(zp true [14,41,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [39,57] [40] 1 0 (by decide)) u40 40),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z270,(m.conC 11 (by decide)),Z270,Z270⟩,⟨Z1109,(zp true [11,21,25] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,31,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2677,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z2677,Z2677⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1219,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1219,Z1219⟩,⟨(R (R Z1965 u40 40) u46 46),(zp true [31,35,61] [] 0 0 (by decide)),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨(R u118 Z2878 118),(zp false [17,20,29] [] 0 0 (by decide)),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z676,(zp true [25,31] [32] 0 1 (by decide)),Z676,Z676⟩,⟨Z1361,(zp true [14,19,21] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2206,(zp false [17,29] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,(zb 18 1 (by decide)),Z141,Z141⟩,⟨Z994,(zp true [7,31,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1563,(zp true [19,25,31] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [3,18,29] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z310,(zb 38 0 (by decide)),Z310,Z310⟩,⟨Z1152,(zp true [11,25,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1778,(zp true [22,31,35] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u118 Z2763 118),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z485,(zp true [11,26] [32] 0 1 (by decide)),Z485,Z485⟩,⟨Z1284,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R (R Z2017 u40 40) u47 47),(zp true [37,59,61] [] 0 0 (by decide)),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2972,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2972,Z2972⟩⟩,⟨⟨(R Z776 u111 111),(zp true [35,55] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1407 u92 92),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u118 Z3201 118),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u40 40) u88 88),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 0 (by decide)),(R (R (zp false [27,33,39] [] 0 0 (by decide)) u40 40) u92 92),bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1431,(zp true [14,26,37] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,29] [40] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z187,(zb 24 2 (by decide)),Z187,Z187⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u127 Z1607 127),(zp true [21,22,59] [] 0 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z350,(zb 44 4 (by decide)),Z350,Z350⟩,⟨Z1188,(zp true [11,41,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1866,(zp true [25,31,41] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u118 Z2786 118),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1319,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1319,Z1319⟩,⟨Z2085,(zp false [3,57] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨Z2996,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z931 u81 81),(zp true [7,14,55] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1489,(zp true [14,31,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.1.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 28 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1091 u81 81),(zp true [11,14,59] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u16 Z1642 16),(zp true [21,26,55] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2663,(zp false [5,17,51] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z386,(zb 54 5 (by decide)),Z386,Z386⟩,⟨Z1206,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z1889,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1889,Z1889⟩,⟨(R u127 Z2830 127),(zp false [9,29,57] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [19,55] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1342,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨Z2155,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z3052,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 14 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z981,(zp true [7,22,25] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1532,(zp true [14,59,61] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk49.1.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z285,(zb 33 3 (by decide)),Z285,Z285⟩,⟨(R u118 Z1128 118),(zp true [11,21,35] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1742,(zp true [21,41,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2681,(zp false [5,24,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 61 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1223,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1223,Z1223⟩,⟨(R u118 Z1975 118),(zp true [31,37,59] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1365,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1365,Z1365⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,54] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.1.2.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z162,(zb 18 5 (by decide)),Z162,Z162⟩,⟨Z998,(zp true [7,31,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1569 u78 78) u93 93),(zp true [19,31,41] [] 0 0 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2575,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z321,(zb 38 4 (by decide)),Z321,Z321⟩,⟨Z1156,(zp true [11,26,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1782,(zp true [22,31,55] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R u118 Z2770 118),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z500,(zp true [11,61] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R (R Z1302 u81 81) u93 93),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2025,(zp true [41,55,61] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2978,(zp false [17,29,51] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(zp true [55,59] [32] 0 1 (by decide)),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R Z1411 u92 92),(zp true [14,22,25] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3207 u128 128),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u40 40) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 2 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u40 40),bk65.1.1.2.2.1.2⟩,⟨Z905,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1435,(zp true [14,26,61] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [24,33] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z191,(zb 25 1 (by decide)),Z191,Z191⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u127 Z1617 127),(zp true [21,25,31] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2646,(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),Z2646,Z2646⟩⟩,⟨⟨Z354,(zb 48 0 (by decide)),Z354,Z354⟩,⟨Z1192,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z1875,(zp true [25,41,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2806,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2806,Z2806⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,25] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1323,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1323,Z1323⟩,⟨Z2094,(zp false [6,17] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z936,(zp true [7,19,22] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1520,(zp true [14,37,41] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk113.1.1.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z244,(zb 28 4 (by decide)),Z244,Z244⟩,⟨Z1096,(zp true [11,19,25] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2668,(zp false [5,20,24] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R Z402 u88 88),(zb 57 2 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1210,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1210,Z1210⟩,⟨bk45.1.2.1.1.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2840,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z618,(zp true [21,31] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1352,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R (R Z2178 u44 44) u46 46),(R (zp false [9,39] [40] 1 0 (by decide)) u40 40),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R u64 Z3070 64),(R (zp false [20,24,39] [] 0 0 (by decide)) u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 14 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z985 u81 81),(zp true [7,22,61] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1538,(zp true [19,22,26] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 35 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1139 118),(zp true [11,21,59] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1754,(zp true [21,55,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [5,29,33] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z472,(zp true [7,22] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1227,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1227,Z1227⟩,⟨(R u118 Z1983 118),(zp true [31,38,61] [] 0 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2946,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),(zp true [31,37] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1381,(zp true [14,19,59] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.2.1.1.1.1,(zp false [18,24] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z167,(zb 20 3 (by decide)),Z167,Z167⟩,⟨Z1002,(zp true [7,41,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1573,(zp true [19,35,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z331,(zb 41 2 (by decide)),Z331,Z331⟩,⟨Z1160,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1160,Z1160⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u118 Z2774 118),(zp false [6,29,54] [] 0 0 (by decide)),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2038,(zp false [3,9] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2984,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [7,11,14] [] 0 0 (by decide)),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1417,(zp true [14,22,59] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk45.1.2.2.1.1,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u40 40) u92 92),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
