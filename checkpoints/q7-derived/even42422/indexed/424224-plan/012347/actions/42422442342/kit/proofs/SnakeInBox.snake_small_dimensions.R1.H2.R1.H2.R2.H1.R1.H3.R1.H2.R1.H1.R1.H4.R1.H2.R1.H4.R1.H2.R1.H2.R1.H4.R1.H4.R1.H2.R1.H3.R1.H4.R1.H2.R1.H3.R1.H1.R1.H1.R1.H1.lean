import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31306 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214327) (lf 3589) (lf 3589)) (node (lf 7663276553) (lf 30104666136) (lf 7663276553) (lf 7663276553)) (node (lf 17331157553) (lf 14523475451942) (lf 17331157553) (lf 17331157553)) (node (lf 26511909) (lf 9021514951204900) (lf 26511909) (lf 26511909))) (node (node (lf 22722974343) (lf 203119) (lf 22722974343) (lf 22722974343)) (node (lf 14911036971) (lf 34132786206) (lf 14911036971) (lf 14911036971)) (node (lf 7614145052117128) (lf 6905913366551560) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 25028547102764) (lf 8317828309491754) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 13380115) (lf 11978407427088) (lf 13380115) (lf 13380115)) (node (lf 32664020627) (lf 6767929756511278) (lf 32664020627) (lf 32664020627)) (node (lf 30119664844) (lf 8319473013542920) (lf 30119664844) (lf 30119664844)) (node (lf 17345866345) (lf 17620136927288) (lf 17345866345) (lf 17345866345))) (node (node (lf 8139281) (lf 17072526508048) (lf 8139281) (lf 8139281)) (node (lf 5622748059043647512) (lf 27699223616) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 63059) (lf 19879981076) (lf 63059) (lf 63059)) (lf 67498721))) (node (node (node (lf 99979) (lf 220481) (lf 99979) (lf 99979)) (node (lf 15966585310372) (lf 6767240414255134) (lf 15966585310372) (lf 15966585310372)) (node (lf 100933) (lf 16383600024618) (lf 100933) (lf 100933)) (node (lf 29150759) (lf 14315952304166) (lf 29150759) (lf 29150759))) (node (node (lf 73355) (lf 201607) (lf 73355) (lf 73355)) (node (lf 14914706959) (lf 17477328726056) (lf 14914706959) (lf 14914706959)) (node (lf 11688645606021706) (lf 9018487536109576) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34288293583) (lf 23638603824) (lf 34288293583) (lf 34288293583))) (node (node (lf 28628560517) (lf 15415736553488) (lf 28628560517) (lf 28628560517)) (node (lf 8202250789) (lf 8741140826210350) (lf 8202250789) (lf 8202250789)) (node (lf 32939281045) (lf 11426507803662) (lf 32939281045) (lf 32939281045)) (node (lf 34559349465) (lf 17618526308412) (lf 34559349465) (lf 34559349465))) (node (node (lf 13569905189) (lf 8947708622027800) (lf 13569905189) (lf 13569905189)) (node (lf 25145463962) (lf 33339535436) (lf 25145463962) (lf 25145463962)) (node (lf 25475661) (lf 11429459545124) (lf 25475661) (lf 25475661)) (lf 200969))) (node (node (node (lf 100997) (lf 212309) (lf 100997) (lf 100997)) (node (lf 12805221734026) (lf 41445406) (lf 12805221734026) (lf 12805221734026)) (node (lf 54366919) (lf 16383601597488) (lf 54366919) (lf 54366919)) (node (lf 12674634408839208) (lf 12117460672554) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 6316368399) (lf 51195928) (lf 6316368399) (lf 6316368399)) (node (lf 16378768215182) (lf 27424495656) (lf 16378768215182) (lf 16378768215182)) (node (lf 6020685853485730830) (lf 12112897269768) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65922739) (lf 8601228238968880) (lf 65922739) (lf 65922739))) (node (node (lf 78361) (lf 17478134029328) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 58769460) (lf 8470160935) (lf 8470160935)) (node (lf 126675) (lf 16786641680398) (lf 126675) (lf 126675)) (node (lf 65922747) (lf 14319978842174) (lf 65922747) (lf 65922747))) (node (node (lf 5299825683971458054) (lf 8737564460603416) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740695599) (lf 15352396292104) (lf 8740695599) (lf 8740695599)) (node (lf 34418834648) (lf 12116655366180) (lf 34418834648) (lf 34418834648)) (lf 218399))) (node (node (node (lf 39657095) (lf 197987) (lf 39657095) (lf 39657095)) (node (lf 10562741395806762) (lf 7261196016713758) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 14114132489) (lf 32002333756) (lf 14114132489) (lf 14114132489)) (node (lf 17073762832552) (lf 22833297450) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 11978432910470) (lf 58820192) (lf 11978432910470) (lf 11978432910470)) (node (lf 25950510761) (lf 24472742956) (lf 25950510761) (lf 25950510761)) (node (lf 10892384785) (lf 14311925774344) (lf 10892384785) (lf 10892384785)) (node (lf 33354359) (lf 17616110386226) (lf 33354359) (lf 33354359))) (node (node (lf 79499) (lf 14044563013648) (lf 79499) (lf 79499)) (node (lf 8739122729) (lf 7472306008916026) (lf 8739122729) (lf 8739122729)) (node (lf 23368217) (lf 8596276678510612) (lf 23368217) (lf 23368217)) (lf 34560929519)) (node (node (lf 6587436581) (lf 7894101596861464) (lf 6587436581) (lf 6587436581)) (node (lf 5730834862954798110) (lf 14522669618212) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 124647) (lf 16789594468388) (lf 124647) (lf 124647)) (lf 203051)))) (node (node (node (node (lf 5639) (lf 201017) (lf 5639) (lf 5639)) (node (lf 5335924988247820296) (lf 6133646834028574) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 33849913) (lf 14523476500522) (lf 33849913) (lf 33849913)) (node (lf 61196965) (lf 9023439096567844) (lf 61196965) (lf 61196965))) (node (node (lf 27017941637) (lf 200053) (lf 27017941637) (lf 27017941637)) (node (lf 8468585999) (lf 23129511976) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701662856) (lf 7328538151626760) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 25028545517612) (lf 8600952555753514) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 47001235) (lf 13215362726928) (lf 47001235) (lf 47001235)) (node (lf 32529540754) (lf 7894104549651502) (lf 32529540754) (lf 32529540754)) (node (lf 109267) (lf 10189557213198) (lf 109267) (lf 109267)) (node (lf 6777925770117435480) (lf 26324532284) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 25443857) (lf 5921852599843864) (lf 25443857) (lf 25443857)) (node (lf 5624718865319612440) (lf 8741143242129472) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 6237280849675981850) (lf 13488899520532) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17695061950656))) (node (node (node (lf 5509637) (lf 202053) (lf 5509637) (lf 5509637)) (node (lf 15966585309320) (lf 7470927861274654) (lf 15966585309320) (lf 15966585309320)) (node (lf 5840189336935760900) (lf 28366106672) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64869095) (lf 13491315439654) (lf 64869095) (lf 64869095))) (node (node (lf 40705675) (lf 213375) (lf 40705675) (lf 40705675)) (node (lf 23802498703) (lf 8949360036965416) (lf 23802498703) (lf 23802498703)) (node (lf 53843653) (lf 7329775102217224) (lf 53843653) (lf 53843653)) (node (lf 32138698415) (lf 16241447172144) (lf 32138698415) (lf 32138698415))) (node (node (lf 8139287) (lf 23099103248) (lf 8139287) (lf 8139287)) (node (lf 15718443557) (lf 8953896327770158) (lf 15718443557) (lf 15718443557)) (node (lf 16796195850388) (lf 8174475721856014) (lf 16796195850388) (lf 16796195850388)) (node (lf 17144231350488) (lf 16795500060732) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 5263726380768838660) (lf 6766964731039768) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17205014647962) (lf 34145369166) (lf 17205014647962) (lf 17205014647962)) (node (lf 65119) (lf 8174203796737060) (lf 65119) (lf 65119)) (lf 197903))) (node (node (node (lf 69127) (lf 213335) (lf 69127) (lf 69127)) (node (lf 16105367754378) (lf 24469072926) (lf 16105367754378) (lf 16105367754378)) (node (lf 54365831) (lf 29977246770) (lf 54365831) (lf 54365831)) (node (lf 12674634408300584) (lf 8174891796815914) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 4865508142411944966) (lf 22566168616) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8737021457) (lf 33330098216) (lf 8737021457) (lf 8737021457)) (node (lf 28105870991) (lf 8174887233413128) (lf 28105870991) (lf 28105870991)) (node (lf 16271074869) (lf 14317562916914) (lf 16271074869) (lf 16271074869))) (node (node (lf 14955017) (lf 30089963536) (lf 14955017) (lf 14955017)) (node (lf 5588619561984091158) (lf 7894105623393334) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114327) (lf 7331837491841038) (lf 114327) (lf 114327)) (node (lf 65923821) (lf 16248963387454) (lf 65923821) (lf 65923821))) (node (node (lf 31050257063) (lf 23393754136) (lf 31050257063) (lf 31050257063)) (node (lf 17062723119) (lf 15348102881294) (lf 17062723119) (lf 17062723119)) (node (lf 54885) (lf 8315628480913444) (lf 54885) (lf 54885)) (lf 204069))) (node (node (node (lf 6977933276680327) (lf 199017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45438629) (lf 8738939655454750) (lf 45438629) (lf 45438629)) (node (lf 31325523653) (lf 34393341500) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 16240641865770) (lf 29152811) (lf 29152811))) (node (node (lf 14179607584390) (lf 11565283684368) (lf 14179607584390) (lf 14179607584390)) (node (lf 25816292520) (lf 8738529217639468) (lf 25816292520) (lf 25816292520)) (node (lf 13040392777) (lf 16785836374024) (lf 13040392777) (lf 13040392777)) (node (lf 65400563) (lf 27938289720) (lf 65400563) (lf 65400563))) (node (node (lf 49102491) (lf 17068231524368) (lf 49102491) (lf 49102491)) (node (lf 16255315497) (lf 26892341306) (lf 16255315497) (lf 16255315497)) (node (lf 65385173) (lf 6204151675507732) (lf 65385173) (lf 65385173)) (lf 17626476174558)) (node (node (lf 7663276583) (lf 7472301445513240) (lf 7663276583) (lf 7663276583)) (node (lf 8740698673) (lf 28362960932) (lf 8740698673) (lf 8740698673)) (node (lf 124611) (lf 14315683870756) (lf 124611) (lf 124611)) (lf 212269)))) (node (node (node (node (lf 69253) (lf 203069) (lf 69253) (lf 69253)) (node (lf 23800925833) (lf 7470652983365662) (lf 23800925833) (lf 23800925833)) (node (lf 67207856) (lf 28364535850) (lf 67207856) (lf 67207856)) (node (lf 64342725) (lf 6907841538446374) (lf 64342725) (lf 64342725))) (node (node (lf 13764332424324) (lf 211321) (lf 13764332424324) (lf 13764332424324)) (node (lf 6319525391) (lf 23397948456) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 11288262494216) (lf 54368971) (lf 54368971)) (node (lf 62245549) (lf 12255703884848) (lf 62245549) (lf 62245549))) (node (node (lf 11422413333) (lf 15414394371088) (lf 11422413333) (lf 11422413333)) (node (lf 7664330261) (lf 25815449646) (lf 7664330261) (lf 7664330261)) (node (lf 109141) (lf 11289067800590) (lf 109141) (lf 109141)) (node (lf 6777925770114281528) (lf 31972686908) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 25461273) (lf 6555171302161432) (lf 25461273) (lf 25461273)) (node (lf 8202774059) (lf 27432884296) (lf 8202774059) (lf 8202774059)) (node (lf 108235) (lf 16375128553492) (lf 108235) (lf 108235)) (lf 201987))) (node (node (node (lf 18098693) (lf 213321) (lf 18098693) (lf 18098693)) (node (lf 5372023466279846922) (lf 6415534129699870) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28641168005) (lf 14526162438192) (lf 28641168005) (lf 28641168005)) (node (lf 62770887) (lf 16377544472614) (lf 62770887) (lf 62770887))) (node (node (lf 53302923) (lf 221567) (lf 53302923) (lf 53302923)) (node (lf 32123999911) (lf 7050091124785192) (lf 32123999911) (lf 32123999911)) (node (lf 62235341) (lf 11700579357704) (lf 62235341) (lf 62235341)) (node (lf 16455422287022) (lf 14317294484528) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 41759383) (lf 14041878648848) (lf 41759383) (lf 41759383)) (node (lf 15719492117) (lf 17066889342004) (lf 15719492117) (lf 15719492117)) (node (lf 60951) (lf 12251141530638) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 16798721298492) (lf 33355323) (lf 33355323))) (node (node (lf 23129574020) (lf 8948395816800280) (lf 23129574020) (lf 23129574020)) (node (lf 8740170285) (lf 34150087776) (lf 8740170285) (lf 8740170285)) (node (lf 130783) (lf 11704338502692) (lf 130783) (lf 130783)) (lf 205077))) (node (node (node (lf 18616839) (lf 212315) (lf 18616839) (lf 18616839)) (node (lf 14642600491) (lf 7190414955148318) (lf 14642600491) (lf 14642600491)) (node (lf 9816541705) (lf 58489916) (lf 9816541705) (lf 9816541705)) (node (lf 33481411273) (lf 12254899627050) (lf 33481411273) (lf 33481411273))) (node (node (lf 4866635143709463558) (lf 13426112888876) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8737018385) (lf 23398997036) (lf 8737018385) (lf 8737018385)) (node (lf 8389164252632262) (lf 7330599735944200) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 13096641922902068) (lf 13492926052402) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14863981684872) (lf 15417615608848) (lf 14863981684872) (lf 14863981684872)) (node (lf 33065624742) (lf 8738942876680246) (lf 33065624742) (lf 33065624742)) (node (lf 8670640303869078) (lf 5992633124538388) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65661164) (lf 8601230923323460) (lf 65661164) (lf 65661164))) (node (node (lf 31052357287) (lf 15413589075992) (lf 31052357287) (lf 31052357287)) (node (lf 17062196791) (lf 28357196814) (lf 17062196791) (lf 17062196791)) (node (lf 52803) (lf 7330603494040612) (lf 52803) (lf 52803)) (lf 200999))) (node (node (node (lf 9804456457) (lf 209257) (lf 9804456457) (lf 9804456457)) (node (lf 31856089765) (lf 27690310686) (lf 31856089765) (lf 31856089765)) (node (lf 31327621829) (lf 16385220598864) (lf 31327621829) (lf 31327621829)) (node (lf 62248651) (lf 13491852311594) (lf 62248651) (lf 62248651))) (node (node (lf 12853775) (lf 13214557417488) (lf 12853775) (lf 12853775)) (node (lf 7933290003) (lf 27425544236) (lf 7933290003) (lf 7933290003)) (node (lf 11827525788405776) (lf 16373517941768) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 66973427) (lf 32779565112) (lf 66973427) (lf 66973427))) (node (node (lf 78996) (lf 17069305270288) (lf 78996) (lf 78996)) (node (lf 16257413685) (lf 30113579066) (lf 16257413685) (lf 16257413685)) (node (lf 59093657) (lf 8385582761268244) (lf 59093657) (lf 59093657)) (lf 17347441217)) (node (node (lf 14107824679) (lf 8950045084254232) (lf 14107824679) (lf 14107824679)) (node (lf 17071673) (lf 29973576740) (lf 17071673) (lf 17071673)) (node (lf 30724709) (lf 16789594470436) (lf 30724709) (lf 30724709)) (lf 208177)))) (node (node (node (node (lf 71303) (lf 205119) (lf 71303) (lf 71303)) (node (lf 31319216805) (lf 6133921711937566) (lf 31319216805) (lf 31319216805)) (node (lf 35395) (lf 14527771484202) (lf 35395) (lf 35395)) (node (lf 118375) (lf 12116923801638) (lf 118375) (lf 118375))) (node (node (lf 13766483841668) (lf 217465) (lf 13766483841668) (lf 13766483841668)) (node (lf 14910510607) (lf 13766462826536) (lf 14910510607) (lf 14910510607)) (node (lf 8247326714725514) (lf 7329637663262728) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074804303) (lf 15966568214576) (lf 17074804303) (lf 17074804303))) (node (node (lf 40184467) (lf 11979749609488) (lf 40184467) (lf 40184467)) (node (lf 15719492147) (lf 27426068526) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523140) (lf 8174063404992526) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34559356649) (lf 15969252575292) (lf 34559356649) (lf 34559356649))) (node (node (lf 22051) (lf 7469964983286808) (lf 22051) (lf 22051)) (node (lf 5660817894048293914) (lf 33338486856) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 104091) (lf 8599300335509524) (lf 104091) (lf 104091)) (lf 218023))) (node (node (node (lf 43324037) (lf 210255) (lf 43324037) (lf 43324037)) (node (lf 25144153739) (lf 23395327006) (lf 25144153739) (lf 25144153739)) (node (lf 8036082504795268) (lf 15971284734000) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 8317003138893862) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 105093) (lf 34320) (lf 105093) (lf 105093)) (node (lf 16378903745702) (lf 26887622696) (lf 16378903745702) (lf 16378903745702)) (node (lf 14919441935) (lf 8174474916549640) (lf 14919441935) (lf 14919441935)) (node (lf 30729779) (lf 8317004481071152) (lf 30729779) (lf 30729779))) (node (node (lf 48049811) (lf 12530312829968) (lf 48049811) (lf 48049811)) (node (lf 8470687283) (lf 17068231524404) (lf 8470687283) (lf 8470687283)) (node (lf 111303) (lf 14312731080718) (lf 111303) (lf 111303)) (node (lf 128699) (lf 17623895038012) (lf 128699) (lf 128699))) (node (node (lf 30646815364) (lf 7048714587756568) (lf 30646815364) (lf 30646815364)) (node (lf 8740697655) (lf 15348101308424) (lf 8740697655) (lf 8740697655)) (node (lf 6345578553394901072) (lf 8315216164049956) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 220441))) (node (node (node (lf 37556871) (lf 213345) (lf 37556871) (lf 37556871)) (node (lf 8200149541) (lf 25005945886) (lf 8200149541) (lf 8200149541)) (node (lf 10890807817) (lf 31703737916) (lf 10890807817) (lf 10890807817)) (node (lf 17073763371208) (lf 14316489175082) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 23529856647) (lf 99892) (lf 23529856647) (lf 23529856647)) (node (lf 10700453750263824) (lf 45115436) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 8389164117101710) (lf 16236078460936) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65399525) (lf 16791473518642) (lf 65399525) (lf 65399525))) (node (node (lf 29031213192) (lf 15418152481808) (lf 29031213192) (lf 29031213192)) (node (lf 8739122741) (lf 30112530486) (lf 8739122741) (lf 8739122741)) (node (lf 31765077) (lf 11289874155540) (lf 31765077) (lf 31765077)) (lf 6886012574028577854)) (node (node (lf 15828877659782) (lf 7893826718952472) (lf 15828877659782) (lf 15828877659782)) (node (lf 8470158879) (lf 14523470733332) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 22027989028) (lf 120549) (lf 120549)) (lf 208167))) (node (node (node (lf 4758337232222555140) (lf 207213) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 89647) (lf 30106239006) (lf 89647) (lf 89647)) (node (lf 31329723081) (lf 16799286225004) (lf 31329723081) (lf 31329723081)) (node (lf 62772907) (lf 7331841249937450) (lf 62772907) (lf 62772907))) (node (node (lf 21242377) (lf 17062862794768) (lf 21242377) (lf 21242377)) (node (lf 5516420955041973266) (lf 33331146796) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253882057) (lf 8317823746088968) (lf 30253882057) (lf 30253882057)) (node (lf 64868023) (lf 16244131530808) (lf 64868023) (lf 64868023))) (node (node (lf 29838095510) (lf 54041616) (lf 29838095510) (lf 29838095510)) (node (lf 8739115545) (lf 7895069038252096) (lf 8739115545) (lf 8739115545)) (node (lf 48733) (lf 12251946837012) (lf 48733) (lf 48733)) (lf 67501793)) (node (node (lf 14105727525) (lf 8950594840072216) (lf 14105727525) (lf 14105727525)) (node (lf 8740172337) (lf 16247770109988) (lf 8740172337) (lf 8740172337)) (node (lf 28625477) (lf 8176265381054500) (lf 28625477) (lf 28625477)) (lf 205107))))) (node (node (node (node (node (lf 5637) (lf 219447) (lf 5637) (lf 5637)) (node (lf 14107828777) (lf 8741137873420312) (lf 14107828777) (lf 14107828777)) (node (lf 33849917) (lf 28363487270) (lf 33849917) (lf 33849917)) (node (lf 62247653) (lf 8319476771639332) (lf 62247653) (lf 62247653))) (node (node (lf 27017941639) (lf 205711) (lf 27017941639) (lf 27017941639)) (node (lf 8468586023) (lf 11842312230952) (lf 8468586023) (lf 8468586023)) (node (lf 8177095005538440) (lf 7328125834763272) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12814616116631596) (lf 9021515756511274) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 39660179) (lf 21220047888) (lf 39660179) (lf 39660179)) (node (lf 25012299410) (lf 7893829671742510) (lf 25012299410) (lf 25012299410)) (node (lf 30119664840) (lf 9023160460562440) (lf 30119664840) (lf 30119664840)) (node (lf 17345866297) (lf 16248963387448) (lf 17345866297) (lf 17345866297))) (node (node (lf 17055257) (lf 17484844941328) (lf 17055257) (lf 17055257)) (node (lf 5624718865320142888) (lf 7895893671979072) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 42523) (lf 14313536385044) (lf 42523) (lf 42523)) (lf 67498689))) (node (node (node (lf 99987) (lf 222127) (lf 99987) (lf 99987)) (node (lf 8174891678910600) (lf 7048715393062942) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 11428729413) (lf 16795916888106) (lf 11428729413) (lf 11428729413)) (node (lf 31247911) (lf 15965226037286) (lf 31247911) (lf 31247911))) (node (node (lf 79499) (lf 213919) (lf 79499) (lf 79499)) (node (lf 23802500775) (lf 6556822717099048) (lf 23802500775) (lf 23802500775)) (node (lf 11688645606021700) (lf 5992768952880136) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288293551) (lf 13492657616944) (lf 34288293551) (lf 34288293551))) (node (node (lf 55913093) (lf 44060688) (lf 55913093) (lf 55913093)) (node (lf 8202250773) (lf 8952247060316206) (lf 8202250773) (lf 8202250773)) (node (lf 16796599297220) (lf 8314938333350926) (lf 16796599297220) (lf 16796599297220)) (node (lf 9024343486091480) (lf 15970863194172) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5262036981152760836) (lf 6133646028722200) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 33603544234) (lf 34144844876) (lf 33603544234) (lf 33603544234)) (node (lf 24422989) (lf 11429460593700) (lf 24422989) (lf 24422989)) (lf 201993))) (node (node (node (lf 43330181) (lf 217429) (lf 43330181) (lf 43330181)) (node (lf 16105367754923) (lf 6556821374921758) (lf 16105367754923) (lf 16105367754923)) (node (lf 60658375) (lf 16795918460976) (lf 60658375) (lf 60658375)) (node (lf 12673603213496360) (lf 12117461196842) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10611335695) (lf 13423424854046) (lf 10611335695) (lf 10611335695)) (node (lf 90673) (lf 27692932136) (lf 90673) (lf 90673)) (node (lf 28105873095) (lf 12112897794056) (lf 28105873095) (lf 28105873095)) (node (lf 8813030826419378) (lf 9023440707180592) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6564361) (lf 24441808912) (lf 6564361) (lf 6564361)) (node (lf 8470154775) (lf 65073204) (lf 8470154775) (lf 8470154775)) (node (lf 108183) (lf 17611278546958) (lf 108183) (lf 108183)) (node (lf 65918651) (lf 16244131530814) (lf 65918651) (lf 65918651))) (node (node (lf 5299825684776764422) (lf 8948670694709272) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695583) (lf 16246152157192) (lf 8740695583) (lf 8740695583)) (node (lf 34418834640) (lf 12116655890468) (lf 34418834640) (lf 34418834640)) (lf 198949))) (node (node (node (lf 43851399) (lf 200035) (lf 43851399) (lf 43851399)) (node (lf 23801976485) (lf 7472302250819614) (lf 23801976485) (lf 23801976485)) (node (lf 5912387943877872708) (lf 32804497468) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 120427) (lf 13491852310570) (lf 120427) (lf 120427))) (node (node (lf 14177456166022) (lf 65111672) (lf 14177456166022) (lf 14177456166022)) (node (lf 25950509737) (lf 8949360573836332) (lf 25950509737) (lf 25950509737)) (node (lf 13040393801) (lf 15961199507464) (lf 13040393801) (lf 13040393801)) (node (lf 31780407) (lf 9023990731434034) (lf 31780407) (lf 31780407))) (node (node (lf 95899) (lf 14182002491408) (lf 95899) (lf 95899)) (node (lf 8739122713) (lf 7894518477127738) (lf 8739122713) (lf 8739122713)) (node (lf 31765017) (lf 9018489146722324) (lf 31765017) (lf 31765017)) (lf 9024756340350174)) (node (node (lf 7661178405) (lf 25004373016) (lf 7661178405) (lf 7661178405)) (node (lf 5733016363415923758) (lf 15347303339044) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 118467) (lf 17614231334948) (lf 118467) (lf 118467)) (lf 204075)))) (node (node (node (node (lf 9735) (lf 205113) (lf 9735) (lf 9735)) (node (lf 23800925861) (lf 6555859302240286) (lf 23800925861) (lf 23800925861)) (node (lf 33849905) (lf 15348110221354) (lf 33849905) (lf 33849905)) (node (lf 64346853) (lf 9023988852385828) (lf 64346853) (lf 64346853))) (node (node (lf 27022135941) (lf 205173) (lf 27022135941) (lf 27022135941)) (node (lf 14914708015) (lf 6415535471877160) (lf 14914708015) (lf 14914708015)) (node (lf 104011) (lf 5851894024521736) (lf 104011) (lf 104011)) (node (lf 62248653) (lf 8390121199556650) (lf 62248653) (lf 62248653))) (node (node (lf 47003283) (lf 13765120637968) (lf 47003283) (lf 47003283)) (node (lf 16655125669522) (lf 8949635720180782) (lf 16655125669522) (lf 16655125669522)) (node (lf 108227) (lf 8313701382760462) (lf 108227) (lf 108227)) (node (lf 6777925770117435448) (lf 27938290748) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 25461279) (lf 6062590089247768) (lf 25461279) (lf 25461279)) (node (lf 95803) (lf 8952249476235328) (lf 95803) (lf 95803)) (node (lf 114379) (lf 14313536387092) (lf 114379) (lf 114379)) (lf 197891))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 7931189803) (lf 23126890526) (lf 7931189803) (lf 7931189803)) (node (lf 28642218693) (lf 29976719408) (lf 28642218693) (lf 28642218693)) (node (lf 61198023) (lf 14315952306214) (lf 61198023) (lf 61198023))) (node (node (lf 44899979) (lf 215423) (lf 44899979) (lf 44899979)) (node (lf 32124526247) (lf 6768203829113896) (lf 32124526247) (lf 32124526247)) (node (lf 62233291) (lf 8174200038640648) (lf 62233291) (lf 62233291)) (node (lf 34288279215) (lf 16378886649904) (lf 34288279215) (lf 34288279215))) (node (node (lf 14430743) (lf 12530044393488) (lf 14430743) (lf 14430743)) (node (lf 15718443541) (lf 13218583964724) (lf 15718443541) (lf 15718443541)) (node (lf 48729) (lf 8315213211259918) (lf 48729) (lf 48729)) (node (lf 17625670865112) (lf 17620136927292) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 5263726381305709572) (lf 7892864646271000) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8740173365) (lf 30120394836) (lf 8740173365) (lf 8740173365)) (node (lf 48671) (lf 8314941286140964) (lf 48671) (lf 48671)) (lf 200975))) (node (node (node (lf 3936775) (lf 214359) (lf 3936775) (lf 3936775)) (node (lf 88621) (lf 8949358694788126) (lf 88621) (lf 88621)) (node (lf 8106588688450694) (lf 58488888) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412297) (lf 8315629286219818) (lf 33481412297) (lf 33481412297))) (node (node (lf 4866635141830415366) (lf 13424769657896) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8737020457) (lf 34135407656) (lf 8737020457) (lf 8737020457)) (node (lf 32132931215) (lf 8315624722817032) (lf 32132931215) (lf 32132931215)) (node (lf 15733664309) (lf 16791473516594) (lf 15733664309) (lf 15733664309))) (node (node (lf 5047131659050690568) (lf 26640) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24608853655) (lf 8949636793922614) (lf 24608853655) (lf 24608853655)) (node (lf 126663) (lf 8177087061991438) (lf 126663) (lf 126663)) (node (lf 67496685) (lf 16386939738174) (lf 67496685) (lf 67496685))) (node (node (lf 24606232199) (lf 12527360043032) (lf 24606232199) (lf 24606232199)) (node (lf 17062723103) (lf 28357193742) (lf 17062723103) (lf 17062723103)) (node (lf 58981) (lf 9019315927932964) (lf 58981) (lf 58981)) (lf 207141))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 31855040165) (lf 8950045889560606) (lf 31855040165) (lf 31855040165)) (node (lf 31327621831) (lf 34418262076) (lf 31327621831) (lf 31327621831)) (node (lf 28087851) (lf 16378081343530) (lf 28087851) (lf 28087851))) (node (node (lf 4464137) (lf 11840162639888) (lf 4464137) (lf 4464137)) (node (lf 25816291496) (lf 25814925356) (lf 25816291496) (lf 25816291496)) (node (lf 10891858449) (lf 17610473240584) (lf 10891858449) (lf 10891858449)) (node (lf 66974455) (lf 31165806648) (lf 66974455) (lf 66974455))) (node (node (lf 49100435) (lf 14045636759568) (lf 49100435) (lf 49100435)) (node (lf 16255315481) (lf 27429214266) (lf 16255315481) (lf 16255315481)) (node (lf 56994457) (lf 11702191019028) (lf 56994457) (lf 56994457)) (lf 17557085609182)) (node (node (lf 6587436553) (lf 7894513913724952) (lf 6587436553) (lf 6587436553)) (node (lf 17071677) (lf 29973573668) (lf 17071677) (lf 17071677)) (node (lf 16661580728514) (lf 15964957603876) (lf 16661580728514) (lf 16661580728514)) (lf 198961)))) (node (node (node (node (lf 71301) (lf 205117) (lf 71301) (lf 71301)) (node (lf 31319216807) (lf 7892865451577374) (lf 31319216807) (lf 31319216807)) (node (lf 131265) (lf 29975148586) (lf 131265) (lf 131265)) (node (lf 64342693) (lf 8174478943081510) (lf 64342693) (lf 64342693))) (node (node (lf 13766479907972) (lf 213369) (lf 13766479907972) (lf 13766479907972)) (node (lf 14910510631) (lf 8948810281147432) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 11288263542792) (lf 61709003) (lf 61709003)) (node (lf 62233261) (lf 12255704933424) (lf 62233261) (lf 62233261))) (node (node (lf 9714463336047620) (lf 41434128) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15718443571) (lf 8738941802938414) (lf 15718443571) (lf 15718443571)) (node (lf 15727897157) (lf 11289068849166) (lf 15727897157) (lf 15727897157)) (node (lf 6777925769845846072) (lf 32779566140) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 25461265) (lf 6766277536267288) (lf 25461265) (lf 25461265)) (node (lf 8471209515) (lf 27701320776) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 16787446986772) (lf 128723) (lf 128723)) (lf 203659))) (node (node (node (lf 18106885) (lf 216393) (lf 18106885) (lf 18106885)) (node (lf 5372024291182003210) (lf 6556271619103774) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28642216581) (lf 15350796159024) (lf 28642216581) (lf 28642216581)) (node (lf 62770855) (lf 16789862905894) (lf 62770855) (lf 62770855))) (node (node (lf 88715) (lf 26216517648) (lf 88715) (lf 88715)) (node (lf 32123999887) (lf 7472303592996904) (lf 32123999887) (lf 32123999887)) (node (lf 62233285) (lf 11700580406280) (lf 62233285) (lf 62233285)) (node (lf 17486886575278) (lf 16241447173168) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 40185479) (lf 45111312) (lf 40185479) (lf 40185479)) (node (lf 15717386773) (lf 14044563013684) (lf 15717386773) (lf 15717386773)) (node (lf 6165082517612825622) (lf 19074674702) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 130811) (lf 17623358165052) (lf 130811) (lf 130811))) (node (node (lf 30646816933) (lf 11840164747288) (lf 30646816933) (lf 30646816933)) (node (lf 11122667829094444) (lf 34156379256) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 114335) (lf 11704339026980) (lf 114335) (lf 114335)) (lf 206101))) (node (node (node (lf 10231303) (lf 218459) (lf 10231303) (lf 10231303)) (node (lf 8199099941) (lf 7260783699850270) (lf 8199099941) (lf 8199099941)) (node (lf 14114132551) (lf 28371355708) (lf 14114132551) (lf 14114132551)) (node (lf 33481411241) (lf 8315766725174314) (lf 33481411241) (lf 33481411241))) (node (node (lf 23529856651) (lf 13770112929836) (lf 23529856651) (lf 23529856651)) (node (lf 5478632320136138768) (lf 13217241786412) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 7825252091006094) (lf 18269368328) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 13096848483985460) (lf 14317562918962) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 29031214228) (lf 47737872) (lf 29031214228) (lf 29031214228)) (node (lf 33065624726) (lf 8950049110786102) (lf 33065624726) (lf 33065624726)) (node (lf 111193) (lf 6203739358644244) (lf 111193) (lf 111193)) (node (lf 67234028) (lf 8319482677219408) (lf 67234028) (lf 67234028))) (node (node (lf 31052353159) (lf 39872536) (lf 31052353159) (lf 31052353159)) (node (lf 8471207455) (lf 14527764144142) (lf 8471207455) (lf 8471207455)) (node (lf 58987) (lf 8597240898675748) (lf 58987) (lf 58987)) (lf 202023))) (node (node (node (lf 9808650761) (lf 199021) (lf 9808650761) (lf 9808650761)) (node (lf 62218925) (lf 8951007962242078) (lf 62218925) (lf 62218925)) (node (lf 28104297097) (lf 16797537462352) (lf 28104297097) (lf 28104297097)) (node (lf 62248619) (lf 14316489178154) (lf 62248619) (lf 62248619))) (node (node (lf 21242383) (lf 14039194284048) (lf 21242383) (lf 21242383)) (node (lf 5514450355327091730) (lf 27693980716) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105874121) (lf 7331836686534664) (lf 28105874121) (lf 28105874121)) (node (lf 64874167) (lf 34393323576) (lf 64874167) (lf 64874167))) (node (node (lf 81439) (lf 17481623703568) (lf 81439) (lf 81439)) (node (lf 7664325145) (lf 8952248670928954) (lf 7664325145) (lf 7664325145)) (node (lf 65385161) (lf 12114507882516) (lf 65385161) (lf 65385161)) (lf 17347428929)) (node (node (lf 14103629321) (lf 7895063669542936) (lf 14103629321) (lf 14103629321)) (node (lf 17331158585) (lf 14527769911332) (lf 17331158585) (lf 17331158585)) (node (lf 27576901) (lf 17614231336996) (lf 27576901) (lf 27576901)) (lf 197939)))) (node (node (node (node (lf 75399) (lf 209815) (lf 75399) (lf 75399)) (node (lf 31317117577) (lf 11840970053662) (lf 31317117577) (lf 31317117577)) (node (lf 101059) (lf 15352405205034) (lf 101059) (lf 101059)) (node (lf 29151847) (lf 7330466323521574) (lf 29151847) (lf 29151847))) (node (node (lf 71179) (lf 219513) (lf 71179) (lf 71179)) (node (lf 8468057615) (lf 14178781259816) (lf 8468057615) (lf 8468057615)) (node (lf 105037) (lf 8174062599686152) (lf 105037) (lf 105037)) (node (lf 17074789935) (lf 16241447170096) (lf 17074789935) (lf 17074789935))) (node (node (lf 55913107) (lf 12529507520528) (lf 55913107) (lf 55913107)) (node (lf 7126927893) (lf 27694505006) (lf 7126927893) (lf 7126927893)) (node (lf 6128138514200037396) (lf 8314800894396430) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34559355625) (lf 16244131530812) (lf 34559355625) (lf 34559355625))) (node (node (lf 26147) (lf 7892177451498520) (lf 26147) (lf 26147)) (node (lf 5660817894048289818) (lf 27702369356) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128667) (lf 8390118246766612) (lf 128667) (lf 128667)) (lf 220075))) (node (node (node (lf 51712645) (lf 216399) (lf 51712645) (lf 51712645)) (node (lf 31590275755) (lf 8948808938970142) (lf 31590275755) (lf 31590275755)) (node (lf 8036632260609156) (lf 15972895346736) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 8177090283216934) (lf 119401) (lf 119401))) (node (node (lf 105133) (lf 99856) (lf 105133) (lf 105133)) (node (lf 8385998717799566) (lf 8739490753450024) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14918915599) (lf 8315212405953544) (lf 14918915599) (lf 14918915599)) (node (lf 65923827) (lf 8177091625394224) (lf 65923827) (lf 65923827))) (node (node (lf 41758343) (lf 13217510218768) (lf 41758343) (lf 41758343)) (node (lf 7664854567) (lf 52465716) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 15962004813838) (lf 126681) (lf 126681)) (node (lf 66975475) (lf 16799526607932) (lf 66975475) (lf 66975475))) (node (node (lf 5298136284355380230) (lf 7189452077160472) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697647) (lf 28355622920) (lf 8740697647) (lf 8740697647)) (node (lf 34553049809) (lf 9018903611069476) (lf 34553049809) (lf 34553049809)) (lf 210207))) (node (node (node (lf 39654023) (lf 215393) (lf 39654023) (lf 39654023)) (node (lf 14642600485) (lf 8949633572697118) (lf 14642600485) (lf 14642600485)) (node (lf 14116229701) (lf 31730751548) (lf 14116229701) (lf 14116229701)) (node (lf 17073763371176) (lf 15965762908202) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 27824823943) (lf 51211318) (lf 27824823943) (lf 27824823943)) (node (lf 10700453749739536) (lf 17065547163692) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 107089) (lf 17610473238536) (lf 107089) (lf 107089)) (node (lf 65399509) (lf 17616110385202) (lf 65399509) (lf 65399509))) (node (node (lf 15482395) (lf 48788496) (lf 15482395) (lf 15482395)) (node (lf 7664855593) (lf 8952248134058038) (lf 7664855593) (lf 7664855593)) (node (lf 25473609) (lf 11289874679828) (lf 25473609) (lf 25473609)) (lf 6885977045520137278)) (node (node (lf 15829951401606) (lf 24467500056) (lf 15829951401606) (lf 15829951401606)) (node (lf 17062194735) (lf 28358768660) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 14315683868708) (lf 124645) (lf 124645)) (lf 216361))) (node (node (node (lf 4758337233296296964) (lf 209261) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6589011495) (lf 8741138678726686) (lf 6589011495) (lf 6589011495)) (node (lf 31327621769) (lf 5780013451320328) (lf 31327621769) (lf 31327621769)) (node (lf 65918635) (lf 8176266186360874) (lf 65918635) (lf 65918635))) (node (node (lf 10884489737) (lf 17475181228048) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310408722) (lf 34136456236) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 15421268400328) (lf 8388192490790920) (lf 15421268400328) (lf 15421268400328)) (node (lf 8953906156129462) (lf 15970863194168) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 29838095502) (lf 15421642156048) (lf 29838095502) (lf 29838095502)) (node (lf 16257413673) (lf 26893914176) (lf 16257413673) (lf 16257413673)) (node (lf 47691) (lf 7330601346556948) (lf 47691) (lf 47691)) (lf 67501761)) (node (node (lf 7661177353) (lf 27420301336) (lf 7661177353) (lf 7661177353)) (node (lf 17070649) (lf 17620549042212) (lf 17070649) (lf 17070649)) (node (lf 28625445) (lf 8177090014781476) (lf 28625445) (lf 28625445)) (lf 212277))))) (node (node (node (node (node (lf 9733) (lf 220471) (lf 9733) (lf 9733)) (node (lf 14105727497) (lf 33325903896) (lf 14105727497) (lf 14105727497)) (node (lf 17068593) (lf 29974100006) (lf 17068593) (lf 17068593)) (node (lf 64344805) (lf 8390120394250276) (lf 64344805) (lf 64344805))) (node (node (lf 27022135943) (lf 209263) (lf 27022135943) (lf 27022135943)) (node (lf 6589009423) (lf 6556135522326568) (lf 6589009423) (lf 6589009423)) (node (lf 8177644761352328) (lf 8313288260590600) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 25028547090476) (lf 8319477576945706) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 40708755) (lf 12528165338128) (lf 40708755) (lf 40708755)) (node (lf 32529542323) (lf 8949360842271790) (lf 32529542323) (lf 32529542323)) (node (lf 30119663816) (lf 8390116636153864) (lf 30119663816) (lf 30119663816)) (node (lf 16271069753) (lf 16386939738168) (lf 16271069753) (lf 16271069753))) (node (node (lf 25443865) (lf 65073168) (lf 25443865) (lf 25443865)) (node (lf 5624718383880622104) (lf 28504533056) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 63051) (lf 16787446984724) (lf 63051) (lf 63051)) (lf 67486401))) (node (node (node (lf 13351210519684) (lf 198981) (lf 13351210519684) (lf 13351210519684)) (node (lf 15965644998792) (lf 7189452882466846) (lf 15965644998792) (lf 15965644998792)) (node (lf 5840188786643076100) (lf 17620550615082) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27037223) (lf 16240104992806) (lf 27037223) (lf 27037223))) (node (node (lf 87691) (lf 210303) (lf 87691) (lf 87691)) (node (lf 23802500751) (lf 6767928951204904) (lf 23802500751) (lf 23802500751)) (node (lf 31864494795) (lf 6203875186985992) (lf 31864494795) (lf 31864494795)) (node (lf 34288291535) (lf 14317294483504) (lf 34288291535) (lf 34288291535))) (node (node (lf 14588969297028) (lf 17065010286608) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719494197) (lf 33331671086) (lf 15719494197) (lf 15719494197)) (node (lf 14872050501780) (lf 6204150870201358) (lf 14872050501780) (lf 14872050501780)) (node (lf 17625670871272) (lf 16245742149692) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 5263726381306497570) (lf 11565286838296) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33603544218) (lf 28508203086) (lf 33603544218) (lf 33603544218)) (node (lf 49759) (lf 11429461117988) (lf 49759) (lf 49759)) (lf 206089))) (node (node (node (lf 51718789) (lf 221525) (lf 51718789) (lf 51718789)) (node (lf 16103756617354) (lf 6767927609027614) (lf 16103756617354) (lf 16103756617354)) (node (lf 52792967) (lf 17620552187952) (lf 52792967) (lf 52792967)) (node (lf 6489412817325690920) (lf 6908254392180778) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10615529999) (lf 15419376713758) (lf 10615529999) (lf 10615529999)) (node (lf 6589012497) (lf 8951009304419368) (lf 6589012497) (lf 6589012497)) (node (lf 32132931275) (lf 6908249828777992) (lf 32132931275) (lf 32132931275)) (node (lf 125557) (lf 23906512946) (lf 125557) (lf 125557))) (node (node (lf 14955029) (lf 25786607632) (lf 14955029) (lf 14955029)) (node (lf 5586648824694721558) (lf 66649140) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 114375) (lf 16236883770382) (lf 114375) (lf 114375)) (node (lf 67499765) (lf 16245742149694) (lf 67499765) (lf 67499765))) (node (node (lf 24607806119) (lf 6415533324393496) (lf 24607806119) (lf 24607806119)) (node (lf 17062723127) (lf 14522663851022) (lf 17062723127) (lf 17062723127)) (node (lf 17622443339984) (lf 7330466055086116) (lf 17622443339984) (lf 17622443339984)) (lf 199973))) (node (node (node (lf 43855495) (lf 202083) (lf 43855495) (lf 43855495)) (node (lf 46488235) (lf 7894514719031326) (lf 46488235) (lf 46488235)) (node (lf 5911824443228325896) (lf 34393335356) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29153899) (lf 14316489177130) (lf 29153899) (lf 29153899))) (node (node (lf 14179603649670) (lf 66684542) (lf 14179603649670) (lf 14179603649670)) (node (lf 23802239144) (lf 6768204365984812) (lf 23802239144) (lf 23802239144)) (node (lf 10892382737) (lf 16236078462984) (lf 10892382737) (lf 10892382737)) (node (lf 31254071) (lf 16283704) (lf 31254071) (lf 31254071))) (node (node (lf 41760403) (lf 15418957791248) (lf 41760403) (lf 41760403)) (node (lf 16257413687) (lf 25818595386) (lf 16257413687) (lf 16257413687)) (node (lf 59093717) (lf 11427313110036) (lf 59093717) (lf 59093717)) (lf 17626477227230)) (node (node (lf 5513169417) (lf 7050088977301528) (lf 5513169417) (lf 5513169417)) (node (lf 98881) (lf 14523474927652) (lf 98881) (lf 98881)) (node (lf 124651) (lf 22027991076) (lf 124651) (lf 124651)) (lf 207147)))) (node (node (node (node (lf 34323) (lf 212283) (lf 34323) (lf 34323)) (node (lf 22726658697) (lf 6766965536346142) (lf 22726658697) (lf 22726658697)) (node (lf 5769115597764849712) (lf 14523744937002) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 62245573) (lf 11704605889574) (lf 62245573) (lf 62245573))) (node (node (lf 27022144137) (lf 207221) (lf 27022144137) (lf 27022144137)) (node (lf 14911036943) (lf 6556272961281064) (lf 14911036943) (lf 14911036943)) (node (lf 20748875) (lf 5992631513925640) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 8601227433662506) (lf 62248621) (lf 62248621))) (node (node (lf 7400970914441363) (lf 14039999593488) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8202250803) (lf 7261198164197422) (lf 8202250803) (lf 8202250803)) (node (lf 124627) (lf 5851894829828110) (lf 124627) (lf 124627)) (node (lf 6777925770117427256) (lf 31165807676) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 17052177) (lf 6132958833949720) (lf 17052177) (lf 17052177)) (node (lf 8471737907) (lf 33336389696) (lf 8471737907) (lf 8471737907)) (node (lf 128735) (lf 15962810120212) (lf 128735) (lf 128735)) (lf 199555))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 5370334616419582986) (lf 8737565265909790) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 27567426181) (lf 28366108720) (lf 27567426181) (lf 27567426181)) (node (lf 61197991) (lf 15965226039334) (lf 61197991) (lf 61197991))) (node (node (lf 53288587) (lf 217471) (lf 53288587) (lf 53288587)) (node (lf 32124526223) (lf 7894103744345128) (lf 32124526223) (lf 32124526223)) (node (lf 31864494789) (lf 8314937528044552) (lf 31864494789) (lf 31864494789)) (node (lf 17486886587598) (lf 16791205083184) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14433815) (lf 12804923349008) (lf 14433815) (lf 14433815)) (node (lf 8201194005) (lf 15417615608884) (lf 8201194005) (lf 8201194005)) (node (lf 61017) (lf 12113702576142) (lf 61017) (lf 61017)) (node (lf 17625670340824) (lf 16248963387452) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 23264053893) (lf 22588444696) (lf 23264053893) (lf 23264053893)) (node (lf 8740173357) (lf 34146942036) (lf 8740173357) (lf 8740173357)) (node (lf 115423) (lf 6204153822991396) (lf 115423) (lf 115423)) (lf 203023))) (node (node (node (lf 6033927) (lf 217431) (lf 6033927) (lf 6033927)) (node (lf 6588487205) (lf 6768202486936606) (lf 6588487205) (lf 6588487205)) (node (lf 102985) (lf 58489912) (lf 102985) (lf 102985)) (node (lf 33481412265) (lf 8597104265027626) (lf 33481412265) (lf 33481412265))) (node (node (lf 4866635143709728266) (lf 13770111881256) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 6588486161) (lf 6556273498151980) (lf 6588486161) (lf 6588486161)) (node (lf 32132404879) (lf 8385993467518984) (lf 32132404879) (lf 32132404879)) (node (lf 16271059509) (lf 17616110383154) (lf 16271059509) (lf 16271059509))) (node (node (lf 20574972553) (lf 12806265531408) (lf 20574972553) (lf 20574972553)) (node (lf 33199842983) (lf 7894517940256822) (lf 33199842983) (lf 33199842983)) (node (lf 102039) (lf 8317824551395342) (lf 102039) (lf 102039)) (node (lf 67237108) (lf 8317831799152708) (lf 67237108) (lf 67237108))) (node (node (lf 31052354215) (lf 13214557431832) (lf 31052354215) (lf 31052354215)) (node (lf 8471211567) (lf 28357195790) (lf 8471211567) (lf 8471211567)) (node (lf 54887) (lf 12254093272100) (lf 54887) (lf 54887)) (lf 208165))) (node (node (node (lf 9802355207) (lf 202089) (lf 9802355207) (lf 9802355207)) (node (lf 62216875) (lf 26885001246) (lf 62216875) (lf 62216875)) (node (lf 28104298121) (lf 15352412020804) (lf 28104298121) (lf 28104298121)) (node (lf 62773995) (lf 16790399776810) (lf 62773995) (lf 62773995))) (node (node (lf 6581132809) (lf 20414738448) (lf 6581132809) (lf 6581132809)) (node (lf 91699) (lf 26888671276) (lf 91699) (lf 91699)) (node (lf 13040392721) (lf 14311925775368) (lf 13040392721) (lf 13040392721)) (node (lf 65400551) (lf 31703726136) (lf 65400551) (lf 65400551))) (node (node (lf 49100427) (lf 15420031537168) (lf 49100427) (lf 49100427)) (node (lf 8739121705) (lf 27697650746) (lf 8739121705) (lf 8739121705)) (node (lf 59093705) (lf 11702191543316) (lf 59093705) (lf 59093705)) (lf 131713)) (node (node (lf 14105727527) (lf 25809682456) (lf 14105727527) (lf 14105727527)) (node (lf 17331158589) (lf 28362962980) (lf 17331158589) (lf 17331158589)) (node (lf 117349) (lf 16239836559396) (lf 117349) (lf 117349)) (lf 201009)))) (node (node (node (node (lf 75397) (lf 201023) (lf 75397) (lf 75397)) (node (lf 31317118601) (lf 22590017566) (lf 31317118601) (lf 31317118601)) (node (lf 67207856) (lf 28364536874) (lf 67207856) (lf 67207856)) (node (lf 60132005) (lf 8315216432485414) (lf 60132005) (lf 60132005))) (node (node (lf 7048439726935172) (lf 214393) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8468059663) (lf 12804386482216) (lf 8468059663) (lf 8468059663)) (node (lf 61710027) (lf 11288264067080) (lf 61710027) (lf 61710027)) (node (lf 16317982808236) (lf 23638077488) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9716666117399556) (lf 17063668104208) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8201201189) (lf 8950048037044270) (lf 8201201189) (lf 8201201189)) (node (lf 12504566293) (lf 11289069373454) (lf 12504566293) (lf 12504566293)) (node (lf 34559356661) (lf 34393324604) (lf 34559356661) (lf 34559356661))) (node (node (lf 18979) (lf 7047752515075096) (lf 18979) (lf 18979)) (node (lf 5658706694147429402) (lf 28506630216) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108187) (lf 17612083853332) (lf 108187) (lf 108187)) (lf 207763))) (node (node (node (lf 70277) (lf 212301) (lf 70277) (lf 70277)) (node (lf 25144679083) (lf 6767377853209630) (lf 25144679083) (lf 25144679083)) (node (lf 8036632798268098) (lf 14527773057072) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64868007) (lf 17614499772454) (lf 64868007) (lf 64868007))) (node (node (lf 105099) (lf 26217568272) (lf 105099) (lf 105099)) (node (lf 32123997839) (lf 7894516061208616) (lf 32123997839) (lf 32123997839)) (node (lf 16245767640260) (lf 11700580930568) (lf 16245767640260) (lf 16245767640260)) (node (lf 17486885526702) (lf 7331842055243824) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 48050839) (lf 17065547159568) (lf 48050839) (lf 48050839)) (node (lf 5552520258781471764) (lf 15418957791284) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 111315) (lf 19075201038) (lf 111315) (lf 111315)) (node (lf 128755) (lf 16386939738172) (lf 128755) (lf 128755))) (node (node (lf 15691170269828) (lf 6415395885439000) (lf 15691170269828) (lf 15691170269828)) (node (lf 11122667829094444) (lf 14522662278152) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 115297) (lf 7330053738222628) (lf 115297) (lf 115297)) (lf 211225))) (node (node (node (lf 10235399) (lf 207763) (lf 10235399) (lf 10235399)) (node (lf 14641550885) (lf 7471889933956126) (lf 14641550885) (lf 14641550885)) (node (lf 14112034313) (lf 28374507580) (lf 14112034313) (lf 14112034313)) (node (lf 31332864681) (lf 22832771114) (lf 31332864681) (lf 31332864681))) (node (node (lf 27824823947) (lf 51206188) (lf 27824823947) (lf 27824823947)) (node (lf 10700453750265896) (lf 13766999697452) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 8389164252632206) (lf 14311925772296) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65399539) (lf 15966836652082) (lf 65399539) (lf 65399539))) (node (node (lf 14863981684872) (lf 17479207775248) (lf 14863981684872) (lf 14863981684872)) (node (lf 16929599868054) (lf 26891292726) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473621) (lf 6274108103346196) (lf 25473621) (lf 25473621)) (node (lf 130687) (lf 8390129521055848) (lf 130687) (lf 130687))) (node (node (lf 12530342776454) (lf 17062862809112) (lf 12530342776454) (lf 12530342776454)) (node (lf 17062196783) (lf 15352397864974) (lf 17062196783) (lf 17062196783)) (node (lf 6381115388755739682) (lf 9019453366887460) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204071))) (node (node (node (lf 9808654857) (lf 200045) (lf 9808654857) (lf 9808654857)) (node (lf 62216869) (lf 7895889108576286) (lf 62216869) (lf 62216869)) (node (lf 31329718981) (lf 17620560576592) (lf 31329718981) (lf 31329718981)) (node (lf 65920747) (lf 15965762911274) (lf 65920747) (lf 65920747))) (node (node (lf 10884489743) (lf 15413589061648) (lf 10884489743) (lf 10884489743)) (node (lf 5516420955310679586) (lf 28499290156) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883085) (lf 8176261622958088) (lf 30253883085) (lf 30253883085)) (node (lf 66973415) (lf 27938290744) (lf 66973415) (lf 66973415))) (node (node (lf 16530959) (lf 15420568410128) (lf 16530959) (lf 16530959)) (node (lf 16255314473) (lf 33334816826) (lf 16255314473) (lf 16255314473)) (node (lf 56988313) (lf 8315626333429780) (lf 56988313) (lf 56988313)) (lf 17345856065)) (node (node (lf 7663276581) (lf 26883428376) (lf 7663276581) (lf 7663276581)) (node (lf 17071665) (lf 15352403632164) (lf 17071665) (lf 17071665)) (node (lf 27576869) (lf 16239836560420) (lf 27576869) (lf 27576869)) (lf 199987)))) (node (node (node (node (lf 99975) (lf 211265) (lf 99975) (lf 99975)) (node (lf 31319216777) (lf 6415396690745374) (lf 31319216777) (lf 31319216777)) (node (lf 102083) (lf 15971283161130) (lf 102083) (lf 102083)) (node (lf 31248999) (lf 8174891259944998) (lf 31248999) (lf 31248999))) (node (node (lf 11279883) (lf 221561) (lf 11279883) (lf 11279883)) (node (lf 14914706983) (lf 44066856) (lf 14914706983) (lf 14914706983)) (node (lf 14651005509) (lf 8314800089090056) (lf 14651005509) (lf 14651005509)) (node (lf 12886153764588590) (lf 16378886647856) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 40184453) (lf 12804386476048) (lf 40184453) (lf 40184453)) (node (lf 15717393957) (lf 8951010109725742) (lf 15717393957) (lf 15717393957)) (node (lf 6128983214411523092) (lf 8385169639098382) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34559355609) (lf 16381571008572) (lf 34559355609) (lf 34559355609))) (node (node (lf 84517) (lf 21246262296) (lf 84517) (lf 84517)) (node (lf 25145726619) (lf 28507678796) (lf 25145726619) (lf 25145726619)) (node (lf 17209720673434) (lf 5992772710976548) (lf 17209720673434) (lf 17209720673434)) (lf 222127))) (node (node (node (lf 76421) (lf 203089) (lf 76421) (lf 76421)) (node (lf 25144678027) (lf 13215362738206) (lf 25144678027) (lf 25144678027)) (node (lf 8036632797480068) (lf 16246162642992) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16267907625) (lf 8319477040074790) (lf 16267907625) (lf 16267907625))) (node (node (lf 27425576068) (lf 13422886408216) (lf 27425576068) (lf 27425576068)) (node (lf 16378903745678) (lf 8950596987555880) (lf 16378903745678) (lf 16378903745678)) (node (lf 6020685853485732934) (lf 8385581150655496) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64349875) (lf 8317829114798128) (lf 64349875) (lf 64349875))) (node (node (lf 48053911) (lf 15416541862928) (lf 48053911) (lf 48053911)) (node (lf 8470687271) (lf 17069305270324) (lf 8470687271) (lf 8470687271)) (node (lf 111255) (lf 16236883769358) (lf 111255) (lf 111255)) (node (lf 66975467) (lf 17624163474492) (lf 66975467) (lf 66975467))) (node (node (lf 5299825684777029154) (lf 7259820821862424) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697631) (lf 29966235656) (lf 8740697631) (lf 8740697631)) (node (lf 17622443339984) (lf 6274934884556836) (lf 17622443339984) (lf 17622443339984)) (lf 215327))) (node (node (node (lf 43848327) (lf 218465) (lf 43848327) (lf 43848327)) (node (lf 14645748269) (lf 7050089782607902) (lf 14645748269) (lf 14645748269)) (node (lf 11964549641) (lf 31703744060) (lf 11964549641) (lf 11964549641)) (node (lf 16042568028328) (lf 16240641863722) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27829018247) (lf 51213370) (lf 27829018247) (lf 27829018247)) (node (lf 23802501801) (lf 17477865596972) (lf 23802501801) (lf 23802501801)) (node (lf 10892384841) (lf 18269894664) (lf 10892384841) (lf 10892384841)) (node (lf 64342741) (lf 14317562919986) (lf 64342741) (lf 64342741))) (node (node (lf 81563) (lf 17479744648208) (lf 81563) (lf 81563)) (node (lf 7664855577) (lf 7050093540704314) (lf 7664855577) (lf 7664855577)) (node (lf 31769177) (lf 7329639273875476) (lf 31769177) (lf 31769177)) (lf 34560931575)) (node (node (lf 15829952974470) (lf 8738251655375896) (lf 15829952974470) (lf 15829952974470)) (node (lf 17062194719) (lf 14522132745252) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 15964957601828) (lf 117443) (lf 117443)) (lf 197931))) (node (node (node (lf 4758337233298133510) (lf 197999) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8468586027) (lf 8952244912832542) (lf 8468586027) (lf 8468586027)) (node (lf 31329718921) (lf 5991119685426184) (lf 31329718921) (lf 31329718921)) (node (lf 61707947) (lf 8598478654572586) (lf 61707947) (lf 61707947))) (node (node (lf 21258769) (lf 11566088993808) (lf 21258769) (lf 21258769)) (node (lf 25146779283) (lf 8953896059334700) (lf 25146779283) (lf 25146779283)) (node (lf 15421268400328) (lf 8599298724896776) (lf 15421268400328) (lf 15421268400328)) (node (lf 127609) (lf 16245742149688) (lf 127609) (lf 127609))) (node (node (lf 29838093454) (lf 55617552) (lf 29838093454) (lf 29838093454)) (node (lf 16257413657) (lf 7895343916161088) (lf 16257413657) (lf 16257413657)) (node (lf 63069) (lf 8597238751192084) (lf 63069) (lf 63069)) (lf 34560930497)) (node (node (lf 14107824677) (lf 27688737816) (lf 14107824677) (lf 14107824677)) (node (lf 17331157561) (lf 17622159654948) (lf 17331157561) (lf 17331157561)) (node (lf 30722629) (lf 8317827504185380) (lf 30722629) (lf 30722629)) (lf 210231))))) (node (node (node (node (node (lf 34309) (lf 198969) (lf 34309) (lf 34309)) (node (lf 14107824649) (lf 34131213336) (lf 14107824649) (lf 14107824649)) (node (lf 17331155505) (lf 15352404156454) (lf 17331155505) (lf 17331155505)) (node (lf 61196997) (lf 8601226628356132) (lf 61196997) (lf 61196997))) (node (node (lf 22722974341) (lf 218023) (lf 22722974341) (lf 22722974341)) (node (lf 14911036967) (lf 6767241756432424) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663880) (lf 10188751906824) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12814616116631596) (lf 8389846321647658) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 47000211) (lf 12803044293648) (lf 47000211) (lf 47000211)) (node (lf 32528492178) (lf 6768204634420270) (lf 32528492178) (lf 32528492178)) (node (lf 43603) (lf 5780426573490190) (lf 43603) (lf 43603)) (node (lf 17345860153) (lf 16799258171448) (lf 17345860153) (lf 17345860153))) (node (node (lf 17055249) (lf 66649104) (lf 17055249) (lf 17055249)) (node (lf 5624718865320136728) (lf 30115151936) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 63003) (lf 19880507412) (lf 63003) (lf 63003)) (lf 34559345345))) (node (node (node (lf 68101) (lf 200005) (lf 68101) (lf 68101)) (node (lf 15966585310344) (lf 7259821627168798) (lf 15966585310344) (lf 15966585310344)) (node (lf 5840189336398889988) (lf 17622161227818) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62771943) (lf 22296426534) (lf 62771943) (lf 62771943))) (node (node (lf 104075) (lf 211867) (lf 104075) (lf 104075)) (node (lf 32124526251) (lf 7893828866436136) (lf 32124526251) (lf 32124526251)) (node (lf 54893259) (lf 11425702497288) (lf 54893259) (lf 54893259)) (node (lf 34288291503) (lf 15966568216624) (lf 34288291503) (lf 34288291503))) (node (node (lf 77335) (lf 17477328719888) (lf 77335) (lf 77335)) (node (lf 7664323093) (lf 34136980526) (lf 7664323093) (lf 7664323093)) (node (lf 16796599297172) (lf 11701385712654) (lf 16796599297172) (lf 16796599297172)) (node (lf 17625670871256) (lf 16383181627452) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 5263725831013024772) (lf 6415121007530008) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33603540122) (lf 30118821966) (lf 33603540122) (lf 33603540122)) (node (lf 48719) (lf 7329778860313636) (lf 48719) (lf 48719)) (lf 208137))) (node (node (node (lf 51726981) (lf 210263) (lf 51726981) (lf 51726981)) (node (lf 16105367230090) (lf 7893827524258846) (lf 16105367230090) (lf 16105367230090)) (node (lf 60661447) (lf 17622162800688) (lf 60661447) (lf 60661447)) (node (lf 12674634408824872) (lf 7330466860392490) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 10615537167) (lf 51199006) (lf 10615537167) (lf 10615537167)) (node (lf 6589010449) (lf 30108860456) (lf 6589010449) (lf 6589010449)) (node (lf 28105873039) (lf 7330462296989704) (lf 28105873039) (lf 28105873039)) (node (lf 16271074901) (lf 23907037234) (lf 16271074901) (lf 16271074901))) (node (node (lf 7656974857) (lf 27669325840) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984091174) (lf 6768205708162102) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126687) (lf 16374323248142) (lf 126687) (lf 126687)) (node (lf 67499757) (lf 17620136927294) (lf 67499757) (lf 67499757))) (node (node (lf 23532490375) (lf 6767377047903256) (lf 23532490375) (lf 23532490375)) (node (lf 8740691487) (lf 14523469160462) (lf 8740691487) (lf 8740691487)) (node (lf 52837) (lf 8174890991509540) (lf 52837) (lf 52837)) (lf 202021))) (node (node (node (lf 52252295) (lf 209251) (lf 52252295) (lf 52252295)) (node (lf 31856089771) (lf 25811255326) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877872648) (lf 34415116348) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28628523) (lf 15965762910250) (lf 28628523) (lf 28628523))) (node (node (lf 14179607584394) (lf 10878086295568) (lf 14179607584394) (lf 14179607584394)) (node (lf 25816292524) (lf 25009615916) (lf 25816292524) (lf 25816292524)) (node (lf 13040393745) (lf 16373517940744) (lf 13040393745) (lf 13040393745)) (node (lf 33353271) (lf 26324531256) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 50364432) (lf 41760395) (lf 41760395)) (node (lf 7664849433) (lf 8950049647657018) (lf 7664849433) (lf 7664849433)) (node (lf 56994505) (lf 8314939138657300) (lf 56994505) (lf 56994505)) (lf 17626477223134)) (node (node (lf 14103629349) (lf 7190826466705432) (lf 14103629349) (lf 14103629349)) (node (lf 8740698681) (lf 15348108648484) (lf 8740698681) (lf 8740698681)) (node (lf 120515) (lf 13491047004196) (lf 120515) (lf 120515)) (lf 208171)))) (node (node (node (node (lf 4650039322884967428) (lf 198973) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31317118629) (lf 7259546749259806) (lf 31317118629) (lf 31317118629)) (node (lf 98992) (lf 28364533802) (lf 98992) (lf 98992)) (node (lf 62245541) (lf 11704606938150) (lf 62245541) (lf 62245541))) (node (node (lf 11565309168772) (lf 203659) (lf 11565309168772) (lf 11565309168772)) (node (lf 8468059687) (lf 7893279110618152) (lf 8468059687) (lf 8468059687)) (node (lf 20223499) (lf 6203737748031496) (lf 20223499) (lf 20223499)) (node (lf 62245581) (lf 9023439901874218) (lf 62245581) (lf 62245581))) (node (node (lf 76309) (lf 14589757504528) (lf 76309) (lf 76309)) (node (lf 7664330277) (lf 7894516866514990) (lf 7664330277) (lf 7664330277)) (node (lf 108179) (lf 5992632319232014) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 31703727164) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 25440785) (lf 10878092065816) (lf 25440785) (lf 25440785)) (node (lf 8471737899) (lf 34141699136) (lf 8471737899) (lf 8471737899)) (node (lf 114331) (lf 16237689075732) (lf 114331) (lf 114331)) (lf 201607))) (node (node (node (lf 9710085) (lf 211273) (lf 9710085) (lf 9710085)) (node (lf 5372024291182269986) (lf 8948671500015646) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 30791799493) (lf 29976721456) (lf 30791799493) (lf 30791799493)) (node (lf 64872167) (lf 16240104994854) (lf 64872167) (lf 64872167))) (node (node (lf 44906123) (lf 219519) (lf 44906123) (lf 44906123)) (node (lf 23533014671) (lf 8949634914874408) (lf 23533014671) (lf 23533014671)) (node (lf 54893253) (lf 6204150064894984) (lf 54893253) (lf 54893253)) (node (lf 17486886587566) (lf 17615841949744) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 40185491) (lf 13766999693328) (lf 40185491) (lf 40185491)) (node (lf 15719492133) (lf 47737908) (lf 15719492133) (lf 15719492133)) (node (lf 36375) (lf 8315625528123406) (lf 36375) (lf 36375)) (node (lf 33355379) (lf 16386402865212) (lf 33355379) (lf 33355379))) (node (node (lf 30781297317) (lf 8737289582694424) (lf 30781297317) (lf 30781297317)) (node (lf 8202775085) (lf 33344778336) (lf 8202775085) (lf 8202775085)) (node (lf 114383) (lf 11704337454116) (lf 114383) (lf 114383)) (lf 206095))) (node (node (node (lf 10228231) (lf 210267) (lf 10228231) (lf 10228231)) (node (lf 8200149547) (lf 7049677465744414) (lf 8200149547) (lf 8200149547)) (node (lf 14112034373) (lf 28374507576) (lf 14112034373) (lf 14112034373)) (node (lf 31333388969) (lf 9019316733239338) (lf 31333388969) (lf 31333388969))) (node (node (lf 4866635143709728262) (lf 51204136) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 8737020433) (lf 6767379732257836) (lf 8737020433) (lf 8737020433)) (node (lf 32132402831) (lf 12250336224264) (lf 32132402831) (lf 32132402831)) (node (lf 13096848487663668) (lf 23907039282) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 20574709896) (lf 13218583964688) (lf 20574709896) (lf 20574709896)) (node (lf 24608590998) (lf 25817546806) (lf 24608590998) (lf 24608590998)) (node (lf 126615) (lf 9021511998414862) (lf 126615) (lf 126615)) (node (lf 67237100) (lf 9021519246172228) (lf 67237100) (lf 67237100))) (node (node (lf 24607805063) (lf 13764315342872) (lf 24607805063) (lf 24607805063)) (node (lf 8471211551) (lf 29967808526) (lf 8471211551) (lf 8471211551)) (node (lf 58983) (lf 12254094320676) (lf 58983) (lf 58983)) (lf 197927))) (node (node (node (lf 5509489161) (lf 207209) (lf 5509489161) (lf 5509489161)) (node (lf 46488229) (lf 27421874206) (lf 46488229) (lf 46488229)) (node (lf 31325523593) (lf 16797534316612) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 17615036643370) (lf 65919723) (lf 65919723))) (node (node (lf 10876100105) (lf 12802238984208) (lf 10876100105) (lf 10876100105)) (node (lf 7933291059) (lf 8739491290320940) (lf 7933291059) (lf 7933291059)) (node (lf 13040390673) (lf 16236078464008) (lf 13040390673) (lf 13040390673)) (node (lf 65400503) (lf 31972685880) (lf 65400503) (lf 65400503))) (node (node (lf 79509) (lf 52465680) (lf 79509) (lf 79509)) (node (lf 8739121689) (lf 28502960186) (lf 8739121689) (lf 8739121689)) (node (lf 65389273) (lf 6907839122527252) (lf 65389273) (lf 65389273)) (lf 17347441249)) (node (node (lf 7661178377) (lf 8738938850148376) (lf 7661178377) (lf 7661178377)) (node (lf 8740696625) (lf 29973575716) (lf 8740696625) (lf 8740696625)) (node (lf 28627557) (lf 16377276037156) (lf 28627557) (lf 28627557)) (lf 203057)))) (node (node (node (node (lf 99973) (lf 203071) (lf 99973) (lf 99973)) (node (lf 23800924809) (lf 8948396622106654) (lf 23800924809) (lf 23800924809)) (node (lf 67207856) (lf 14526160865322) (lf 67207856) (lf 67207856)) (node (lf 8601235784829092) (lf 8596691411293222) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 13766483841670) (lf 215971) (lf 13766483841670) (lf 13766483841670)) (node (lf 14914706987) (lf 13216704915496) (lf 14914706987) (lf 14914706987)) (node (lf 54367883) (lf 6907425195051016) (lf 54367883) (lf 54367883)) (node (lf 122479) (lf 23638601776) (lf 122479) (lf 122479))) (node (node (lf 9716666118187524) (lf 17475986537488) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8201201173) (lf 26889195566) (lf 8201201173) (lf 8201201173)) (node (lf 15725791765) (lf 7329638468569102) (lf 15725791765) (lf 15725791765)) (node (lf 33485089513) (lf 14319978842172) (lf 33485089513) (lf 33485089513))) (node (node (lf 20003) (lf 7188490004479000) (lf 20003) (lf 20003)) (node (lf 5660817894048293930) (lf 30117249096) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128715) (lf 16237689076756) (lf 128715) (lf 128715)) (lf 209815))) (node (node (node (lf 39129733) (lf 216397) (lf 39129733) (lf 39129733)) (node (lf 31587130027) (lf 7893277768440862) (lf 31587130027) (lf 31587130027)) (node (lf 7473132551373956) (lf 15352406777904) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 16240104995878) (lf 60657319) (lf 60657319))) (node (node (lf 88709) (lf 30115938320) (lf 88709) (lf 88709)) (node (lf 12118160657550) (lf 25813876776) (lf 12118160657550) (lf 12118160657550)) (node (lf 106063) (lf 7330049980126216) (lf 106063) (lf 106063)) (node (lf 124531) (lf 8176266991667248) (lf 124531) (lf 124531))) (node (node (lf 41758355) (lf 17477865592848) (lf 41758355) (lf 41758355)) (node (lf 93751) (lf 50364468) (lf 93751) (lf 93751)) (node (lf 114393) (lf 13488094214158) (lf 114393) (lf 114393)) (node (lf 128747) (lf 16799258171452) (lf 128747) (lf 128747))) (node (node (lf 30645766788) (lf 6556133374842904) (lf 30645766788) (lf 30645766788)) (node (lf 21723960603692) (lf 14523467587592) (lf 21723960603692) (lf 21723960603692)) (node (lf 33866321) (lf 8174478674646052) (lf 33866321) (lf 33866321)) (lf 218393))) (node (node (node (lf 18632199) (lf 211297) (lf 18632199) (lf 18632199)) (node (lf 14645746219) (lf 7894102402167838) (lf 14645746219) (lf 14645746219)) (node (lf 14114132549) (lf 29985120316) (lf 14114132549) (lf 14114132549)) (node (lf 33481396905) (lf 13491852308522) (lf 33481396905) (lf 33481396905))) (node (node (lf 27829018251) (lf 51207214) (lf 27829018251) (lf 27829018251)) (node (lf 10699422554935312) (lf 14041878652972) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8389164252630158) (lf 15961199505416) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349909) (lf 16241715607602) (lf 64349909) (lf 64349909))) (node (node (lf 29031214216) (lf 13219120837648) (lf 29031214216) (lf 29031214216)) (node (lf 33065618582) (lf 28501911606) (lf 33065618582) (lf 33065618582)) (node (lf 23374409) (lf 11289873106964) (lf 23374409) (lf 23374409)) (node (lf 17347436095) (lf 8601235755161704) (lf 17347436095) (lf 17347436095))) (node (node (lf 15829952975015) (lf 6767926803721240) (lf 15829952975015) (lf 15829952975015)) (node (lf 17062196767) (lf 14522665423892) (lf 17062196767) (lf 17062196767)) (node (lf 118501) (lf 22027464740) (lf 118501) (lf 118501)) (lf 207143))) (node (node (node (lf 4757210232804084740) (lf 203117) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 16241464267940) (lf 28495620126) (lf 16241464267940) (lf 16241464267940)) (node (lf 31325522569) (lf 17622171189328) (lf 31325522569) (lf 31325522569)) (node (lf 62772939) (lf 16240641866794) (lf 62772939) (lf 62772939))) (node (node (lf 12853769) (lf 39858192) (lf 12853769) (lf 12853769)) (node (lf 5516420680164066322) (lf 30109909036) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253883081) (lf 8177086256685064) (lf 30253883081) (lf 30253883081)) (node (lf 66973367) (lf 31703727160) (lf 66973367) (lf 66973367))) (node (node (lf 5155429569463331854) (lf 53516304) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255314457) (lf 34140126266) (lf 16255314457) (lf 16255314457)) (node (lf 65385113) (lf 12251945788436) (lf 65385113) (lf 65385113)) (lf 67501817)) (node (node (lf 6587435529) (lf 8739488605966360) (lf 6587435529) (lf 6587435529)) (node (lf 17331158577) (lf 16246159497252) (lf 17331158577) (lf 17331158577)) (node (lf 30726757) (lf 7331840444631076) (lf 30726757) (lf 30726757)) (lf 202035)))) (node (node (node (node (lf 75403) (lf 215361) (lf 75403) (lf 75403)) (node (lf 12117354301576) (lf 6556134180149278) (lf 12117354301576) (lf 12117354301576)) (node (lf 104131) (lf 16246161070122) (lf 104131) (lf 104131)) (node (lf 27577895) (lf 22295900198) (lf 27577895) (lf 27577895))) (node (node (lf 19668491) (lf 199555) (lf 19668491) (lf 19668491)) (node (lf 14910508559) (lf 17065010292776) (lf 14910508559) (lf 14910508559)) (node (lf 11687544482993220) (lf 8385168833792008) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12885122300288046) (lf 17615841947696) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 55915157) (lf 13216704909328) (lf 55915157) (lf 55915157)) (node (lf 15717393941) (lf 30110433326) (lf 15717393941) (lf 15717393941)) (node (lf 6128982939130169364) (lf 9018488341415950) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33484559065) (lf 16793889441852) (lf 33484559065) (lf 33484559065))) (node (node (lf 7125357093) (lf 8736602387921944) (lf 7125357093) (lf 7125357093)) (node (lf 33737762475) (lf 30118297676) (lf 33737762475) (lf 33737762475)) (node (lf 25475669) (lf 6203878945082404) (lf 25475669) (lf 25475669)) (lf 198921))) (node (node (node (lf 84613) (lf 211285) (lf 84613) (lf 84613)) (node (lf 31590276779) (lf 15414394382366) (lf 31590276779) (lf 31590276779)) (node (lf 20746823) (lf 16247773255728) (lf 20746823) (lf 20746823)) (node (lf 12674634408839240) (lf 12117459623978) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 73231) (lf 15419375140888) (lf 73231) (lf 73231)) (node (lf 16378903743630) (lf 7895340694935592) (lf 16378903743630) (lf 16378903743630)) (node (lf 6020121941324106766) (lf 8596687384761352) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64874163) (lf 8319478382252080) (lf 64874163) (lf 64874163))) (node (node (lf 48049799) (lf 45636624) (lf 48049799) (lf 48049799)) (node (lf 7664848407) (lf 55617588) (lf 7664848407) (lf 7664848407)) (node (lf 108231) (lf 16374323247118) (lf 108231) (lf 108231)) (node (lf 66975419) (lf 17624968783932) (lf 66975419) (lf 66975419))) (node (node (lf 5299825134215644166) (lf 23125317656) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723131) (lf 14527762571272) (lf 17062723131) (lf 17062723131)) (node (lf 30257295568) (lf 12116654317604) (lf 30257295568) (lf 30257295568)) (lf 217375))) (node (node (node (lf 52236935) (lf 220075) (lf 52236935) (lf 52236935)) (node (lf 14645746213) (lf 7190827272011806) (lf 14645746213) (lf 14645746213)) (node (lf 14112033289) (lf 31733897276) (lf 14112033289) (lf 14112033289)) (node (lf 17073763356840) (lf 17615036641322) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27829026447) (lf 51216448) (lf 27829026447) (lf 27829026447)) (node (lf 25950510765) (lf 6556823253969964) (lf 25950510765) (lf 25950510765)) (node (lf 13040393805) (lf 13487288907784) (lf 13040393805) (lf 13040393805)) (node (lf 17075377129684) (lf 16241715608626) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 79507) (lf 13769684058128) (lf 79507) (lf 79507)) (node (lf 16255315509) (lf 7190831030108218) (lf 16255315509) (lf 16255315509)) (node (lf 31765065) (lf 8385170444404756) (lf 31765065) (lf 31765065)) (lf 34560931567)) (node (node (lf 86569) (lf 6768201681630232) (lf 86569) (lf 86569)) (node (lf 17062190623) (lf 15346766466084) (lf 17062190623) (lf 17062190623)) (node (lf 120551) (lf 16239836557348) (lf 120551) (lf 120551)) (lf 199979))) (node (node (node (lf 4758337233298133508) (lf 201071) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6589011471) (lf 33327476766) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663940) (lf 9776435043336) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121453) (lf 8177090820087850) (lf 121453) (lf 121453))) (node (node (lf 75283) (lf 11840967949328) (lf 75283) (lf 75283)) (node (lf 32664022707) (lf 6556823522405422) (lf 32664022707) (lf 32664022707)) (node (lf 28105611464) (lf 9021511193108488) (lf 28105611464) (lf 28105611464)) (node (lf 16271594041) (lf 16795500060728) (lf 16271594041) (lf 16271594041))) (node (node (lf 15277104901262) (lf 58769424) (lf 15277104901262) (lf 15277104901262)) (node (lf 16255308313) (lf 27430787136) (lf 16255308313) (lf 16255308313)) (node (lf 42571) (lf 9019451219403796) (lf 42571) (lf 42571)) (lf 34560918209)) (node (node (lf 14103628297) (lf 28494047256) (lf 14103628297) (lf 14103628297)) (node (lf 17070641) (lf 14522670142502) (lf 17070641) (lf 17070641)) (node (lf 30722597) (lf 8599302482993188) (lf 30722597) (lf 30722597)) (lf 213303))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x809606b13c832e19e837a0dd8c4202999f61599905819d11e43b60631259fb9817dfee16c605b0509fab0789905446c83621ec96621e4f7320c8bfa28b88513cec07e7ea4f2b1c78765368cf3a3dc422b368822a3ca911980ecc120db5fab80f836e3048c1e67b890680e83a659d953a31e96867ea99c20e98da666387fe59b6057307836d814c83621e604f3138cb9445d106445604b34085aa811e02a43a604303183b180ad1423f65ff767d990635ac15635a50f731699ed1dbcc260d943a70e9876e1c590f666aa02a6689f7667e86567fd6007052848d7fdd912021820e0dc8bb61845f7364499fa7dbc20e7e350f743d99a27db99c143dc3a6134876e65b87226704d133448f2f3cb90f57dbdf6e083991219199a97dbc3a61db87167e39ff511dd13e3e743a70cc833665b99a27db99aa7dc835e6708646192991267e820e7e38d7a11c84761cf873a0e95f6f0cc996e1349fcd1dbdf6e1db8bef1259fcd1dbdf6e369998e2fb8c1e0d9836e1358086670996e644866267ea0061db95b52fbdf6e80e99fa7f384d265b99f22fb8da67ba90e68018f1a3ee95b580fc08e30a836d80ecc2601f836d7dbdf6e808e02266860373e78f1a4398d0180ccf263e9602f2ea8f2e4335ffb1258da6663807e0dc8c1e7fe99f180ac622189991280799f9808e02266a60271348489808c61a670601f021a01b30983717fec4ba6705f7b333845d7dbdf7a64480867db9ffa66a6017337a0133388b397fedffa65b8da680195b63ee8f1a3f599c212583be369998e803c7f216a600b21399e556dc49656d600765ba00366384fa6765ffb7de991208384d67fe9f8e1849fff3608ea17fed9c20d7873e1ce847211d83a635e9ff767e864a66a5ff316a9fef3e7913e3f543a77ad820e021977e5e083a67fac83e2ce43a72f5804a0e98bd60128df27f9c27e1ab5fc73098d7a0dc802a183476f3ee8f1a4078e961db880267f55b71178cce13a99f1369c4de66a95b66448da61959fc57f8cfa27f7d1423ef4da73699fdb1059fd17e6c4161519fda0da8bae2ec9f997f6c02200983b22ef84897f5c5461215fd31379fcf01f83617d8c51e7d8996d7f2c2c61d25f6313c853a14d9f617f1d9fa7f0cc267ee5fbf1d9845a7e9901d369cda667e8c261379fbb01f8371369d9521378da667b9fb710c9fad369d9aa3828be20f88c3e3698c817c8c8360238c2a21c511320d808e30a8875369c4de66a8e0a2f895b664490d63c791123698a2e7c85fb3339848d7c8d9e63d9c08e7c84f2b3ca8f657ebcc120d95fa744f8fb956dc4de02195b667c9fa330783717dacfa24508fe956dc08613799aa0dc8c1230999ee67e9fa265b9f6a67e8e0a33f9fa667084ae56d9fab3c18ea57e9d9c21fd84ae5695fa313780867b0836266a814a7dc848a17099da1f8966d7e7c01617b5f9b0ec80321225f9729e86ad7e4d11e4145f8f35e86117e2c08e30a83697e1d0ee7e0d11e3e35f7f33e81621235f737dc99127ded9aa19199c17ddcc2635e861200a83717dcc0867dbc37230999aa67e9f6b19299c17d9c20e18450cb3c990ca2ea5f6364199f60559f5f33c84897d6cd067a3cfba44f90e5780caca2df59e30cc80a6148837d3ddd14e3dd41d32998f7a44b9095073c1ce00c81d1661cd7a36f47fb1fe99864bb89ba4bc47fb4b7972227097251f6c7fa77a9dd21f69e011fec7fa79587ce7a347fb1f987fa785599b0af82c6184598727589ca5cd597b0278c3e0df596b65a997a661852e666597b14084fa678596b657997a14599697d5c44e10f8c1232c5f530588b39419ccda20f89562f58d4a24c503f0558ce61244f3744a912e40f4cc333094d93ccd13244d8f323cd90663db88ce29782957d3d1327d2d10e4195f47654998e13d996d330d42a31e94fd32fccc22eb8cbd162c58a5755f432d68a122b28aa17cfc3da0f099357bfcb5a27a892226948eb2d79efd234c8ea2348aa17ceccf61225f377c78d597ccce863a08bd57cbdede0bf9f2b0b38049244cc3e0e049072448a722415f2720d8a4230888797c8cc2a0dc5f1f33b8cea2ce5f1b24a8b3a33a89b17c5c2be0b080497c4caea0ab5f0f42c8c934519081323cc922e38c8d7c2c92e26c5f072d7888224889e62695f0339c846a1d35eff22089ad7bec8822d689ee2695ef739f8ecd2decb5a27c8b797bcce723a84d6b33c8491359cd6a2ef8d657bbcaee0ab4747120848a0acc2c633d8cfa2ce429f0ac8a7a0a747431d18b361d05eeb3338d017b9cc367b8ccd234f5edf09b82ca0bf5edb15a83b97b5cc0a32c5ed33458d1e2f55ecf3468d222f557130b482f15a8c5de1a456630468909534cac61b58e192bccaf253494f60c39301534c3160c992292bcd4d25c483124b44a572838a562bc8a394eec2ba0bc53ab4ea96625a886ba59c53ab4f793ba1ac93a9598c6de1b196617b2d9120a299a97b1c1460538b397b0cbb27afc0860dc5ebb0cc852e1c7845d7adc20e1835eb30ca834d) (ReplayFast.packedGroup 6 0x3ca99aa0d697827dc86d20ef919211299c21f3a0a27fe8f8644f8f9e15095ca468871e65ba0ee7f58482567a00a00c802605587a61a59f2e51045437dc83be8289ffa3e3911e408854265b871e83e4543170835a464844a3ca9fd61208cf2802815667d866e6418542570534b3399fd5464c3be10999526708f2a7d899aa19e9f720d699320caa0a27fe8f8644f8f9e81c837a65b8c4281a99f634cccf212146d31b499da3ca99aa0d699320ca8d320f183fa543995267b996e846990614a813a67087ce828871e4db845a1b38fbe450902a8334d336768f2a34c996e670a0a21c7950934ccf2a66a8d3283b9fbd34ccf2a7df86d27dc835a64c8fa245090c64d29eca0839f6e18499fa2f28d6e3608d7e2ff8486464835a64c832a5e08546152854e65499f626a8c4254d8ed62ea8d3255046d37dc99da670a0a250c86d265ba126543cf2a66a835a64c83c60fe995267b8c5a84546d382899aa1f38f2a0d699320ca977e5e0871e54283c60fe995267b8c5a846990614a813a1168fbe450902a1b4866e83346d354295be0ed86d200d80ce03295d21858aee35f8aa150cd50e670a0a266a99da1f382827dc8f2a0ef85c27fe8f863e2913e4508f9e3ee90121c0943219b867a65b99521c79eba56699f614a8c66641a12b03183b9543d9c282899aa67687ce7dc8f2a572871e65b950e0efa1277fe8f863e2913e4508f9e4049431543d9aa1f38f2a82895ca1c7996e0d69932543a1260f184866548bbe84560a30d6a0a264c61271f3835a64c950e57283c61c79952151996d848cc06847cc5a1098cb5403c32a403901644f91063e78f920de83762e380020d46117151848200c83b17efc14a12054330a09f726768f2a66a978283b84821218032009803e01081562f28cf2185990667d866e09a85421c09f2e566877a50c5f7366a835a64c864e1949f7143dccd214c813a1184f2b84599527ef80c615490f6132996e12599aa0d6993267086427fe8f8e44790223ca611b1548c5a109a04143dd9aa0d699320ef83fa43d83b17efc4ca65b99067ef852a6765fbf132996e04e9fbd7fec35a64c832a7fe5fbf66a835a64c99c219084ca65b84960ca99da1f3871e7ef6117132996e84599a9831c0a6148832a846837e2e38b9a0d2a0c683f611b0ca8f9e3e8913e4508f863ef834a2e4a0fd845c35a64c83c6125832a676867a670864281c913e3e19ffb0d29ffa0d18bf667e887a67c611319099c1843c1c20308aa1842cda667e50274419025841c20e18161033138d5d83fc13a148846183ed9aa1fd835a64c86421d94f2b67687ce3ca60f73778ae632b8e5183cc32a0f1853a0de60ef0d69932151995267683c681a60bb055a0b983acc163a660e744f8f860d460733e78fba81c60e30d69932129832a7ae845a67d813a1569905837cb9a0e160db132a0d70b18e721d360d30528179833c2ea1f060cb12f99c1831dfa63e160c335e860d82fcd82183505742a905582ec54a12260b711d8f8582ccbb62f28d2982bc9562ce60ab2548b39829ceae34e609f670835a64c84be82760a312984be65ba09f67c814a339a059822c0a60e16073147871e117845a2e680120e1606f3338d0d816c4ca123604b2228049803c83228b884d802cbbe2f283ba00d86157aeccd27ae60033e2a02a16a487b305835a64c804e019805e679991220d8a4221e5ffb0ca8bfe19783497e7ccca3405f5712c99c17d1cf8e7c9d11e7b6d0221d955b72b38aa1436cc0a32e4f3b03383b53c7c08a7c94da735e9eb50d6cda66638f3a0d699aa67087f23c7a06e10799ee81c996e7fe83be13a99f23338bde8124f2735e86093c7e07265b8da68004e5b05081c1392ce4a29d8e593c6cfde2e8d11e43642db0b682d601243a731980c67b6435b0d699aa81c8da67d1995265b83323ce83be676867a0de8fa23c78fbe7e795b61c799c10d6d9aa654835a19e99d90d6cf3a6548da666aa0727d1996e0cc9ffa0ef998e0d680120dd8f9e3c699c23f5a00d0d6cf3a7e7835a6548c322e88b9a2e399aa816a0723699f4665b83327fe83be0e9998e3c984626688fba3ef8f1a3c7900e4128fa20dd800202499da1f7a08a1c187026448dfa0a0820e0929f560128a222268836802608b087a0723699f4665b83323ce83be7fe8b9a1188fba3c6900e66a83a666387de8225f9f01f9f9d816e05a0099f9f3698f3a1138c120dc4f2781c8da67d1995265b83327fe8f3a0ef83a62e68b9e1188fbe3f08f1e3c999aa3e88fee19d9f9e0dd609b4539121816c13681c8da67d1995265b83327fe8f3a0efa05a13a99f233381421189906825cfc280c99e1816cf3a0efa0723699f4665b83327fe81362e684623ee8f1a3f5998e67099aa1fca05a169609339c8751823ccd267d608b7b28701821cbca3574f173c5801d570d5a20e295c1820c55e031848a2ef83b981fc51616a607b3049fb981dcf9e44f8fd616960737fe83a613495b181bdffa0e995b1809ccf20558566)) (q (ReplayFast.packedGroup 6 0x244cc6e31a8aa11f4ce7e17acdee3b2445f2f88e0232043578308d7a0118bd5085cc6e3ce404f2f2821618440172ef800f02e83b1002c35a64c800e6639f56003998e0d585e62e599da67087d2005995217a84f201399a20d699320ca8b9e002876a407913e3ee845e244400b0ca8b922e980092e7c00e66385e667699c21f485ea7c98fed2e5c5e6676800e66399c21f485ea7d1491365b855e7ea487b44d876742f8f6d179c04e8084357003998e67687ea0d54017003998e0d699320f0804e66899da1a085ea13c832a4688f8644f8f9e3f9837600585e50d5c35666a45f33018cb50d5c00e66384f201399a20d6993218783ea169950a468400b0d5800a17c46d32e38b9234e45ef3018d2917ad9da013953666843433e3911e43b8d01003d9da13c804e668835a64c832a00399fa18e8bfe35c83421c5872665b854a151854e641995267d80a61a08c420e18f9e3e8913e4508f863fa85ee002a09e0d5434301399a200399fa35c835a64c863a67684f20ca834265b86d2654855221e990604e84663f0911e3fb891217a46d30d0996e01399a200399fa35c835a64c863a67684f20ca868217a8ff24418faa3f186d2641855a67d8cd231095051b4c13a029a0de119434301399a200399fa35c835a64c863a67684f20ca854a151854e641995267d86820298c4217a9f6a0e1400f0d699321d9800e2f68c022fd99e667c83421338ce62598d290d0c76600399da13c804e668835a64c996e1c986d264185526548b961a08fc244783412e5d9da01399a21c984f22e743432e58b8e0ca8fa63fb837a0d085e91b4d9da01399a265b87263ca99f60d699321d9800e2fa99ee2fd99f213c832a05f813a16084668488fc23ef8e36447914266a99fe3e9902a3ab86d13cac7660038b8e67684f201399a20d699320ca854e155855a65b995264187261a080a604e83867f884651d9d9da13c804e668835a64c832a2e6887a65486821d999f6153855a65b99061c980a60e18fa24508fbe2e7e0e2670476701399a2676953613c835a64c832a21e99522e6804e66899da1a08cd265b854a64180a60e18fa24508fea2e9876521ec546155a08e65b400f676804e668800e21e891319c99a921ed9da13c804e668835a64c832a21e99f61538556156996e65499061c980a604e84663f0911e3e990220dd487b2e799da13c804e668835a64c832a3109952151855265b99061c9813a1198fc24478fee1d9cf2a17a400f67684f201399a20d699320ca876667c891267d800e43390363ec8fce21e996e1528546641995202986820e1491367684f201399a20d699320ca854e155855a65b9952641887a1a080a63f0a0320e1400f1d999f267684f201399a20d6993200391423e28fbe3fa887a65b891254dc71a67049130d69932832804e66899da15199521a0835a64c8f2a0ca85e6002835521ec32a1c984aa7de46d367684f201399a219ca0ee1f9996e1c987c5003d9da13c90fe003a0a667f400f3e899da0d6993200399ee3028e3666a94428479951003d0d60d699320ca887a67086d200380660178baa679991235b8c222908dbd21ec35a64c8dfa32083fa66a46d3676804e668835a64c832a18a86d2129996e1528546641995202986820f3891282d83511d9c87a67684f201399a20d699320ca99c21c6862a1b484a665b854a151990665480a61a083863e78fa644f911e3e1902e12583521d983be17546d301399a20d6993218a99da1c684f20ca83563e1913e3e78fba11786d265b995215286828229905541c3860048465408c3c666a4f2b18a99c1013d9da66a804e66387de3ca9f720d699320fa832a54184f2408996e54399f22fd84b616a950a0d2550f339814a136848d408d50613c99aa013998e1f78f2a7dc835a64c83ea1269021541d9aa013998e1f78f2a7dc835a64c83ea541996e12684fa408550766a804e66387de541814a3ca9f7266a835a64c804e66383ea1208496408e002408550b80a8f89541cf2a013998e14585127fd4f2b66a835a64c804e663871667687de670864212c9f463ca544319e8c4283c5193316a129408d9aa0d69932013998e0fa91a13cad9aa0d69932013998e0fa86427fe4d7f0578b391a5cce612145430528489013c5421a5835a64c977e5e082c667084be12999f265b873e82b86963ca99aa0d699320ca814a670817a19084be013808267c99e63398c02122854683b99523e783c6839469766a835a64ca1121a547671f2a0cd1b4c4f2151a0e265b46971508d7e1b487ca1c599da3ca99aa0d699325e082c66708766408911e3e391a20f183fa65499ee1a5a11a64182fe0ba943535fc6d21508d7e0ef87ca1c591924688f8e4479eda670519366a835a464993135fcf2a35f99aa0d69932464950535fd9aa0d699325df97820f183fa65499ee31683b600d80ce032860e2ed8d7e32e8cb650ccae62a851a37fe99c1464c64e194a10a64446d30d699326768f2a66a87e284495a5150d9da) (ReplayFast.packedGroup 6 0x878e13e2ce61df3a78e9a2ce8c163388d29876c90a875ca9639561d311e874d873dec605e61cb3328bde3218d06871d0c243561c31cf8b3986fc06e04861bb01a817a00c8121266df1e266893186dc88226961b33998f1186be13e3a661ab21f897d869cc8242790d5868c9262ce619f2a689a5447c27e4475f0f7c38a31866d06e421614f2cf8d9a853619728d8c9242c8b492c4ce622c49135864c26e012618f2b98cae453d14e242618b3088871861c92226861832b78b7d85fdeb254285b585ec2c60b8614f2d29f0e28e60ff3998ecd83bce623ac60a73bc9f197f9cef21f45f7b30388717cfc38a1ab5f2f0e59fe57c6cdee65ece663b2514f2a58e51451c38a1a7514332b890544fc06e01d8a4944bc27e44ac0be2a8511f09c8049419c14e4194f332b08f31443cb667cb510b30da0a5441cb5e7c650fb198a14d43ac59683b434f300834d438cbde7e750c70cba0fd42fc3d67cf458b16485892dcc3e665e45f70cc9f790ddc32e0dd43370cd85f50dfc32e0df43870cb83850dec32e0de44630cc8461116c33211644670cc8465212c832212484f20c884d214c8322144a3f2838a3d0d2c32a0d2497f2d3897d28eca0e28e4a332838a312d2cb4a2dc4eb32d48eb10bbcb560bb4eb72d48eb5260cb4e260497b2d389790d4c32a0d443470ca83452c4d0be2c4401f447801d3d1d11e3d1509f450909d413d1424134f8b4508f89430d14243a506f443906d3edd10e3ed509344b909142ad12e44a5097451909541ad14641a4ff74518ff53f4d1463f4509b453909940dd03644250a740d90e1416d0364164f5f42a8f5d3d2d0aa3d250334419031405d1064054f634418f612ead13e2ea4f1744f8f15428d13e43e4f5344f8f512ead0c22ea509f4318ba92c4d0a62c4509b4278b11425d0a22c44a674268a65424d0962994f234248a65007cf22007617730f83830cb838185cc2ba85bc2620bc54d337194d13efcb623ef612f2bba12d3ceca123ce5f6b2d89f697dccb5a7dc4f730188f7143dc33243d5ef72d89ef57c2cb5e7c2486b20d886921dc83621d4d872868d85086ca1e0864b872d68b852dfcb5a2df4a532848a51292ca12292493320f893121bc83621b487320d8871269cb5e2694b8b2d68b89225c83a22549ab2d789a9268cb5e26849af2d789ad26ccb5e26c4ed72d88ed53b1cb623b14ecf2d88ecd64cc35a64c616b09a9eed0becb660be42f32d982f13b2cb623b24ed32d88ed1819cada81960e3399a0e1676cde26765f9b1319f992decada2de5edf2d99edd859c04a408825e0a84b832d68ada2e061630ae827a0bfcb660bf53bb2d993b9857c8862a8615b00d82490bdcb660bd615701a811d217ca1236e885d3efcdea3ef61532a782a5853c6561999bad852c8de2a8588728b9885819cb5a85250538199051852c9f22df6147271a11d3cdcf3620661433e3881984fce6e39a8bd584ecb363a861372f58fa63748e45452d14e2d4914a3ac4fef4478fed84cce622d487a23738eb184bcdde39545eb2d985e928dca0e28d60f32d9a0f184acb5a2e0612731e95d9847c87e2334a4f2b48a4d845ce563158aa1844cdd639347d32d887d1842ca0e0878a3983ecb5a83ccae22e05073453907183bc5a24994a4f2848a4d3caca123ca60e731e8abe039887e27288cd291ca7a2a78e4d217c85e29160e32d88eee3758ec9293cdb629360df8268e19833cb6609e82d20bf46a32488b391a7c69e2a786a1832cdee56760a308f826a2b582a5567cb623bd959d3f9cb663f9609f26581cd826cc92449608f1b8a08b3668e193ffc2b63ff60732ba82a53ffc6921cc8ffe406d146406606b283884628c602b01a8179808c5de763600b3519fd5800c1420125ffb3868ffb8268ff97fdd0824485fe321f908f453908e2995fd73788dea2f550473058d29410d0464105fab456907744390755a8cdc61af96a17dccf0a2e05f6b3bc8b8140adf3240a5f630ae95057d7ca1a2ce502b1d2874e17f90297d5cc5a32e5f477b180497c9ce6a3a65edb2d68ade2e05ecb3778e4d5c4cb665c45ebb2cd8e99780c65e6ea500344b900167fcdda3748bd567ece723a64f8f3e3914967dcb624ee59e739e8e762f559db2868e7636159a314c9d55663cb6239f8ed5644ca1229357832848a4542ed0be42e577f33685ed3e7cb623e741332228aa104bc12e0088131574cc4e572cc0632e55c33518d4e2f555a703888c9567ce663b2559b1779d9d550caee0a955371ae8691541cb6609e82f1468caee3ee500b41190093c3cb5a2b78f0d433cce612250834539149418c23e0b8503b2d48dce1ee8eb140ac47e2f5502308e8232012501f2d68f9d3fcc8822434f0f3c38b813fad08245190613f1caee3f14fe709e97113e7cade3e74fc709882a53efcc4e3b14fbb09a82a53e9cdaa36c8bd53e0d0be3e04f9f3c08b813e3d14e40e4f6f2d69e010d3c0660d34f3b2b38a493cac8562924ba70528b9f1589f5d2e5cf9e44f8f3d))) (q (q (ReplayFast.packedGroup 6 0x913d51a54987ae504644b3138b5e2d88cda35664470a480ed910cc420df643f04ea40990ec14207164370298c3e0df6433273958590bcf463f7642b0dfa427321a4234298fb1509c0b207153574d594264c4831e47e53574d5830a0c491d14d5d3560c09241907cc668104a632bb8e551a3c6461939be11a2c68e2988689906c1561578489905c0567ac641303380c6269640f33984ce82e640b334850216ba2d61186403029a401901c566122640330fa3ff14285ae7fb837d8fecb8e2e68d058fdc0f28fcd05a3d35aef8fc9aee1969b998fcc62e18a9aad8fbca9e3b25d938fb9b066ed863676463eb8fa972227197358fbe3ee6bd864e6e863ef18786226ae63eb26f89d25c9412b02d829a04a63e72b48db65e0514f2b9914d8f8ca9a23782a1251caae25163df3018c16391420b08281520124f7f0318f7d124c14a1244ca73298e518f6c07630388ee21c63d715384898f4cef62095c4708f8a496eedc466ee9b520f79935711dc460f183f66555c4766b83ca7115b3f3068c223a9594b65283f20f6840a645594b6cf83fe0f399496cfdb3e64763cf8f39cce6f5849a75363cf8f3849e12c9b6d8f3db8e1299c918f2ccf215063c73478e9d849d51284995f104ac06e04a63c30a180f58efc3ce0d263bb0f383da6e063b73998e9d8ecc30a46063af2588a018eac03a7f55b877219b861299d418e9e3a68ea9bea12e9bc98eac4b212d9e1d8e9db8675984be75053c34f087261c69ccd4f0de1a1c89ce9477d3c2477831e0c2920d8e8e2c632d4d331538d318e7c10e04080496cfc3e66cf639b10b83610d9cc1e0d963972b2a1298e4d1ee27693f58e3d9f629e978183bcdc283b638b2d08b498e1c1b606a80498e0c0860238a493dfc3ba37a8c663b54aff3df90763de8b56061887e4248afe25f637f2b29f71800c26e4ee82ba091827680082f58dedece3a763770e48c718dcc92e0124f2b2b38f298dbcce224c636b2b3890d8d9c07a0208a498d8e13e3a7635f65782866b4635b8be8c061115f2b09b82fa0bd82767ca63577f58ed18bec07e8be635305081c98d3d9e6802ceca8028ecd8d2cc868d1d0a63e6634339891498b6e2da3a6633f2cb89694c8ca7a2a68909477d3220c491dd8cecbca36f6303370a3018b7c25a5a2e132402a2dd0b2c07e5a2426f0b2826e0bc63378a288498ccc26e5c4632f3498e9d8cacc8603ca3273d290dd8c7c99628061932cb8ecd7f8c2768644b4f2d39fe18aec1be0bd513b0969139856c3024ff56a33c28b8557fc2be0b854630ae82e1251cb46211894544ec79e5a8508b12684b612c9cd13dac4a612a9d51368c0228564a5729587be1ea9485295d4621eb95fd28fca3e1e887ba5194a3f1ec879a1ed94b522aca0e28f907e4228c924238da2449829622a8e1d28fca0e2958a3e8c782963da8da2423913a8ae631f22888be8c7632353683024b7631f4239122387631b400915684c63172d18a398c4c8f22358aa18c3cc563148aa18c2cb3e28e63074e983024a5568b8be8e9e3a98e6a3098dbd5a1d68a5a162c7302a2c58c0cede4c05ee30cc849a0d35e031409ee1771c4a612c9c9d705dc167719e0276d5dc718c863a6f95c177059dc679f514b4528b498becc1e8be53c352b93c20c092b18bfd40253c83024bf62fb13a83715a2d6823b796898bde2f64a4947e0c093a18bdd4820c293a58bccdc237192a94c0cb3e882522b4c092298bbcab2501cd9a2d1a2094cfce721d24a372118a354c0d3024cf831250153030c7830253d522b47c922a0c293018bac74a7ce8741116c13a13f84598b9c4da4335dc718a9dc58b8c07a092500b40291618b7c7a25a862db2cd82e18b5dfde3f66297046826a7c44f3b0b1a295218c8620918f398b4cf2e341514b45290ad8b3c02604862cb4139011820c15682062c73018ea58b0ce621ea8eb18afc6221cc5feb02ea1557bdc60e00f802a05e559f8a78ef63998e9e3058b620b19ef65678cda2a09fea7f562bb2278e1d8adca7226862b331399e58abca9e0bf62ab0e29f2e1a785fa01262a73708e198a8cc9e32a8bd58a7cef63998e99844cefa844629b17088218a5ce7e1d2629332b8e558a3d9e63b2628b4168f99350cd4a3508bd58a1cc1a21c62830b381aa0bf61ab01aa1fd866c18686a494728ca19a251627f28ca09b8268e1189ed0924556277308886989cc266049626f1af8e1989aca96243626722089a1898c26a0ab625f04082660a8625b020886d895c082894cc2221d61972cf8aaa2748846865624f0bfa24b06981b201262477c582e1890ceee88fce6688ecdd63b145ff17f8d8588dcca62f562332bb82a988bcc2a814622b09882f9889ca9e0ab622309882ad887c1424086167099a165886c88228062173368d29884c0ba110620f2a589b1882e0de28e62070208871880c1b60be61ff050817987ed1523248a3987dcada2df61f301d812187bcdee3b561df0b18e7287761eb02c8121879ce7e3b241330308131) (ReplayFast.packedGroup 6 0x371825a1afa5e25b8968a8f497617fecaba0c4a5ee8b7a29e36292964a992b61af9ff98b7e5ee4a592a64ada2de4c365ef0b1959e85e9062087a2f34a592a64bea2f21afa2ed97ac9d24b765e70b18e7285e881e08e874e973c14a973656b2b5a569978c2c685e9062087a2ee5d565df3668a39976cd8a8a795018bfe2fe4ce94f20c79225975deb68308bb62f28d2a3a8565f97586d61bb965d975d3a61af93b58bfe2fe0c2a5d30c491ed973c4ca05e65cb29d8a7a7cf65c708fa59644f82a14e7c6e21be939d822c7861de9695521d48682294b5970c02200981c196fd0ea16795111d4c2c639c875196ec23609180497c0c2c67c04e232b186fa38865b726686be5a7597b3bc997976fe2e20b85c976e48a567255a3769e9a361299a55729dca673b9dbe1c89e1d729e5b6734871a72965b71c9871e76b65b372e8e0a74665af1238bb20dc65ab20e8a162a865a74f6a5a353383024b3659f2d88a123999ec5966c5563b565977118ad6862a569859ca7a859659315186ad086c25e086615329da151963c26603464fb222a4f9962ca8228686121aa65677519d5a28b9ae574fdd3e1fd880a7575d3f74f87fe7795d2f74b87f61f8880a7505d2f9599d2e1ff9dc9959c7ea1f59d29947c88a034608b1dea51d53ac90e2408c0e81452f702c806a049521f487830e0c994e9487d21e0c592f551fcab28224e27389830e0c9947d389d292385c31648147330b1a56503fd152406873103ec0fa00080fd296ce162968e25961d122420a3b17fecdc67fe9139960cdee95fc26a7cf657b06b9f0995dc26604182a195cc47a11a817995bdc4695a8dba881499b2af8b462118d9a266656b08f99118cecbb28ce656785e807a95665632b689ee2df655f2b18222501655b39c9f021d3847a05e655395492ba1e29299475d1d60c39315955cb4628d420709d820601265531dc877e4aa651f1dc877e52553374cd830e0c591e94cdd3360c991cd917c3f291764030f6a4018c0caba8c0614f2aea14d920cce694763e31e2a481580c7be58063bf2faa3bd1a3c6561a34f6b29ca3e1295c49a3da4a3f2958eaa28f63b33b8a3b1944cb3e94464e3308a4e17fac4227fa63d733ca3d58e6c0728e6434f0ca834d4d2c4ce4d2654f098971194dcaca292652b2b89f71217cace21763b3398877e8dccdc23ac60df26b89aa224a37156dca1256d499b8378a31056cb3a05689998b6c2d22d9a535783dd0275e849e7925c0f7039e0e192865e6ef5e0f7769e6e1949bd9703de0e703864279b61132b297816d4cdd63be8a61655caee8444bbb2ee8f0a9534bbb2eea0fa953516f10b83692eee55200b8bd20118bba45ba39636f824a8b6516f8ec916e0c0917d652cb363a750bf652a52a42f9b520fb9955954d01e953d1760c491c1952c5be208654712484ed950ce723a7652737ba52594fc83e285a53b0b1a53739c8b39711cad671165333998b6294bc83e28582ba2ce652b65299926e383ca70e652709a8aa1948c2de2ce651f1338d29946c2622a8605b052a059945c92e26965132aa8b49938ca4221d472f36d99f91cac72e2c3872988dcc9a88d64073138cea2f558272b89f69605c15633ca4055f7c30a0c491d55f3c87625a55bf1ee87ae56f57c75f397de60984b25f157df12797dd5f3d85e5f384a6605587f008803205e57f393897f212c84be61f57f35f384ba5fc511b0208c1a44656f327596f1943c312478588f5fe98d612c988d93be4ee5fa650b5fa983760d84a662b584f61384a663551f70c4830a47d6507061942d940d2ba1e792a993fc31e4ce63af2d78b5a8eb58f3593963e3b79649589d61e58a8ede589589763c98958b9c14a8b963ff029a3fd2dcc32e2dc64fb0e380d193de0b60d464f302e811d93bd86e12c98ad93ae3463204bcf1238bce01257df12697dd938d8be61784b65f758a32a38b622d68a6e3a5a4e1625d8a21f8989563cc7d61fd9899637cbda3008bfe2fd98de63c808244664e731683ad937cc1293764e33948f11937c436936c0720da64ab10aa4a9935cf4a3e564d32ef8d29933c9723d48195932c43a17564c731685f1930c0ba92fcc660ed64bb23d812592dcc5a0ed585792d87fe61564b7617880a62564b302e80b215d54bb531884652e648b2d88b66922a4b2920a47b91e94d592ce48a2d88b6652296a692bc7ae5a364ab31680ba0ed64a73338461928cc660eb561b1ef96cd49dd61a0619275927ccca34156031e587ba580649b25c9ee5602d7de61783c2602649701b81250eac0ba0ea649331683b18b2e2ca1c4648f82da455367cbfe35c8d9d922cb6692294871e5878a1df9485922cb622d9a48a5a5877a525648b2d88b661dc878652d475311a8751921c3b200e8bd5920c7ba1e8949991fc09e910647b1e796cd91dcc660ec647319e837991bcfda16b646b0278381919cb5e2d9814250964633348461917cbea30da34a0d2645b30d8c85915c0a614fa441914c52691058571fd9855)) (q (ReplayFast.packedGroup 6 0x158351958c8927bf64af257a25943ad0ea96f92458bbdec624c622f03181c186fc2c64184a5b31e8a59614c8567115407368a1bd4e5ca7e2ce4e1b27a8b7d2c4cae22df4a3740d8f9921cc6ca1b886fa4e5483f24da5a66148ae22df883e711823e644883630888720a882e295b82c2218a16520fe22e28d883e5c24a3720fa5a661489362b88b1295b8a352c4e5a66148ae22c49c4608f886220da63e0b84b1320f8a370c392f9246c7ba92b483f386a22e20fa5b688b8e1a20fa2ee246483f969985209a8ae22c482ae0a98e1a88ba56299794060408a2224da5a608e886e6148ae22df89fe88b821e3868b462ac8b5a46f96f620f90227c5884628d907e420a68609196c99a1d2ce1cc8e7258881662ce858a1739861958e5a62c48e1a88ba296501d66e1ba956d2c4e65e370a5a609a8e1a6148ae288b8b1208782a52c4cab2501491b88b9852386a65e958a6863708b462838b5659b97025b2947e24682b62c4668788b8e1a9978dc22aca17a0879407501966d997e65e88b8e1a5c766830c392a5386ce1a1b8a20b0c39295386e65e2d18ab20c3930e4a58dc2366a20a386821e448a17a420a3b24ad529f4a286be4a765b796d969d997d852609a5a58bbe2ee5a758534bf830e9975797627985207a9795168c5a2563667f134a0d199ec496873667737b998d997e22e5c365a788ba5a69974fbf3ef8bd5969c30e969627f2aca27d997e22e99766730e28445997e65e47b666f2b689ee2e2666b33e8931999df322ce604b20ea049595c6ee1b59655998c21e85e4acb2b2a36644f665f0c1a5a5992e13e99265a70b9a5a5996cdee3b166571269be57d4df521d1665337186ca386664f3018cb136ecdba3488ea1992ce9e3a68dae7b356e799296c61e596e5992c77a1eb971596adde21969bc16bbdaee6eb9d8a18d9b0137dc9120ed4bd37019e060f19c7924bcbc62f48df696a483f20f892e408664710f9192114512f0b08b2a09aa5aa44b9021990dc462b5823e418a56e20d886298fe5767c5663b2aca20998dc02205e6633050a62198bcaea049662b09a86ad989c4de8e6662302c81c1981c6ae1a78de6184622f988a605023c08e88b66233c2882521adb3e21a661f3c2882d8e8cfbe8e8661b2ec8bbe32d65ff39c82c697f9dbd985c8f632f66130219fa1983ce6e123618b06e80d144fcaca644a18a94d4873239913e21c660b12c9c115ade60a1eb879e5ad660b5b987ba5a466071f282057dedff68dc48e32389f79980cc2a7af65ff083874997ec5c220765f70b1a5ef39f874d979c98e2ce65b3171882d957c086092650329d8a7a1a9497f061897d4a6e5021eb87ba4a6638f02c811d09cc69e1ab8272184439f0e786ad8e2cc22020a0518c5cdee3b462f329b8b39884cc163068a517e5cc260db5c9f72787ae1ef9611727d6e61e996455cadcde72784b26dd56af22489b15aae39a6f9568b33f894559fc1ba0124e133848451597caba2d08d9a45251bb0888d9a8c551b329d9f95384e212048476796c9d09091c7ae83b4207384a17238482065c393da0c792cd081df6208191b250096b21b58dc651896829579756091876546cd65e36296aa5ab8b6659f972a20d918246ca53e46ea38e095968a472572b5aa96ae518965e362a00259fe29e59f565f7d896ae3718aba5978e1a44d90ba8e289d227692dd5abd4625aa9f625ab824697956ab7d88a22518821e865972a5aa420708194028bc975621894621d9d1c21d962f37d896b237186d69579681081c206362a2f2518a5ee8a7967e2b3978220da5f301e87658ccd68a4ad567f0ae93fe59f9dbe5d682568cc968a5b765ef7d896ae218a5e58bcc2063629f6228894628a7821e01ea2f20c791821d965e77d891b61d9c2ba97c93b9081caba7d8893697b965e518a5e63718e1a44d90ba1d9a38a27689be26d821e7d8965e2ae8b664bea3924a591764bc8a122188ace095829622080d62408f1e8a7930e5a292b65c48e727b1820597cc2f60508205979df6297965ef0ae8a2209b9dbd979d3b60c792a5384ce125c3a5db97694cd886c90a886890596dd6f6371a5b659b65e327692cd976c3124b362ef1af966d8b7c6ea491572b3718aba8b7972a1af940589bcdc689b61fb01a881e1ab9ffb1089f0f02e8125452c9d22119f0e2d250b726a89b22208a09384e2fe7fea0ca828914a53c950253b8b42520a5da3668dc22ae826a37e8b4a85390b608790aa854829e0a9881e1ab8e122ba8422330514b828a0ca24d914a5d897563708ab297996825b88d9a0ad87ae3988eb245491564068c9242aa31651f86468af514b828a0ca24d8b422ae8312979914a087a1f98b7d67e865967587ed2964ad930e4be87ae3708e62366a1fa3ac514b2ae8b4209a82a62ba92b64c392de1eb8dc239889d24525ffb7fe94f25248aba37194821afa2de52ca2ee8e2a5db27692258bbcdc642b90b642090aa84ca5da38662df0b1a17a418821e8bb94ed7fedffa5ac9682) (ReplayFast.packedGroup 6 0x2ce67ab20f92c13afcb623af9ec69ea8b39949cb6294967b309991298bbe2ee2ce415305482ba07167af27b81c595bcbfe95b5f470979f459eadf1e26289319e9cdc251f55e734d95e550cccba32d8dde50c4a579e9908a2959c819e9db826f684a26d867a32b48c519e7dde66f983c671a66b708794610b3c2ce0bf4e079ad8e0e3819e619adde7e3829e6596ac3f60f79b458e8dc560f19bd16abce668e850fb6ab90fa96a5b9b1979b9997fc6326f05d8b76286261949b9d762dbae18e9d89943ca623029955458c0522f888be28b884e9a68c89410d0426fe8bf26fb50433008bf67a64d831438d3d261e5fe85e472b3c18825082c20a0be40ff17780fe84c468b4549156458901a40090421caa50e1a2489709aa6b68a581021848bc22868d822a88b3a2618895943c4f620661a38688bd57dac2ba2d69f6a3bc8a6a29d8a7a94382f901be22a01b82f19e4ce720b1a7919e6c2ba82b4c533a68e4a3938c5284f679709981067c4611f0a4a11d9e4e0ae9504f8f3e3a1319e3de726f9a78b12a9cdd8abe2ae3b560973018e492ddc5aa3f7a0329154133156a31e2658b768d48d6627f8ec204c591382590c5550c0ba23d8cbe04ba496550826a92a4a538848a5264489662b3a2059e1c55e316a0419e0c93a22c88499dfcae22e2677b1258d299ddc9729c849e325c89e19dce31232f67235c0974e3b997515d9cbbe32e42179c89765032c2160ed80ca2a8648f923835176ccc420f0a3fd5bcd6f24b25ba700c80260495afb6e9863676c865e18a9af96e9e7726e99be218f9b9d6e9c62e1989ba59dcdaaa6ac86326b05db318d9af218e9b2518dc666196863676c676f00c8026047676b9da805e0199b119dadab20189bcd9d9e38e02ca17207167632ff86660178351935c05a93580f13f2c13a43d81963d78fc99d7cbea0d4675b0f183519d5cfb23f3a7530df8012118674f2b68b899d2caea812804a04189019d1cada7dc674306aa73f40894619cec0b28d4673706fa16189cc2a689c829d81bc4aa81b650f399815a3b151d7475966b0c6830647f42270808225389ce2651e928a0c49669886e72a6eae21a2825aff4cd932694393d56b1e7366bf9ac618b9ba96bfc65a18a9afd9cddbe66ca863676d673367588be7904043010802e05e672f308a2059cacae62b78a099c9c92a26c57675c6975e3b997659c8e7225c78ede5c367233b88eea5d8642f90b80f9935e4d60d3436f80f836e30489099c7c45211080ba0ee671b2f988be03ea3f2212671709899f5082caee01bc2ae0a980b201b82099c4c07280e448305584819c3c2b6096879e0bb4b0385c82ba518826e2c0670b2f78c3e2308c859c1cbe62dca703212a4734138fa1765c3d291c5bc36f09ba676c86427655bc36f09be21879de16f0c61a18a9bc19b0c29e0ab823a2a18a92099a6c19bfc3124995727273972594bcb6694b66fb3b688254aed4b60c492b99bdd2660c494557cfcdde7cf66f30aea1fe0bf66b32b78b899aac9a226a889207060032bb8e4d3acc0a6142837d33dc2ba0bd4b073998ef23a648731f288724ea448733d84852c0e00276f41d30748eb2455915e4248f822c182ed074cb0e2c081d20bb657722f8849135c4d67e85b0b181860a00d8bc20ee5b039ac970d6abdb026c2865e6ab64fb33e84898c2c2ae20780ba10883b18bac2c605a81768ba608b042a4f9521e08a5214de72aaa3090b5c2d69aa4a332aa8a3117fcde617f65572aba5552b0caea95d48ab2b088a92bfc9ca2bf53032ac93018a3cdee8a357272779725883e20e3b44e473258e457b2cad23c18db67b261d729ca1d59bbd2ce3b9930d9bac2c639c8a822a38dda3748b3a94f9ed22498fa63a84a4f08f8a4d58ac426174560358096a61ec96299b9cdda3954047011802e092655f083a55d9b8c39211366df3258e5555de01e9848ea1492d24a03895759b6ca1e286860d9b5df06156a6959b4c74e2ce854a1538a7e26c56af24896ad9b1caaa9b166cb6188b39963caba9635657046a6c94e6d6564e686be4eb669f9a790299b3c07e99f66cb2ba93220aa66c7362a3099b0df162ce66b39ac96f59afd8aa12998319aede6e73684a275666b709a86a59acc9de4b366af2868dbd9aac5fa08666a724889a9534d4d289b9399977cd9a89b56632ba9661963cb3e9774a332cf8a314e5c9224e589b10e3c38e96346a32d786a1219c866292567f0e4844106bc1ae59f66a32a580d18fde3f6212669f0e8857d9a6d04e435669724889e68995f5f2f59f327d759ef67b9bf60f29c751cdc736454609b8268a397d1ca860999f45889c23e0a761d329da2257d4c2da87480491cdd01a1cd415f7d4815e12266930158bf60d464e3022a4e1975c20e9755f7b2be9f7a51f668f40d8fb19a2c0860d86687156a1ed822c796822597b7da8a7665e665f0f5a47d98fc0867e5627f370a27d96fc0c60ed56db1e996295b4d6d227196d9296c6ea29665b702c8049969c532119656f)))) (q (q (q (ReplayFast.packedGroup 6 0x70ec72a46f9b8e40791c16e3c32645d4a4b2b58a495d4c4369c4566b2c98b1a2a84ab72ada14558eccca2fd8d027e1a41557dcce690655e7173838a17555e30619639576d30e54081865d455af1de96ed568c5528105537194a56d514c1f223080f94e0cbe222f80614dbc4c645b536b257a5954c5c4e27ed5263087a6c5497d982475c1e263f50eb050a6368d448c738088c5402c32e310a02d371d9260f59b452bfc7a2373900a84c48972258afe85c8f0a9d14aff2258afe575a7ea7dc4aff499a0f20c6937d266cdb63a64897225a52a57592660c39455225c89647595d64998f0a84a8aa629a8b86407925e2d6a86e4e093164daa86a371a89627aa7924de936e0618afd225c89657d98263bc8e6617aa0caa1e485b2438906216a049225c99a225937e4078bce22583020c195d63c2a396261953649a4bcf7d89455225df62515901e94a8896497889a8498cbe54495d609a8ae20a982ae2f3823a02e836217590ea70e9b8e0f19d312f3d25e226826a2b882a692582ad225c26a2b88b5a0a982ae08e8232040889639ca53e7d448972b8826a0ab81020a9823208e838a7d88b122d6a58a2258df22f391aa7c54bcf040823208e8b12407a0fa94a95d62d68b6a44b8e8e3a28bce0c392612f3cb5a44b8b2e27a895e05a81c6a168bce15da4ca10b8c2e46aa1e144bcb3a253a1cd225c26a0a982320ab912e225499b51495da26695d694a937d266d37e1f285ce37095a29c38ae209a8b12497889a56c92661b8859256b89ea578a5c626695e956bceaa5798d6674e54535149f6259a54537d895a25758f0a0a0901e8e5898657ca39654d8dc29c39436514943e1bba7a67fda2c154dcdc22e1a396407925e2d48b6a9c382520c0883e56b821e49495364be55af9c382e20b28b360af8e9a3a79f8e2589ac656b553736686ee22a500b402825617795354c0cd9a37186be4c055a721195a5a28c55a17352639c3926220f9269497d25e576d01e57c525f576a0664978b6a9c395e220fa172515689f1568cf5a26e0b6905525f497a747575937e0c69265497e74649768972daa70e4dd8f0e20f9381497d37249791a60c08b02511686f0c094559c3e70e49983025158edaa1ba89384aa7eb29e93b99c3e7ea4df4aff2bfa70d9fae7eaa1b63838e0a019204c81274a68871528481a1bd5eea21a6faa1b95d5a23c8f62824ff709982ad19acff619a688b2f08df218486a5a21e8868f495d55f7d7de515688757b8eea83895f1a20df860d36577016a575a1fe5aa65362b3375a23e8ac8ec9a1ed1d6575687770c9a5a1489c81a1cca1e2848b2a76f686f3b995f5928c31e499404701194610ebc3ae9288dea3b4686b4da825a4c566f30aea6f267ac07a0b8559b21199e93cccf3238750cb1dc95993ffcdce09687861d58e621778ffd3fbc1920cdcf5e3eb401b0cc84663f08fee432801a0cd68679aa81cda18d62258f8eea3b9964a890964da17c95e238685b2ce8e667cd6857303a205a14ce0a230840e3236477155a4751c2c66e1c2684f0a3805203d684330fa841a12cc3632190d211d85262dc684730f83e6a10cc8690899e182ac08282aa1cd3c5c33204e80963c5683f4288d3da0ec716185683702e9fea0ed812609aa071803c3e6803683301a81424bd855a9d9a69605e642711d90de3d3a46a32286d603d600f30f88be2fca4262dc4c7f4378c7d018c062803682f0f38c3e029a429a0ac8e69658121a09c4267d568234168f4e03d681f2d68b623c4681b83e8a09a05cc3e6a4516f01c916da04c0768a1680f322a32603d463f9a68c8d08acd2a39b9ec5080ca2e018820235c863e08a6597965886da02c55288b61db2b9a1d9a01cae6377a291a00cc02213a7ff8a2834d9fecdb676f67f701a81219fbc31a85c93a1541d5062cda1ed9d0dfe22a850db3778aee84b90da393498321f89ca260668359b83264a5620f0ae906124bcb667d8892d870e2029d06193375a1e5804c73a87056b3864a20d524ccae54753b70b1a01295052a7524969e5ac92a64ed56b39fb94929a0969d4a9c31a4a94cef33b8931524d2a646d94925ac83024ed67f32b98e5546dd1b62c067ef85c94915acd2a685c949294a83125ac67eb3b6a0f99f9ca9624067e31ea8d363988eb5547cae6243542f2658d65504d4121e987aa50b541350587be55753472a888de0ab523348c951e0c4831e504a1724d167df3b7958d95dcbe695d65ef0b4a5ed9d4cc4233485269d450c711d9fa66788b9a43167db2a28a722a68a7e8c3843a2378cb973cdcce716852269d5a976a59b4e0f999ed6a5c33a0ff99ed6a4c37e9088c81641da9664188be6a4596f73c88be65b67d722f9bed9f4de7a737852671a53972d793959f3c1be3b58b2e2cd89b22a682fd98ec6e23708ee2366a639880c2668804d7f7df8ce635f848d9f2ca1a18467c709a86ae0ab82a602ea4957d3df4e83967c352094b217794919efc83e5c667bb43a95d655b859a4b367b72538e66) (ReplayFast.packedGroup 6 0x60487f2464a04219b842a1c082925da471b604871a5e281ee96d97691c6c1da07a976a60c871301a80ba10aa4b918ec2f260483ea60884b29f383460d2863a2fd983d1c1c2f260483ea60884b21fca7ce0ce983a2fa834a3e28fda1c184ee54485b611481e28b847070bc98120faa7ce60884b260e8bea0d28f8a3f687f21c1976a96d978a07885b518eca1201986391c1d83a0bc981260884b20ce8a12035845291788be18ed11a60b42f39f391c65ff8a1a28582f26108c6641e976a01583f655087ca18e8cda2f58bda3018c160d4983a6118f9238290160a4871118ed5421f291c65ff82f2610907a5da83f6015871a608a7ce9c683463e4901618e8426507a4e518ed1c65ff82f2610907a5da80560fd9542608a71a9f383463e4911640990161f287ce2868a1e60ea86a60ba2526118e0a18e870660662532848a6a8e280822578ff2894686b47197fe0bc984241e976a015a7ce0fd98229c683463e5905660f88be367983274c978aa0ec096075a4d5966c1d603c584b2e68d011f3d1c65ff82f26108c661c68b261f38e9e5a3ccda35847cf47197fe0bc984241e976a0fd8056319871a608a7ce2ca8b262868a1e3598d62336982a1d3a71a1f383463e490163bd968e185941f19b98490bcc2f20b991c65ff982a0ba941e5e254a713985cd0bcc2f2966a83a5da83f6565a59a34b871a47197fe2c994a660ea1ee93954a7a0e976a0fd94a5a0ec2f29668d2e1c691c65ff8b262a0800e316983a0fe8ed6565659b47197fe109983a0ef8422529cc36529584b0a48701550c71a60891c65ff8a8629a85d21fd84225da82ae0a493d9529cbea9f38a125da80569d78f9a4298c823218e0a22688be611a25660b42f360a871a2ca8b262a1874e0bc94b21ea9471507c142a02471b47197fe2ca8b262c88a7e2a1855615489b25e2982a0bf874e1c682ea55094a51c6d1c65ff855260a978a0ba91c65ff8a1a2ca8b261d38a1e608982a1c6981a18583a2a0e85c216f8a8615482fe29f8b2215589b26108a829669542507944e53983fa9c68eae60e85f23c19849550d1c65ff855661085525e2897260ca83a1708a862ca82fe50a83fa0fd983a5509769a0ed82247197fe60a87ce2ca8a8615482fe5e2a8030ba94cd5a3d82a1f38a822a1981a1a9871a19c968d92bc89a22f88c260ba4ae60c645f015a7ce0fa83463e58f4a47197fe917a7de610a2ae5e267df02581da03c553f60e8a8229a98463948e0a54f51c7471a7cf1909821471d1c619d981a286866e9f351c747198218b8e5b65e251c79f78f9240583c62848a1e1fd91c61c097ae0a0a2e1471c7f647167eb0a480f59f7c3c6284a7de2848c022fd982e446983d9f7e75a0d2806660b911a9c698219f3ca1e18365b701a8a16287814296d67839c697ee12b97c19c6c4be129983d8bcca6a8bc67130f2a705278c1de24e89e19c1cc42915a6c79a38d3d9aae4563eb8f5e065666b248a6a98d2cc3601583fe230a34a7ac606b2eb8bb23575d8b27797216f0ca122ce5ac32aba06943ecaea0468ff11a3d0fa6b0868e6ac86526c95b9b6e69d8a6f065ff00d803e0705b9b97f9b996b0d0fa1a386421929ac18dac9d65cf507b108a369278cd9e22c9f9241e89e1994cf1238d8ea198dd2fe164963d977c8ae2fe65c73bc8b8567cc8be67c658b46f91ae1649175213c8be213476b5a0833e56347071c1876a19ba83974cc14226580c674c61c72f78c36438a1c63214fcb14c8fc995bc05a9c16393016a7192fec0668e442032fe82013ffc6b23ff438f040838d94fc066a004d9f2fca78118ec63a367650f375a50d81bcbf681b514b2d09149949cc029496147128a14554dc3f654d40632fe806194cc4de7ed44eb13a8365058c16299a64fb058a4f9534e652534609b2aca09994bcab2977491b1e58919949c0662145fab4a583120c7948285c93a5260dfaa26064973768c5a2984e830e886ad17fce8217f607f1fba07d907cbea017a34a0d1641b0a380f58e4cc028cd834d8dac0ba91d6287020911a259a36a8a162af15aa41d8a4cbf67ac614713f813a9296127849a1466e283da6fd61470f383c275d612771d9c360fc9b4d80bcb662ce8a860bc49bf26f92f1723e3925005c3b2fda41545fd17e56442a32ba81120a84d6b1598d69403d00e1c05b8f09ea605471c28a1c0518f16a9fee0de517b355a7cd3aecd5606f96b29f38eba8ab516729d8ed12eed17a459492f2b98909011c92e2ee8045462dcca72384b26da4047463a172011517f9f79595011c92e9fa8836011978294b8e8a209492f46f91c680b91760c6892e462a17245f51c76e391bd466caea94951834718eea470492f46f919a8499c3a45d831a4608ae224b612746f918e80bc30e45d519b46fa53260991820c1918d24bc26224b517b46691797fddcde75784a279c5f8794da01e844519b03880de4665d3b2b9a29174cc56a07251b77d891b5452caaa4525b9b6f09d326e69d8974cdbc21929d89)) (q (ReplayFast.packedGroup 6 0x7b7860d765c26e0119d9545ed17a06f8a9e0be645f3998ed5913ced23469fd5668da5a6689c814ecc94e2ce53a34e886b24ec55c301195c188ec31252059e7679a239906c3f66e0639f74a9d4219e9c315b4d6d25b8638321194d98d5cd5666341b78a081b6012634f0f09bd18cac06a24262e342d8a018b7cb2e2cc87498b0cb2e3a649839f88d3606289818a9ddda12d9bad800cdde800575b8b09759198c646198a2a58b5c12e66d62c33b997098adc4e617262539ffa52585bc60e6be5b5b01ca0556b4c07e80e56530f39c3d591d9d66f983fe799554b3e98ea54d3d54a1b786b24d3554b55286ba4d456435908eea3b99651590d6463b89641251c9d2251572b6b49d5a1269cd9462d18a6d684a65ca5b5b6d69bd1840c07e82fdfa28068ea51f3c3da142a05e1f360870278c3e8ca5dc766084a66575c976b9849a6b55ad312984b21969ad16e4dcd61469a4d6dccf1a16c4b8f2e38b9234f5b5b462849e6e2572b732849a752508b5ca908a9959d5d422ddc61279b95295ca564229b5a12784ba6dc5b5b6e484ae6d6508b295908a12f9c9581dc14a810d50e9838e9d789cdae2f55ac32d19ac1727cc029235b7f6df9bae72a849a74a5b7f6df9c7e12c9b5d6dfc4a61279b7d36bce6a36b8e9940be03240b54fb7899c9e51b87aa53e60231429c1d7f1c0727e85e2772794ad765e24a7ca5d8f8b793096b6cad66b65b8f98186ae083a151115ce6211587aa1cda2c16b6cf666b65aff01c841a0d85adb8e097816a4ccda84058470468cae114584311587aa6b6557f2a18a821a9555f1079fad556c0720d855532a386a5553c5be54455473538dea663553b375a7f1459d16684a500f19e900d549cb8227f551b4919517563831250a54172f0a08516fe0da16f54130c7935948ec74282f874d48ccaba89b519749189da56045bf171953a13785c616f8826465923a504955e5458efe48c94161e69235545d5525499515505d23285c879a4d3831e55354138f4941148ed51a48e954655794125058efe0c49559551e3d2554519720985be171983e3c1959255f826e557860646595461af9bb218a9d8d465d8424658b01610c6be808557f171924617195923b68f0a55f942960fddca6f2983e194864e7899f6e6c3583f7729bca1879d9d557c26e09e82fa6e3a88a8105413504a44d549c7a2549555355787aa1e69551557d5461ed955d55fc31220f817655f420b098820a85b583b3998eee3a754cb8e7829d343d052343430b6bf830a60e831e0c094c960edafe0c6830960cca827c799fd60be236392430b6bf830a0c88306488430b4b2830a48441cb15980b22658156072582b26589fd1f9ceae1f996a5608c0ee2e5a47d607cbea0ff9eb1606ccd21498461604cbae93457575cb88465d5564b0c594d9361cdaa3614ad3592963d234c63aa1c487730388d22a88cb22b488755ffcfa63a6564b5888eea59257c30118d628d38d595ebc4a207684fe851a2d616b578b8ad8b7d39ec4ee295a70d1c9d9ba65987266674e7739d8e7a570a3555dac79a51b567b1a39f666e6553354c994d59dc39a1ab554300d802a0a9a62e0a7553f0298c3e1429a9154cd53271653c34f09da954cc3fe6d1541f287a7c9120c55e12051171439115471c51a16b51930f687cd463d0163ea45071419d952f8cc362f88406458ce0a3205117310837943cc40616a5027140a461285d05643c90de8fe8c851fce69a32146ab1c1850e0f5a0750bccb2a2c9874e0bc463b2a18a6a0ab42f32868a1e1848a1660698220bc97c22a08a8601f87f260786aa186863a107a039285ca1a287861260698224588a1a2878612606981e1fc976a0bc97c201f8a166048402409a03a44550276088a1660487f25da82f25f0863a10797fe19d81ee409463b5da82f25f0983a18e96762848a7e29a890a243895e02347f3285981260882f25f0a2fa60f84ba01f975296d983a5e2916260787f2101919210697fe30f850a19d918d464ca16604983a10182f25f09f9654f5163186981d445d83a03582f25f08a7e29aa03e60b890a22f9531409c61a4a14a170bc97c213782f25f090261db8a165da82f25f0902680797ae01483be10584325ff981e60e809e30f911660b88be9068f3e11d838219b86767f19819445c2f23d997c1409ca160bc97c22a08a6a611902644583be10584325ff981e60e8e522f88e0a980983a30f976a0278a7e29a982e242805a22f8c8a43490de11d8f4a0e080f61ae9679445c2f29a297c1409d81e285976a5eb80520bc97c22848a8629a828e0aa90260ef841610c97fe60e809e30f8be2382916260b9112226a80d409ca165da828e0bc97c22849f8a60b8a2e4ff4a170bc97c28e682f213797c10bcc2f260747cf30f8eb11c6cbea0f3871916dc5b60c880f91c6cc3e3214707143a65d18eca1292b451322fa56d0bcd1c65ffa7ce60882f260487f212c83ea1c1863a3e48f8a4058fda1c685a613c87ce5e2851260a47cf3169822) (ReplayFast.packedGroup 6 0x28908e30e8c85303c1d66a181420c9831e05e85be4f644730d38f963d28056303a4d6025809e11c4c0f3039c6a84681d66a14c0f027831e03d4b9b6f999d62e69e42312808226d8bf6675805670e8f963e68f4a3cb90a639393a23038c227999e7ea149de54e8c082675a206814889a2b380f202480960279a8671aa11a1548ff28d44e4f276a5ce3938d052e6dbe667588b224e8c4a2fe4b939029e7a4b185ae3f78fd62e89fa61188b922e68c854b1c4fe13d9a8671a841a8ab527b1258f6545bcc1e138916d48ec4968e652178c7907a6a19c6a479c3ce34cd0c63e1834d1a5c4ce8778d321a5a57a7ec4ecf1259fa139fc8ae2124e4f3339cdd2eee5ea4bb4adf306a2051d4c8c222c9e66a159e4117dcd2a339908911cda868469c69116c89a10e8422799871a71a433719ea175063c4720cd818e63398d68778ade17d8b829509d5e83e812e675845a0fb83d61029be671a9e663079f55116e0fa04b99d6a12a542757846a73784960b187162ee8e7267e875235e84ea7b38e4e30c845a3e145f72b7846a13c87161399cde125a0fa79c85f63f09f822e0849604b99d61379be670e8c4b0fd9de52b7d8ce635a1de83e82c61c598ce63584962b79d5e3129cde950a0162e0812ea1299d639c804667e8d228248d7a2f58c321168f8613a9be60fb8e4f6f9834e9cb9e41116d8ce635896e7e990a21169a860569e0279e4c4b136a5412b7e0fa1748f0e2e085be04b8cbe13796451b7c14a1d1418f11c8336063a29a31286de2e09215063c18e20b84722e0818e757833611c8e7e312a84a96286de48e8ade3778e4e3958c9a30282c663398d6999892a3e94e7fa12833611c86de0b198ce635927a4798e7e3b38b3948ed3de533418f0cd84721b7923a49e818e49e833611c923a1b7921783ea39684aa25a2b79216790527b0cd8c4a11c4ebb10b84323ae523b63398d6171a1dd063e66e073818e6a151e778a9602522946a1ed94d53b3ce7e3b3a1e62628a762e24c4b1b78b8284a8ade47946df84a8a7a5c4447311c83363f98472312a1721b74c4b209970d1b7dde64e886c61b740af31280ae0df447311c8335168d2fe168970d11cd3e67c0882611c9d5e98d970d11cc826174830a4b193e60b1906249e946e6a1a5c297f94ba2208aea8a5811a53a923a78aa31e11c9e7aa02853a71a54bb9659e425d5973d51bd3e652e9e2949ed46e49e830e58754bb0ba946e14a84ca73753e763398d6877532b12581794bac06a8e3527712585d53aee73279943370cda8924b1833649d8eba5c396e25d8877e78a4ebb49d82ba3ae970e5b8963e1dd9e294b1ca02795973e4bf89c25d352778f4a17246d96e25d896fa5005213081975d478d1e24f280e64d4418f4849276060818e4b1521348494c20629469485e38252e51e78e5a25a790a0fa47992160c693294b6c0ea4b651eb47a80e64f9486b20f92e90cdd6e6209a86e4078869068c336068486b5b98826a1b886a8e091e70c191e58e0d3ce0c0a7aa4b4486b8e58b8221a9e42537a38253b549f52794a9485e85e4be884648553df9ef96fd4f3d3ce20f93dd479c30e47c883e479686f53c94020c1970d5becafe5a056e783e96e5013c04e2ce56e75be882653c96e678a56fb609a0e220994f22bc883e5be686b01aa1cd5bed2ea0c396f94cbca0a795532b4cb93322119329a17d21a0c6932da12c7fa27f9e5556be85ea1295ae5c7685f53395021df94b1a12c7961eb96c9a0ddde66f9a79e0fd907a675682f6a1a31e79e54bf2f7a81552ed4ba52f514755b92a645196219e2c4969509e7281da789a03c4967bc8ea29838a55384c06a3844e835568362021829d37ccdf23a067ff25899499fcdbda1879dad9f8d6f621196fd578ce8a844458f163958d558c182578523f558923e03a92bd558c0e203795617d3df4e296567737c96759f3d98275288b27515f0b34b9f099f2ccd20278c42149837e9a38d399e8ce0a753671b21f92f15a2c7921df94654dacd8a5a2536303880e64d8529f0209369360cc4236040ff39880fd4a1d2864a760df011a0dd9c2cbde92749e301689e1213cbe621366d30f9a709607c0566074d873748d85367c05a367650f3bea50d090cad6090665f020a85d827c55a82766572d7a6d108ac16608a662f01aa8354d1caea4d1468b1e68689981cdb69e841d32d481d1926c3e6a125f472a49f452ddc50a2dd40ff1e880fd8c4cbeaa0b5a9714ca4994edc0d66a54e873a193b5872cc36872624f25ca00b14fa7054a1c6ca1b89285596dfe28934e7739da009219ddde72a853269946df1b79659090c24221955c3570998d893c2d289359db67695c1868df3286844931248e795a5c80e772560b8c496961dd96098c4c7821dc9615436cc8e8c980f91a9e12e09a8dde1a986ae507838a0e8a312436549f52788465285a8f35981ce34d9a8d95fcdde95f660327aa185958c1ba958656f3038cb94e2c7921e29389934de2a1f79de592bcc1a2416463))) (q (q (ReplayFast.packedGroup 6 0x737908a04d814211c9a8679e84fe8858a0a6cf889a11846972daa88e79983f226d8cfe12584da737847279ea31e2829a8622688e613f813a118de427b8a53e2fe8f862cfa5127e990b2118906a335894111ce88e7998bea0fc847222688e69169e424358f8a7b84473140a88e79983f227ea81225b9e427b98a367b840a38be80a10e0c9729c141c3139822a05e40a307080a2795838213998ce63580422ee89060208c1a8a1a1ce221a13d070c0a279599d60e084e663398d630185ee08aa0160b79b2a0a18b6a2ee817a72380822ba8f6a24040a36759be601583821398b6a63398d60288a0a280981222688821a59cde11c9e662fa81c28c78cda8859a863058e9a3998d5e155a84671a41c36758056226888263598ce1a5847279984e60708c166cf9e7e3a69e422cb90b6050817a01e9b2a17de7628a29381070c88213998ce635822a34a817a805a726008807a02082ba07093220a89356170830911cc4e663398d6301a21617b9e7a805a7260b7a11a6ca9c6a9f48286027a47e2e580f50e0e2fa0e0445b0168be69f7a326916438367598ce635838211690ae2418836020911a306a286221888a7c5a016789445b7579be630190ae116889a3019e5607d83ee4658c9e11ca21605b85f679088368148dae7b345f763398d6935809202591767c59a8684f815911cde560fb81f64658cae2268c0631d9e7a01189be4bb92664c2a2662d084da2cb892a737a2a2902a44e3a68dae004930e36292fa935a27d0e0d9d67579be60fb8b6a0e09e66282889a11c981e125908a8348ce601e9b2a9d8904679f44732fa83ee0158f963e68f4a429a7de916a82d0e0dbe67578c060e0845b12585f50e0e65e7908c022da8a0a22689b60fb805633fa41694f8bfa3e18f962cfa51211d9fa63d290b29f7906a6a189428c7891e79e90261c19cde71a855e8b9409b063809a11ca62679c9be60e0845a2da9be64859e5601aa5ce73784aa2fd8cce8f69e42019893a2ee889a3438849485e88e116de660fe9de50e0de722da9216795946e79990ae4659216795806a9739cde12a8bf6108845a0469de671a90d24358c3e11d8f8a8a4834a72380021ae838151bc43a465521701aa5ce73784aa2fda88e7998a0a22688e679092160d39e7a23ccf9a429a45911cc09a0639d5e11c88f25d49e662e4c40677948f379c9d5e2da88f2795806a99f9cde7fd8cce2e4889a51b9e662f788d6465841a71a546f79584364654b932da90ae23cdd5e01aa67e7379ff6282889a23d88f27999a8604e81e22e444737579be611c93e70fa9de54b5c06a92e447379c9d5e6f9809a06384724b584727958b6a465811a7239d5e79581fa20a93a30c892cd4cbc93a2fe52d722684b62fd88e623d9e42799834e3e68f2e429984a321447311c90af7958bbb2ee8d132769d890dbcd123e6409b02690ae0db51c70ef836142bd9d679ca53279984de01fa5ce05e9cde0509a867f69c6a148a00e393cf66790436f026807e675818e757836e0ef840a80e9e650dbc36e30ec4961d49ff52e7cf662414acf125a0791d4e54281d436f75799d679c8b6a0db8b9e79581f61d489060238ace3fc89bf26f92ed2e7de727998bde75799d6282889a23c9a86076a4025eb9c6a737814a1348b9e79ea45a3c68b9923cde727998bde757807e050817a1349cde33388d671a9d3279ea45a30d850228090d225ba83d235c4f630f8c86429a7550dbdd5e6759e720db9e5607d87527958b6a46592ee32b92964c29de61b882051d4df221d49e4224e92d50dbdd5e01f99d62daa65e790805a282889a0db9a869f78f3e7e9a14630e436f2da99d628288f2235889a9979e42016807e8c79e7a3939c6a107836d393c09e1c18fae3d280f60c780f130ee67e73745b71c1a68e360409b6759e720639be60269d5e16d805612d83ee70e8f963d2889a2fd8c3a79581f639380f930ec05612d83ee70e8f963d2889a9f79a862daa31e58e9e7916dd9d6063809a0639be675783ee79c84b670e8f963d28f8a3f68c3a16d4e4f0c8a17d30ec4720634b9b07691c516ddd5e795875207d85b5026dbe66759e7263398d6026849612a9cde0528b9a0f28e4d2e6de726f9809a12a9cde12599d62da8b9a30e9e56052a3d679e8a0225b90ae20985cd42bccca13c854a1519a869c49c6930ec89a12a9cde05284968f59e7a01598ce63589b630e9a8602581de03c8f3e11da456393dc6a151874530ec14a8f5a0ba1528cfa89990e92e6cb6a4cb8b9a7908c0f020a5cd2e6c75279c893a5c8409b6f98bf667580562da8b9a79580a270e809a3e58f9a9978f4a4299e66303889a9169e7a8c79a86025a599303de5611ccb6a28240a36f98c4a675409b7909e562fd99d62da834e3e58f9a3d290a6282889a026816e01e95126ca80a2799a45a79ea31ea0e9a85028c42671a9de6027a84d026de427958b6a6758bf60d38f9a4298a0a226a53e94490ae2aa8a0222098ca6348472799890a2ba8c0e935809a) (ReplayFast.packedGroup 6 0x79083be10688ae2f988d671a44730db80a204f8072135436f0709e560289d5e02689366f9836e79983f2118c9669779e410dbdbe60709e567579e7a0db9a8607a846276c9c69118c1c27959d5e6f9836e6a181ea0288c0679e813e316a4aa10a800e11893e61a5446304f80ba01180a20e0c06a54382da9a7436f7579e7a028813e02689360db9c6a0f0896608a9e427378bfa226847108ac4da08a436f01180a204f98ce635842a92a8c5a301806a05092f644788de50c41c322880a102ac42a9e140a302a9e5679c84627998bde75780a204f809a24d81c20db9c6a0f68c3e0e084967fd98168f29a8613c81ea46484763f5a4d216c43831a1891e6a1a026737436f79c9d5e106a2ae3199a8600385627379ff60db41c311880aa7959d5e79c9e66028813e79e804633281c21259ff60529afe71a83da14383826a19de601c9d5e02c882e0129e2a934867a4a9914617ea5ad070de7279e8cca02a84627959d5e799813e028809a24d81c29c290e63cb90a23f8868271a83da1438d8287289ca16b468302c9e7a01c8936106812622688cd02ac462028813e0269e72799807224d98ce635895e02a889e1259ff60528ba633c848e0b1912e1cf9e2a71a9db61a0869e4a9489f2f79d5e24d889e71a83da30f891e73788b71348229227c07263398d602e841a92fa2ae3198126047826a00389e6236919a0119f3678a910e0b695ae952822902ade4279c9e6675798ca6349e7a27e9c6a30e850e0f6832e30d8cca20c8bde872a70a22d889e43990ee3cb84764288baa2e88fe2445837e34e8dca3978c8216a878a02aa27a8dc49fb01c9e7275780ba106812622688ce25ec4960d848cf2e4a1c9118c0a2072d75204f40af02c8125028dbe675780a279983f202b9e7279584b62fd809a24d81ca71a8c3e118868679e9a862339cde247ccce13da2d29d548cf05d9815072dbe675780a202b9e72795813e12d80ba07288ce13b81fa49948cf3198cf22e9856295183ba1f48d5d072dd5e79983f279584b62fd809a24d9e7a927a1ca30d90ee22688ae7e08ba2790a2923209de60178e069389b29028de7275780ae795809a6f984b62fd89360729c6a0f0846279e86866a180a27378cce13d8d0643990ee7e99f8292980068a440a302898151a1c1ea142a3fe16ba0468fe44630f084b62fda49e14390e643b84767e0a442000a291072de727579be612d8bf604f809a24d8c5a10a800e072a2ae1589a86737836f3339f5a85141cb04f9e7275780ae026806a6f984b607081424bda6969d941c3795809a6a181ea05d926502bde727579be612d8bf604f809a24d895e790806602b9e660fc836e8a440af6f9806679c9d5e12d8bf631d871271a83c28a48bfa8948f863e68aae11d8f2e9279e7a02b81c273740af26d80d663298d20729a8614280a63ac80ae0dd8c46233905e423868678a413f118a2fa04f48bb0df84f673748a32588099118de7204f99d675784621259ff622e9e56228a3ca2e984f271aa07a7998b72908a6d1228de7a3d988a122ed9d602689362579e422289e7a8f28ba613c9c6a144a07a79948a37908bf2675809a24da07a799840a1e1e73295d85a79a6a459118d9d6757846279581f60289265118de7204f99d6757809a24d895e7908bf2028a07a799840a9cc8a1695d422b757a4d220895d5070ccce2fc81938b48f99063c41e6b4413f675809a04f9d5e6f983ee015893625889667959e4207d8c0222c8bfa2128496422905a3d3a7de03c9a8602795f671a413f02689367579e726f98bf612d99d601583ee8a48f9a3cba49e79e8f8a3f6813e79581f634185ae33384f273781768f2413f02689367579e726f98bf612d99d601583ee8a48f9a3cba49e79e8f8a3f68f964158f863d49fa611d98ca63489b62579e4221288ba22880a20639a8607680968519cde2e9a3ca71a84f23ac83761699e2a31186861e18a66064819e41d813e25e418f6f99d5e12d99d60fb951274c843d028c176026c18e02680a211881c245b9be5070d8d6633846213980a201a817a08a9e6605381420b0a5ce73781c2795891e2ee981286da859247cbea7959a8679e89aa25c8cd214c9ee644090fe2e89fde43d891e0cf81e64a3491f30da7063219c6a22684226e9422b3018229070c46213980a201a817a0509a86053a5ce7378b6a63398d6a2392160708a0a2809e662f6889a42d907aa109c69118e2fa11846977579cde422a43d118c0a21189e56757806a1a5a0d205e908a0509a8607a92651a5c0a21189e566f99d5e01a84961368166737869679983f22fa8bba226891e79088364468a3627e9c6928dc3f213d894127ec0ba7c5a5ba0b849432fa8c3e1c690d243584763e2837e24ac0027ac491f75780662fe89da74fa17d1a5c4da73784964f98bba226a3da790919610a869613d9c691a5dee22fe8f8a276a46d11cdee23e184767e9a75243d9c6a6a1842a4bd44636f99d5e01a8cfe2da89b6a239e660fc8696834817a)) (q (ReplayFast.packedGroup 6 0x278c3e909419300580a2a0d813e00580a202683b267581920db9cde41e9c6a6f9895613985426a188a27998c3e11ca47267848a33368c06313843a175a7da8f489a635645431398826a2843b36f9813e02683b271a8192795809e01589362599e4230088b2212905a3d381f203c436f0db813d0ecdbe6015801604f8cda028809a1558c665a38d5e248819290483b20ee84261f49e6677984724158f969d79536193861e79f9b2a7db9db5064c8a204fc016028809a79c813e79981926f984de150a39a67545430649be613789361509c6a22e88b679548bb0729cde24d895e7908512148889e6a148b79b490d6413a576393489f1568996827942e8d4827667d4543155841617241930729cde333893612a8192675907a71a83ce41e9c6a30f81ca73784aa3338bde34190e643b84767e08ba28a4834a320800285d86be77941932f78936064981d04fc016028809a04f9c6a79ca532a0da5326f981ca73784aa2fd8c4e1509a864318f8670e834e6759e4210e88ee95b454394c9be615685427959de61fc99d610e889d1fcc0569058f963d287f1227d54e17447f3027868307ca445150c55a94c9be63138936257942e2659e420118d622fe8bb2226a2b232c41cb1538cf2070413f00580a2026855610981761724017028809a79e801604f916e67581ca799854271a83e630d99d624d8966790a7322f987f295d4543028801604f841613a41cb02880164c5813f005809a6f9813e79981ca71a896225984727959e4241588ae437871911ccbea24d89622599e56790806639f41cb79e813e7998c366f98bea00580a2026893611c9cde25889667959e4201988ae212904a41590a24379a963219a86072964511cc542005413f6f9813e0059e7a028809a24d8c061a09c6a11ca7d225889667959e421e199d69f6843a86185ca9e7a8326a18972561478730080660f2809e22ca7029104697543868739c82c682b46833019e7a24d98ce635a11a1098c5aa099a8622680461a09cde14c813a25889667959e4225c8066300884a4128f521a199d69f6a4aa7fa826a50c468702581de06546838488c5a1098c06339934a151a48693985a73e985fd150c0a2151a2e511cc0160dbc09a63398d69e4950d04fc01613980a1005c0a279c8016125813e08a9cde12a96a908ac4961d4413f005849679e9e72028809a24d99d60db822a737807e94c9e662f78472471813d11ce5327999f8a25784167959c6a230a49908ad9d679c8cca028809a24d9f9a71a84727998bde0f9813e63398d608a44737ed80a10dbc36e6f9422b257822a795a24e6a1436f9e2801508ac54a1b7413f6758786790401779e9e7233280a2026893604f9e6630da70a43990ee7e990a27e4801608a99d610b80720db9c6a11c9cde9f490f66068d3e6a1813625ba76511cc42e4db84c63098c2a79f9e423dca68a6ca436f01c842e63398d67e680ba73790f66a195a2154a38e04983aa09a8aea244422b0059e7a02689369c290ee7e490e611da576790822a71a8b7214e9e2908ac0a210584de7e2401779e809a24da70a43b9f824399fa611d80a26f9981e675801673790f66a181ca71a83ce9d441cb154842202ca3529a592f5005c09a24da70a43b9f826f9981e6758ba243984760059c6a0f3871a8a4a4560d3889a0179a86790814a6ca80b220d902287c40176f9981e67580a2108854600581c3132854104fc13e94c80a104fde7279e80a2026813e675843a6f98bf624d81c273781ca2fd92f622688ee790a49e019905221241cb6a190f67a3a49d070c43a63398d6132814a5448746151a79d04fdbe62fd9e7a028809a04f9cde0709c6a9f4809e0f28c42a26837d070c9368469a8643d8fce3cba06d04fcbf604f9c6a0f2a4163e18476779944278a413f02884ca1098c4a54440a30268936757813e02881c2795836e08a807230781ca7998472125836a0ef841a71a85a62599e41169cc3e2f988ae32190d2435847641391922129a86000981622e44730709e560729e6608a836e028813e0269d5e24d896613a9e420ef841a2f988ae71a88b630f9cde32192c6118d0d24358476413837e0008849072c1ca08ac36e0709e56028809a6f9822a7998462125908a2e99816259a2e671a9a8679084f222ba311118dbe6757822a79983f20709e56028809a24d846108adbe6028836e33681c20268c06313822a125908a60589565438e725f08e9a7c189a67b5883a3e9422b026813e028836e070822a7379d5e11c9c6a0f08c4e7958936259806a790834e2fe8f8622690c69939a8687a8aee2e288229349b01135caee6a4a632375a51911ccc4e3018cda10a95d28ab9f065f0422b08a80a10dbc1c279580a204f809a011836e1259fc679e9d5e24d98ce6359be64228966790806630082da79983f222b85a621242db543a2e601a838215f80b20b68e7282b4383301a2e602ea4aa02a83810dbc1c27959d5e79e80a204f809a0db81ca79984727378cd225984ea) (ReplayFast.packedGroup 6 0x47a0fa207954a085440310099261029bd5100c3f20fb99c5064c00206499261009bad064c0020fb83ea669409b37183ee0f0994d000c01623780020058192660a70e11a9d4a05d9d527558cca6e08542696a24e70c809a753a3da10a9d4624e9581026dd527558bf630d8a16751809a435845e9169d5a226a72d026dd522fd90c2026454301a891e751a3da27e9d4e226a1c511ac192000998201a9d527558cca6e0854211a9a5a1639d4e22d80ba70c853e9c1894225b889a27f48b72fda82a2e49d4622688f20d3458f99787127518c2a70c45432fd89362578d06a209d4511ac192000998202c806a7549b822fda82a751834e3e68f2e026400300083432378015000c01623b800102ac1fa79240030058e7a08a8001028c82e588400315080160009bd26eb882e20381fa4b34003005854216380a20009e6a7939a7e07a8bf64bb893a78ea3da7979dde383880e4c2a17e392805e3c79b21000c016150858e02880aa0009e4a7179a7a31081ea8ff40033438cca2fd846a22da3da33583428a4800207e85ae3f78fd680c90a29108d3e25c9a4122dccca22d9c528939a6d11acbf63439c5669c80a60d0834e8a49e2e017a3da28d40ab028806a9c3804639e814a02e804a02a9e4a69e851a07a89722ea92f211a96b27b79e1e20895ad02ac0aa8f68ba6146851669a4ba72e98bf60d0a29200080062fe8c4a07e85ae3f5a4ce6994bfb7869a761fb81ea2fe4bab58c927e27089d658d88ea58b4ba72fd9e4669c851a3129dd102acbf60d0834e31140a302880a92ddcb2e3a749fb01a8ba5247c93a4cb92ee22689de87aa0fa5cf40ab7938b86777882e24740a301a8e7a01180aa028a3da2dd89fa7969c5e250889a2e94b771439c562e18b6e07e92fd27ecbf6332a3da33580b205283428a480020178a3627e8b76071896e34f9102428a0323f5a44281f9c4d2ddc1be97c87fa6b29b1a226894127ec9fa58c4a377919c566c5a8163c78e0279440a30289e4a78d9c5e0d3850e3e28fda07e85ad028c8b6714850e02849fb2e18a3502ac04639e8b8627e851639e814a2338b8602a80b220b9e162dd8c3601aa17297c9dca0489b0e226864e9074b77775880e2db970d27ec55e20ba861247c80e4b396fe276970d22dcbf6332891d163c54206499c267299ce16398fe14681ea25c85ae3f78fd67e08f528a480020018195163c192005854267299ce27e994e39e88b615799c22e184521634a3749f89da58f458f46592461639521285c8ae4cb49fb2fd8cca1438a35150c01623785411c6cc02019884a9a68719150c01623b85411b4c50e910454300581921b49bde15099ce01a8a1669f8b767978baa718919230f8fa23e289f92eac0baa0a9e3a0d38f9a4298b922268c8e2e5ce0e7774b77997871278e9c620d3850a2abcf8a3f681e216b4a1700581921b499ce39e806a1509bde2ab9c622e5889a23d88e67979e3a28587191b4c0160648e7a1b4a70e834806a64984b667246d3005819212586d26f699262ea9a261468b766f58bde3129bad2ddc7126d18b762039bad2eac6d26f68cca125801639e8aae6d18c421439bca3aba07e34e892b40d8fe11b4c49600581921b4892a30e8cd63609a7a2ea9c5d360ccd62fd834227e4d0f143851a69049fb0d38d0e27e88e6896a39628249fb69b89fa8ff9c51343d94e67198fe475a401335cc363109c5930ec49624a8c3a69e9e5a1468bea3129dd932cc1e24914c4b30d8e0e2038c823c685a930ec16e1258bf60d0834e3118c3a02ea82930ed1d630e99b9311c9fa7848c3b1fb8bfb20a92cd27ec1e269b492b997892a27e8bfa69e9e3630ae45682d834d2fecc429978bf60d0834e69b8bab078a3fd27edc52690834e1468f8a3f6881616a492b997871266f98fe0d3851a3e28fda16a880e66946d3125801627e8baa717850e7878eae81f8fde3f59f8280c90a291086d224a4bab2ab8e7927ec01639e819205b84963328bf62ab89fa13c80a22108baa28dc3428a4800280da441028cbf60284a178d1834d27ece7a2ab816e0528a1627e8baa14395221118a369884bab714994e2398ba7965a1e9285cbf6332816e125a65e2478a152e5c0b22e4e81a0484aaf052855e28d88cd299cec631a83b928dc2ba0b8882a962a5f1028c0a20d0834e8a49e12000a07e7fba4410d0ccca0d040a371480a27134a1766f9c5298888f602c850e87a91ae9cf49fb2fd8cca125891f0d0834d23bc1769c348df125836d064c016064836d116c8be11648cf157a22d064c496064801607b88164b3a5b249148bb07d81da69c48b701188a3316813d150de6a12d9bdd11ccc429b1a47d0ecdf32983436f1d48e79064c1926e0436b0a38225064dd5258e9d5504fe2c68d840a30d3950a81f409b7549f9e7554017028801604f819245b84e230799d67ed9e6602683be0f9836a71a802291d409b028813e064809a45b99d624d896694c84ea7909e661058eba2f9805a95d9c6a779904a415905a))))) (q (q (ReplayFast.packedGroup 4 0x475419301f9f963a9411f01fa67e107811e11a81920f4835e9c3817a00fa0de1178b9e1fe445f783835a69c97ae732435f2038e0e125835e20b845d11ac14205e849611a99a67759dde7749dda72a88c207d8bde140a45a3c685ad11ac80e2e1882e5c392ce5bf89da0d79e45117d2ce5bf971a276a6b25c3435f7929e4e7328bde1408c49047c41e01fa67e047817a050814e06483d22038e0e8b8a12a20ba72a5c6411f107807e99f8496059835e04781920db83d22038e0e16a8fde20b8ba25c68c8e9ca889a84a8a090f4d9a66999dda5eb9ca90dbdb9214084fe69f419373399c679697ae69d411f031882e04788164b391be408a5f24f68302533411f208811e7759dde7769dca72a8cca13ea07e24a9109047c80e59b811e383971a9ca8e5637792a62a786ba88c93d9047d1be7339e5e78685023ab962239d971d000c1926e080020479c320f19d29047c01606483d20db9b82000811e0fadd4e0fe9d290f4c19266081926e080020fd9d290d0d02289141930d080169c3800206483ea1179b460f49bad117c0169c381920fa80020479bd61019bad0fac0020fa83c270f80020fa83f2775811f02e801600083be39ea4aa3168046003846e8c5806a) (ReplayFast.packedGroup 3 0x99f846e0db85760f4880e02845b74bf930a3b7930d164e3960b2454322fa1c511bc07e050817a125a67e11b844e491859207b8541164c80e16499a67779dda70f9caa7758bde027a7ca3b8a81511bc14220b846d16ad8c66298a2e5ed458f3268046552454365999ce65384f616a8fde3f5a03213edfa69d4446f01fa67e05e849613e846e80e44fb20399a67779dda70f9caa332850e31087069d585b611d8f2e3408fd63428bf216b89c277388e2774446f30491be3a78e668d88c9a0b2846b8e58215047c11e0ef8192000445f01f83be80e411f000801604781910d7c1ee)) (q (ReplayFast.packedGroup 1 0x5d48001047c12604b8aee9ec40a3047800200580a2117846e67183da653446f10283d6716445f0058002047845e02843d303081c5028c07e) (ReplayFast.packedGroup 0 0x46f309846b11a8dbd117c0a2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9023586211809340),(2,14317174956040),(3,15828877659785),(5,67174460),(6,276136600306751655651071498),(7,7154040715702963204),(16,53577388),(17,195),(19,4511883238773978291),(24,22280832846357),(27,14869486973590),(35,28507736741),(38,5851894030295593),(40,2365478985834323540017),(42,8317819975393809),(43,13766481482372),(50,2273100658525699920039),(62,9293627408785417),(63,2310315555570870810),(71,2301059004598753235588),(74,13766483585673),(75,26887663753),(76,2374719880105242485391),(79,17623922625730),(84,27689557638),(86,4512023976262841487),(87,4511848054394542251),(88,27702433451),(99,61165221),(100,34421690533),(104,5316995106446513158),(107,7296520127323780),(109,3735817206215810692),(112,31453437099),(114,62743211),(115,27694546063),(116,605636406856062699580430),(128,15721588245),(129,15410374416960),(130,33471151769),(133,17488091906177),(134,12252776573075),(137,9714466960714244),(138,34421691949),(144,28642194053),(145,13449243308357151),(155,81555),(156,16937520819878),(167,40183944),(168,13833189533829),(172,16178928514731),(178,34424858789),(179,21380013195),(181,12875144177811),(182,576570044045287481059399305),(187,10066995192540174),(188,55399466),(189,41759886),(190,41757838),(191,21381065870),(194,30115183768),(205,5299931857844981254),(208,13352150043780),(209,10277415978813956),(210,10280715588489253),(211,20075359784997),(212,10280715587439108),(213,8636282449259699),(214,14315832778760),(215,9776435061265),(217,31854776485),(218,4973983078089495044),(219,8385581942858287),(221,10347922430381574),(222,10351222040580135),(223,10351220965264902),(224,2199440168532126289545),(225,10351222040579590),(227,6978554304994439),(231,16929599073415),(233,32125832847),(234,12530342776457),(235,9024747194634407),(236,4529722125584520842),(244,14177458265738),(250,8174877018182181),(256,8174062588158505),(277,1182883605215121791514),(278,2003297341852884489),(279,2365478987830956947505),(280,1705716888382521411653671),(281,10492234943714826),(282,2365767641249321418881),(283,2365767641249311967873),(284,2003333144297623049),(285,199463),(288,12804953034383),(289,17273598859435),(292,2180937726360179245628),(309,308826057677744204705564008073),(314,62214309),(318,7017952859361398823),(321,10351223251427879),(324,3699591022661129),(336,2003440555927818249),(354,13217237851665),(355,9024342141293225),(356,34424865445),(360,15418976682033),(361,4494151142557185719),(362,8599512944781884),(365,17488091873808),(367,25950509608),(377,14311925770760),(378,17626477194911),(379,16317984118956),(380,17074301029544),(381,2111383731701033481),(383,32812922551),(397,16791456991765),(398,55390856),(399,22349963628584),(408,3470298205608748542485),(410,7516089696315008020),(416,4758655063023684612),(417,16316367477435),(418,1809848127610818949571631),(419,32792193077),(421,16316367477419),(423,48063654),(424,17208109275802),(425,2365676651981670538905),(426,2001853407536357385),(436,10351839843208710),(439,15283955259563),(449,20218437193225),(450,5626939329051906072),(452,31327604361),(454,3699591431343653),(457,6274518812227080),(458,127681),(459,34425121467),(460,53573295),(461,6903811391202546714),(464,49112234),(465,7825385092896394),(468,34421692587),(473,4403832713893959722),(474,15415736556069),(475,32928518309),(481,1025256141130255059465),(499,3698763702738959),(500,34426681015),(502,34414305345),(505,2346201674310380974646),(508,923798378502990613001),(510,27702431825),(516,12111959062576),(527,8812358572575),(530,11406618723912196),(531,11406963394220548),(532,11406619798702596),(534,2143720755092259411080),(535,60140233),(536,55939717),(537,8385581942861871),(538,4042411690388635152),(539,14595962014340),(540,17066897736249),(541,1163855351607565386853508),(542,193305),(549,59070508),(551,32132915855),(552,17623922607271),(554,293118359199224309131521044),(558,7328115626091017),(561,1550128205238847148428356),(563,11773486374538),(564,108168),(565,501541105224551053938727),(570,16383207117454),(577,15970888681608),(580,8142874722520726),(582,6768205724679711),(587,8776878598490248),(588,16108059989642),(593,4088821907233353),(606,22591899693),(607,6019629290723229201),(608,2291985805262741009),(609,55670424),(614,34425402069),(616,16383207118022),(617,14321487285390),(618,16383207117966),(619,16383207115918),(620,16383071587470),(623,14183618093584),(632,3912966614556169),(652,23380216818244),(654,11970670340647444),(655,6556823548657215),(657,34425137303),(658,28639834772),(659,65383065),(660,32811362964),(661,16241463478317),(662,6777925769837701673),(664,17625670865049),(665,2365785725527471509126),(683,10312394461958159),(685,11547633910583816),(688,27017947271),(690,15490524221588),(691,61164077),(692,8741143256302126),(695,31863181509),(700,17072545414264),(703,4512334934207001),(704,99487),(705,66971873),(708,59089049),(722,12393708111573072),(723,7444104398663094806),(732,20217631100425),(733,67229899),(734,34418825929),(735,59093200),(736,67224265),(737,67224272),(738,34418831568),(739,25166253169710),(740,4619053597846736004),(741,8382761638875708),(742,5480285985354817033),(750,27432895057),(755,24606955550),(756,4259572252035567657),(760,12674429056479793),(763,44124717),(771,27432149675),(788,9024343213453506),(799,14222746780747848),(803,24755145314344),(804,213845),(809,8777846450663593),(812,22561443855),(815,33347178664),(816,8739490763428382),(821,15965227896380),(827,16451657373322),(829,81550),(836,14045642269201),(844,1244544569842616847),(848,8988677133934274),(857,34154060974),(858,32126883471),(863,4511953607513954475),(865,33619830450),(871,22279761463817),(872,28494080647),(873,32931145365),(875,67233493),(878,33614572205),(889,23380216818196),(892,31052357270),(893,2051487103507484191878),(900,4186389445971357833),(901,10870713509904),(902,30255718093),(904,6777925770114269721),(905,30115183668),(913,4620463864878575817),(914,34425137384),(918,23395376774),(925,17626471433391),(926,8315629300941372),(928,23129574041),(929,17623785514171),(940,10351221367918095),(941,13449173917031486),(943,4638688884015077530),(945,17626477227246),(946,34426713334),(947,31852922925),(948,34426711278),(949,34291182830),(963,65389249),(965,7009926146103710212),(967,32936921749),(968,7498148007314492438),(969,32932195507),(970,28642218644),(971,208749),(972,150076600002290857302412240904),(973,6795936312805322800),(974,66942642),(977,203529),(978,207625),(983,207631),(984,204565),(987,59091664),(988,22280833894933),(989,211743),(991,8989219225161359),(992,219935),(994,201509),(995,22076165223991),(999,66974433),(1001,17144094510274),(1005,217897),(1006,29039080084),(1007,2365785725809344235714),(1009,33461973652),(1010,2002345645007969798),(1012,213805),(1017,49114783),(1018,174921),(1019,5315868105148994566),(1020,8177645703238280),(1021,29031207047),(1022,193335),(1023,4472889954560543),(1024,215863),(1026,7335878853892539431),(1027,302813555995448008526360),(1029,204601),(1030,213819),(1031,127713),(1032,13352152929414),(1033,10492577332614666),(1034,4151347050742374042),(1035,163623),(1036,204607),(1037,208751),(1038,13449243308617247),(1039,16311526184591),(1040,8317831813843536),(1043,201541),(1045,207685),(1046,208709),(1048,55915673),(1049,8988677136304331),(1051,217933),(1052,211791),(1053,217935),(1054,32124522121),(1056,211839),(1058,9019316742717485),(1060,7588219999861902358),(1061,7516303143849202714),(1062,7444245549811274778),(1063,7083676930625537058),(1064,199535),(1065,208745),(1066,215929),(1069,8389301556581518),(1070,220001),(1071,8174891275718697),(1073,13689750181400079),(1074,6267293066358325),(1075,16309915047562),(1078,2165427133384499209),(1080,25028816327212),(1082,14183638325391),(1084,5480075911661640748),(1085,20493313791503),(1086,8177095811617433),(1089,8282786366043278),(1090,6597816280586419758),(1092,28506688165),(1094,62236869),(1095,13356179985540),(1098,4439367835568378503),(1099,4511425017161004164),(1102,10915478337514015),(1103,7931148401453188),(1104,8775229330510472),(1106,4511584128113225),(1107,8777707393747080),(1112,6489307264209416744),(1113,34426707169),(1118,34279874207),(1119,8953903049671208),(1120,17072546185793),(1122,7330466882428973),(1123,160551),(1124,20217631886863),(1125,14041347301928),(1128,33468265108),(1132,56979110),(1133,81462),(1134,6129158860989295129),(1143,15418168782906),(1144,3609646666627428361),(1145,1893942594608318991),(1146,4042272598797856777),(1149,17475181265439),(1156,8741134645893696),(1159,15421658409025),(1162,17072536498296),(1164,6777925769843994165),(1166,23799861805),(1167,7050091122668041),(1170,4474619265758016009),(1175,6202225922679304),(1176,23397544542805),(1181,25816289325),(1182,51726893),(1185,13218598908432),(1190,8949636777393680),(1191,28104034969),(1193,93238),(1198,8949633572717114),(1205,16039733695110),(1206,4042268743120986121),(1210,22588497545),(1213,26887659145),(1216,2310106995448637972),(1224,15969947823752),(1226,27416660013),(1229,15414409069080),(1231,49112218),(1233,4439755275991593622),(1235,3465179634828864040),(1237,15415752863784),(1240,4581578658210390537),(1242,8636469107268169),(1250,3284753071892364824),(1253,8812476094559374),(1254,6767926818668601),(1255,7047336037483065),(1256,25795244560),(1258,8738942885097529),(1260,8811376986659482),(1261,4186670233060135433),(1262,81558),(1264,8175029235775547),(1267,1173031919768537760022040),(1271,4474761653602254879),(1281,14595412535945),(1284,11565298634769),(1285,34155126446),(1287,55407795),(1289,14177456166025),(1291,17486880005263),(1296,10351841726713381),(1300,9295900658642953),(1304,81556),(1311,6777925770109284405),(1313,8949636802314815),(1316,8775229331034760),(1319,1959036858786611754014),(1321,31860023982),(1327,2165570139425099270),(1330,6837402350986378),(1332,3471452007208137568311),(1338,1996074744839839223940),(1342,4583551325974347839),(1345,34288004767),(1347,62223531),(1349,15415752806417),(1350,30108892200),(1351,8776879538801800),(1353,17622439926988),(1356,4185192348230111782),(1357,20081805642249),(1358,17626476957897),(1359,2165429058742013455),(1360,11565446801555),(1361,34286171823),(1362,9024342141291714),(1364,29978616982),(1366,23129574025),(1367,31317905061),(1368,4582917176167244303),(1373,33599605397),(1375,55406258),(1382,2143357926891024847368),(1383,66945723),(1385,1549749397164411139404305),(1387,17480565734463),(1389,8670639898856598),(1391,3357093515296004127),(1392,8988952414484143),(1394,16317849112744),(1396,16455825723560),(1398,17482437426191),(1400,17694653262532),(1401,13218747865255),(1407,75923),(1410,4582214044948660799),(1414,2346201810574659575327),(1417,2347211962708339753006),(1418,16037454372007),(1422,3912961640909321),(1424,4584398362236977710),(1426,13765127213121),(1428,5847829379568165),(1429,8176613290488468),(1430,3501384835707507844),(1431,2310106995454415413),(1432,8176613566010009),(1434,17281662946454),(1437,31052354198),(1438,16800081856565),(1439,8178672192017060),(1441,17488091873844),(1442,3356811078247153182),(1443,16455824940206),(1445,8873552934961),(1448,59089089),(1451,16383072345223),(1453,4583551327031819807),(1460,7895482452451898),(1462,2346201392622937601567),(1468,4042275347587439168),(1481,14183081222673),(1482,2253679302659554957861),(1492,61164169),(1494,8951424843301460),(1497,16180409634984),(1498,2069175407332450659870),(1503,16455825725612),(1504,32805857988),(1506,16385489084106),(1509,7438219821477905),(1520,9023654677039310),(1521,15348110280749),(1523,2180830556965990666372),(1527,11840996295212),(1532,16247773284397),(1535,9024412605598914),(1538,7858231926880297),(1540,31870261420),(1543,20080191621641),(1544,524607676662008246438916),(1545,66962073),(1546,16452060024975),(1547,4620463727171962025),(1548,4494292223381832858),(1549,7860431464978981),(1550,66974444),(1551,12803850663989),(1552,3067663768985819668),(1553,8774744931649689),(1555,9022546548644389),(1556,28642218649),(1557,58548289),(1567,53565575),(1569,4402949244878872597),(1571,9022547363430445),(1573,114241),(1576,17692776054464),(1591,16797538503205),(1596,8953903051244078),(1601,2143576213353649967630),(1604,1913118077396995599),(1612,14311925762056),(1618,67229851),(1621,17556950844057),(1626,8385998037736968),(1627,1921998196476869644842),(1630,130785),(1633,17075373451443),(1635,34290130107),(1638,63530651),(1640,4293630996130062383),(1654,8988814572872879),(1657,4620675176463976642),(1658,78981),(1659,2143575159334322085929),(1660,2180467588098120782405),(1662,67233979),(1663,17144362944706),(1677,4257390680574286350),(1699,1201384241361691401018894),(1700,17486887375534),(1707,17626476696232),(1712,23380213668425),(1713,9019453372170293),(1716,61165733),(1718,28633549465),(1723,12254117392437),(1726,16791486146613),(1727,23129311881),(1728,15420056707648),(1730,12806297312423),(1748,17556947698329),(1750,31853726345),(1756,12705962959327248),(1759,12117487939629),(1761,6204153826664493),(1763,6556892941333142),(1766,32795871285),(1769,26887657097),(1770,4187236625059776648),(1774,8174203805159465),(1776,17209721459866),(1795,16799270754357),(1797,9023990740877365),(1809,55937177),(1829,3176525659471366676),(1831,1025039121929406258692),(1833,16241731885115),(1852,4185333223974271023),(1867,90177),(1868,32132910735),(1870,17625670849193),(1891,17064993778192),(1892,7330603511881781),(1893,45956740),(1903,28494606482),(1905,3176524833227033096),(1964,10280714513697284),(1965,32528492181),(1966,67233947),(1967,30646815381),(1968,31586339477),(1969,33612735627),(1970,33476149943),(1971,16661983364269),(1972,16661983369922),(1973,17075374771400),(1974,67236577),(1975,41756302),(1977,12885122159762475),(1978,25028545501227),(1979,33460399240),(1980,64084155),(1981,16657541588652),(1982,15489718391438),(1983,15489719176334),(1984,49110701),(1985,27836912270),(1986,14251544090223),(1987,13766487773828),(1988,27017948296),(1989,26078940292),(1990,67239607),(1991,16455554409626),(1992,27432946341),(1993,67234035),(1994,26079992964),(1995,33065620103),(1998,17271987721866),(1999,17135757513366),(2000,16935246204054),(2001,17205947608708),(2002,217929),(2003,1182775449762871398929),(2004,4510438269624323204),(2005,16042292236455),(2007,2162420405600921417370),(2008,93855),(2009,32529540757),(2010,34284607647),(2011,32932193941),(2012,59093185),(2013,16861283309733),(2014,605636461956373033807925),(2015,27295045803),(2016,203557),(2017,15490522110117),(2019,32932193938),(2022,23801450149),(2025,199467),(2026,49716),(2027,31317905573),(2028,16311525660298),(2030,59857061),(2031,25010198699),(2032,64313509),(2034,65631922),(2035,45174949),(2036,46485669),(2037,17556679805122),(2039,201515),(2040,13352958760068),(2041,34284598967),(2042,23800393865),(2044,10383794401466408),(2046,13767695733380),(2047,32812947635),(2048,17625670315673),(2049,31455795371),(2050,3912760045882895),(2051,3842321375841801),(2052,7825388854929067),(2053,16318115456154),(2054,32928516740),(2055,32928516757),(2056,3068292482136298511),(2058,27425576073),(2059,33607466650),(2060,203559),(2063,51728549),(2064,17617195718282),(2066,13839362495620),(2067,16455287541928),(2069,31853726340),(2070,31455797931),(2071,10383794401464336),(2072,59853357),(2073,59087561),(2074,34154072750),(2076,27017948308),(2077,34408585387),(2080,12530075127439),(2081,970258039749507813892),(2082,7084107420474503),(2083,3470297994296363876917),(2084,25145463962),(2085,17625670343397),(2086,1182775522678407211540),(2088,55930521),(2089,66962103),(2090,8811376983496858),(2091,8812409389685402),(2092,32677140652),(2093,151333),(2094,16104159270543),(2095,34404911748),(2096,32931145362),(2097,938299795181423119),(2098,66945719),(2099,25146769038),(2100,27425592964),(2101,95914),(2102,49111725),(2103,8388202029718660),(2104,130809),(2105,11548799724179985),(2106,34425395941),(2107,13449243308358715),(2108,34418802329),(2109,17143951617705),(2110,67224217),(2111,67239662),(2112,67197093),(2113,25012299413),(2114,11972941305655381),(2115,1163753641890540521332362),(2116,32808217284),(2117,2365677497923269665942),(2118,31319215759),(2119,3027142627266276913689),(2121,4186670920545378345),(2122,67224280),(2123,17625667169945),(2124,26268053304887),(2125,2365677075780600967362),(2126,64084123),(2127,33749059778),(2128,6904022703862214704),(2130,2273154701721233337481),(2131,2310106995455191572),(2132,64828052),(2133,22588494470),(2134,14588952198673),(2135,4439684908055106198),(2136,48053902),(2137,6836302568296580),(2138,33468265096),(2139,4404040383354446901),(2140,81561),(2142,95892),(2144,65389264),(2145,16383207119558),(2146,3735959045364322439),(2147,8777703231672968),(2148,34426712763),(2149,4510276845343252),(2150,6019629290724015633),(2151,14321487261326),(2152,1144938179531180161463962),(2153,567737355584182770225186),(2154,27425578633),(2155,17624995580098),(2156,17694659297472),(2158,14045661966473),(2159,55932569),(2160,14251011682959),(2163,8811376985331844),(2164,64828040),(2165,34425131207),(2166,9024341595752584),(2167,9022483217872556),(2168,4151348977979720858),(2170,13764333998724),(2171,34291178679),(2173,59089097),(2174,8669125381270665),(2175,27425578628),(2176,27824829063),(2178,17066015),(2179,55918233),(2180,31869741716),(2181,16455824414892),(2182,4493763424453494920),(2183,13352152931974),(2184,29032788616),(2185,55915144),(2186,41759374),(2189,8777570231616681),(2190,21231855633),(2191,34426712814),(2192,66974446),(2193,26077105284),(2194,6837815472627332),(2195,3912760448536079),(2197,32939020485),(2198,28507738309),(2199,14866129954951),(2200,29039080072),(2201,16383207118025),(2202,8706511870202504),(2203,6777925769841634869),(2204,7613590855297156),(2205,16864779538629),(2208,27824827531),(2210,166693),(2211,9024753651254455),(2214,34410421929),(2215,66971841),(2216,8530729728574633),(2217,8314789874917933),(2218,2272450906453891683460),(2219,32122162831),(2221,31856090280),(2222,27829026458),(2223,1483949446017396906406933),(2224,67233995),(2225,67228389),(2226,5858906045942878232),(2227,13764332950150),(2229,4618734458151923720),(2230,28238771871),(2231,53311154),(2232,8389301825016974),(2233,62217387),(2234,27563746478),(2235,4511848054402947226),(2236,33611420826),(2237,30106267700),(2238,121509),(2239,58801304),(2240,2292093904227692564),(2241,39872543),(2242,4150924767808795286),(2243,8213862748890262),(2244,3699313055910415),(2245,34426707127),(2246,21388970456631),(2247,16454074603663),(2248,26885001241),(2249,185097),(2250,8177644761352325),(2251,34425379501),(2252,1717857518601909840912),(2253,10315903189158404),(2254,33350342356),(2255,17280318675652),(2256,605636407174237379394619),(2258,2003299476452690441),(2259,3752770632618889767),(2260,27694538374),(2261,17556538488495),(2262,8354456611933320),(2263,3176525669672703001),(2264,17623921838274),(2265,56732293),(2266,7895331027325457),(2267,16314218419850),(2268,13449243308651070),(2269,4439931887864602281),(2270,9024411665007789),(2271,59091649),(2273,7296517979840132),(2274,32939022533),(2275,11565310743172),(2276,1894190602793263113),(2279,12116923805232),(2280,3752846776486359593),(2281,16241461853229),(2282,17556679805063),(2283,62242513),(2284,26267917517371),(2285,67239660),(2286,6203733590430247),(2287,10281059185872421),(2288,4758337232893643780),(2289,34425391821),(2291,8174891812573229),(2292,130753),(2293,16447756654218),(2295,9024343484254936),(2296,6768202503454263),(2297,65383108),(2298,14183645102673),(2299,34426713239),(2300,166665),(2301,472938924028930770078724),(2302,25028546304044),(2303,1839195711235432463),(2305,8847939646900418),(2306,2001325298223685642),(2307,31856088719),(2309,10280714513697289),(2310,3176308505523016201),(2314,970295055908914351622),(2315,10736186664427529),(2316,7259538562764817),(2317,10351427123695119),(2318,27690344070),(2319,2001325298223685647),(2320,10351839440555526),(2322,32140284639),(2323,4620674420414973101),(2324,10351839037902342),(2325,20218434833935),(2326,12674015933009960),(2327,66972910),(2328,16654588001934),(2329,58531465),(2330,10351222039006729),(2334,2346201817042747686455),(2335,10351839440555529),(2336,16317171196587),(2338,15350261967935),(2339,1025597568283200200196),(2340,16035036089990),(2341,17625666899609),(2342,2003299475244469769),(2344,23110899737),(2347,8354669894144648),(2348,8385998717784711),(2349,16036109831814),(2352,16448426692233),(2353,17074300997799),(2354,16037454370953),(2358,15691170269833),(2359,31317904009),(2360,32935873173),(2361,16036111405223),(2362,10317281478887464),(2363,7860432292323373),(2364,11567326368388),(2365,10386268703705604),(2366,27291900075),(2367,10878103862289),(2368,56979122),(2369,2345768484110763827727),(2370,7860431487017005),(2371,17556946911897),(2372,24206461151824),(2373,14321486208139),(2375,7083486392946823),(2376,17209720673429),(2377,22276404709925),(2378,59081369),(2379,13238136261078581),(2380,61170341),(2381,30254925972),(2382,29851489467),(2384,67229883),(2387,49102489),(2388,8949636777934352),(2389,23376050819604),(2390,14043917923460),(2391,14592597373077),(2392,15489719164551),(2393,4402421487757457456),(2394,64072345),(2396,14043917932164),(2397,22279223282185),(2399,17135757513369),(2400,17548074373785),(2401,25924320133691),(2403,11971014608316948),(2404,8667955000596118),(2407,66955915),(2408,25811255321),(2409,5372203513187933706),(2410,5851883828957705),(2411,6556135953077380),(2412,34410420905),(2413,55385737),(2414,14663325914246),(2415,15829951401615),(2416,23395376773),(2417,66962128),(2418,29173309097),(2419,27426903684),(2420,20426538520),(2421,8810136270100629),(2422,25811272256),(2424,13207179926080),(2425,4511425017170179215),(2427,34274628767),(2428,50937493),(2429,66942634),(2430,50683561),(2431,23395378831),(2432,16385488820934),(2433,17625666136770),(2434,2365440418530687476269),(2435,17273598334602),(2436,31854774933),(2437,17073757835401),(2438,33347719848),(2439,59081392),(2442,33065618585),(2443,8104591520245897),(2444,23395376777),(2446,2292092253344393748),(2447,32927468181),(2448,55941273),(2449,3284824958128168584),(2450,9023035391968429),(2451,17074301029576),(2452,4638654459053195456),(2453,4510896698872389274),(2454,17626477223095),(2455,61186757),(2456,95765),(2458,4294759447143201930),(2459,34418826953),(2460,4185791312452470920),(2461,34288006839),(2462,8811376985311277),(2464,50381364),(2465,8989219360169615),(2466,23129574037),(2468,10281334062729737),(2469,31998188233),(2470,185157),(2472,8701967509033095),(2473,16383207119502),(2474,524902932689793821971462),(2475,17075373451475),(2477,81429),(2478,4403828865601927213),(2479,7438218999912997),(2480,8810963592098440),(2482,2309849326418641061936),(2483,53565093),(2484,12673878489058825),(2485,14252499100335),(2486,55405747),(2487,9024343482675401),(2488,8178672192017032),(2489,17625667194584),(2490,33485068987),(2491,17480550760976),(2492,27425586838),(2493,23126917676),(2494,98945),(2495,23110899743),(2499,45154860),(2501,66928281),(2502,27668024848),(2503,4187445390393037476),(2504,8952251372601934),(2505,16386830994574),(2506,33477206732),(2507,32936923333),(2509,27831131807),(2510,27694538377),(2512,1163753641890543205946500),(2513,25814970412),(2514,1922089187255280800900),(2515,34418827465),(2517,3746602165178009931815),(2518,5263726725977360900),(2519,10281059184822788),(2520,20081801185813),(2521,7259544751772292),(2522,13491067975685),(2523,22588495497),(2524,2291836020415978098838),(2525,2346778983819370078735),(2526,16317982808109),(2527,34418827417),(2528,8318034482592301),(2531,4620001234596689965),(2532,17622037535419),(2533,52769415),(2534,8812409389685407),(2536,4185541234463371824),(2537,6777926182828798005),(2539,4060607032258794630),(2541,8987298847103642),(2542,25814978609),(2544,12806291744286),(2545,8670225832431769),(2547,3753903139802347568),(2549,1921997983236976035849),(2552,7191381593590336),(2553,8705411282995336),(2554,4758338403674885124),(2555,7892238646667281),(2556,4257672150975017525),(2557,26883461766),(2558,17144073498770),(2559,34414631579),(2560,13215362743823),(2561,17625659043497),(2562,12185803234954),(2563,8601228251567149),(2565,2165429058339360262),(2567,34559082176),(2568,5857215542374697988),(2570,7367579016694916),(2572,6239682897714825),(2584,8389299535413806),(2585,4294759099380866698),(2586,8811376985331849),(2588,108184),(2589,3176526907431739439),(2591,2996169743513440806),(2593,12805624387215),(2594,15899211672722),(2595,16041757743241),(2599,32124526239),(2600,16449771231375)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31306,get4 s31306 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31306 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b8016950a3b63a98e9e36d8db22cba38a8868676159a2e119dcb5e8e381be1a98f2619d413f04f8a093d4cf52a1f9c3d3d4cf520f2a5aa6eb4f5364983c6669467756b92a67729c4e19d9d9d3aec8ee00543d3000801615084f20f483be16e80429c3846a24e8f5234288ee39f8eb93d4c0168ed8e9e39b8e6a88d821524ec09e0298e5e86a8d010f4c00200585420f4893a30ce3b63a982162b98db68e2a1d623f493b00085420f4813f005a3b60858c96011813d150c4ca1d443d30f48f5212580168ed8ea63a78e6e085a72e36c85422e980160858dfa13c893a159cd52159493b35687fa30c9c5679290427919cca24e8cce9d5454315092f616043d33d4816e0598cbe3a98e9e8b18e2e38f8b262c68b2e32ea04e8458bc63159fe226883d21604f5317580013b1e1d6524452b3b185292e5cd0a3d48e7e22fa57641590de3218c8e30d8b9535acd763408d0a3d48e5e016809622fa576412905a4288f4e03d83fe6f79bda33291092e9cba635a9dd60f19bd53cbdd960c24e036f483ca7154d076f784aa7354c4743990ee7e99f823118d066d89cce0ff834d341cd066079bde43d9a25341de5e43d9a75311cc466734bab031a351150cbaa1508d0678d9e3a58e99bd341cbaa0d38c023e68f2e3808b9279688be3414b932e49eea7354f5320e9e353c6cec678c852b23099bd148c52a1484ec722b88b26714ebb37ea81539fcbde2fa9bd9342cd0a7964e7b7919bd20ff99c124ecf2e4298c8230f893a8fe452b14a9a421479a4d14ac53614a9c1d397d92667284aa6594e4f3849b9e1889ab1384c61e1939af1148da6a71385227304d6b35a8ba5381d87e0508e5a05e807a51845631589e49380d9ca67390e267145436f69bde6f599261509bcd372cdca6f599261039bad372cdca0fd83fa6714dcb77583fe6694dc77979cce14c9a75360c1d6079800935ddcc26f284aa7874d6b0f883ce6eb4d0f29da7e52eacbaa54c446b11a9c5d342dbd612a9ccd2eacbaa0f383e66494d0779a9e5a6f69cd26729c5e2faa499340da7a328da2612a9a4d312cbea0ffa4ea6074c4765990f663f4c1365999ce14c98fd2eadbd667183ca716452f2ea852e718851e7354bab7309e221499c4d2e9dc5a6d183fa70f452f14e852e7074b933328d024388bf66f54943715994e0779a4120edbce12a9cc5158dcca12a9bd111adb4612a9c1d117e01e0b8400320b85620058002117894220e9d4e8ed9d522f784f211a8dfa27f8ea636ca3620648c3231983be3209c3243484768e7837920ec016000845e250846a3138c128ed856727fa361158c016000845e250846a616985e8ed8d666528ea63a79f1e0648b2e3578bc63138c663178c6220e446b37e9d5239e9b8233c8bf611a84f2158856670c9a5a0298ba62e49d4e313954a20889fd2e9ce7a11a856270c856669680a613c9d526e08bf60528cf237ea1923538d5612397c205d8a0275287fa2e48ca27534b938eea815285c3ca660449307c998111ae54211a446f0779a5911ace7a33c8491117c002005882e11b901e11a8ea611b81922858b9211784f236d8c263a78cea2c6a3b665289fe8d899fe35489fe01f9fc205da38a28083be37e8ba6298844e2b981221fe80922ea4b930648e9e39a8cea8eda2367b689fd285c46a3a9846e0648e9e33a8b2e2c6a3b66528d5e2f18c4e3198c5e3188d6620ec07e7f081762e98a621138ae69caa1ea269446f20b846a3a9a3b63a78e6a11b445f3a98c26319845e8d847ef20b821511ac82a3a9846a36ca54239ea07605b8e9e33a8492158814a35a8e6a652883a2858c3a491919e55ba3620bf87ee354942a69a81865614a17901845f11791bd20ec46a37ea54239ea07605b81763a78cea12485620528d6a39a8b2e8ed994a20e8a1640789fe0bf483b313a23632b8d5a00e883a10f8b92269446b3a78cea950849239e85628ed8ea611a882a0858c4630e956e5648ee2565446b9508e7a3a78cea124856211aa2c6110446b3a78e6a8ed8ea620a8469311cc4e356a66e7b54c3b30e83c20f69bd530edb460fc9c5930ad642589493b715893a7144bfb73284f67154ba73928ba63954a170ef8e7a1588566111806a95c95ae2854bab7919c5678b8be6a054ba730998312e8cb669d04b9f7f882f90bfdfe20bf4a3755a83125064a176f29a6a7869e1e7138bf654f44ff13f9a4e13d9a4113fc4fe80848bb22e99c207a98fd164c442319a71d028ce121144003005800202885927b68ea6950a3b63a7819220b8e6e36c89fe84f9d2a36a8db288d880e0e683926c292a6749867275049ff46f91ca3b991c1247c07293c45930058002164891d27ec49682f4943005891f20b88ed028c00224780a124ac07e05d8361247c17684048f32a08b263b148ef8ed8215233c15623348e36ab821522dca7226c445f1fb9695028c45e028800200588b606448df83e8b8204b48b73a98e9e35d8e6639b882e309841a11b8046203cfa667f8e5629c8c71) (ReplayFast.packedGroup 6 0x25889a504fc13e325882d1d4de4667088be78b413f04f8c96000a2fa34d809a02c875104fcc9620b813d30ec35e49148170118e0104fcc960008d36205800213a80020b68cda3138d5a5749f06301908e34d8c96026a88e011813e30e4c972098d01250c936259896278b99c242b8941205c4ea117481304ba1562b980be23f45773a48b390b6c2da00085760118ed239e8de237a9ed2543856733988110b6e6fa15d800201182da33982163da8565204cd2a30599f9203c0328b345672038e490b6c0028be882600082da1368575133c816204413f04f89da38b42db08584ce0008c0615d85662f18c9a34d8c966028c063398d2a9ee985a0b64c97085800215d8c061598c9a1754c5763098ae9dd979d291c14a80a44cf29184ce20a4a47133809a10f8d35159cce634a906a27f9ed1133ca460008c0615d8ce6133a40e17b804641a8bd688d8c96315856625289b228145670008576903a6a6133a70e17285663d9924662a9e4e69c9e163ab950e255958a8b6a505291c21620a800215d82168b985c23d4917d268ce7a46091bd264e2fa0004577000a2fa83f8575160c1fa124457715d858220b4577264857514bc81614b499308585823ae8002345906a011a23611045770008eba160821615d81422648d22346843e1108e7e01a8cae32680460488aee314499305e806a10f4583160a6fa5298001160e0fe3ae85c2085858216e800205089a22588a02282a72a05e899232b80828ca49a316081423ae85c208585ba0008a462c090c2255844a87580b226881c5430c17a01a84492c0c0462c050af1449e45291c04605085ba170821641a800210e8c9a7b48216291817a01e829e0c24a470ae826e4eea172291508f9bb92fd414e2e24148b2e83a506b36a9f25291e7fa291505334a8ce28b850474b3930a3ba92fd410c43a240a64d3f8d11a259808296781793f6d7da616849a0bc4f6b305a0953d9d58e465924690c89de9b59571159cf661594ebb9be8eb9314cfa63144f672db92fe1da81f2649434305a83413aeceba34da24235a4ebb340809a39f845e00088e2890875115dc4fe15da86139fc0b292c84fea184753117809a4b58c3a1d485a29eea6ee2768d2604f475370c87526e04c3b752a34e715445f30e9c328ee9d4d026c45e0269c3139ecd229134e2f085813e275972e3258e033e9a1ad35ad56e5638eea5644d3755b958e3b99595340c00233ac4e6175436f0db99a122ecc5a31aa49674e80a1100c4026e099820ff9d4d11bc8ba11b9981312c41e23d80727c343af37b83ad228c8a28004c4784ba4960ee4c3349f92f234d930d2e5ca9e9a84b9369e84a26934707143a05e1c1435f0d7925d11bc46e752435f0d781d6696463f22f863e95d4b77399a32d285c1f2792493b02d9129142c50a7fc919113fc4fea1d48ef3838c49228ce2e38fa14a04747530f183c274a452f2db81fa4b2445f0268a166e042ff5d0973e3b7974504fd7465bf8ee65cf404328196ae282400301081760008ea6652845d000c04205d8752000813e0bf855624e42ff04f804205a817200082fe7fa80ba01183410bfc13e005804205da70e0008e5e23b852e00581769c38e5e05a817224d8ea63a78db62cb8e6e0bf85ca0ef84262e5a1d6257951e89542ff652a3b600585c21548d7634080460bf88a25528d0a31b89b22dd95da0ff8eae6f7452f005804205da70e397813e24d80022e485ca0ef84262e5895e14b4b9300580428ed85b605da70e39788ee04f893600084f2170855245f8d0201180de07988a235a895e39e48ef04f801601081769c3893600088ee17585ce0ef84260e48b9630c8e492ddd586491818650a4543011a23504fc826010800200588ee05d85ce1508e9e39b8ea636c8e6a8eda70e11a84f217583be37e89fe88d8d0a39fa816029880e1568d01010c00204f84de01f804261f9f161178ea504fc0169be813d14bc0169c3a3b61d4852e16d413f04f801600088ee2e4a72a2dd85d258a84223928e568868c6a30cc836308a3612ddc5561548b768b84b9304f8b9224e800217384ca00585d21098c3223ba1d61088ec63118baa2dd89a1311c9ae1fe9cca793853269c4c33a18893b31989392e4c01623b813e000855615185520118ea63a78db636c8b2e8e2a36226a8c5a0e48c321fe9e4a158904278b8b923118bbb01a9f0d2e8e3a2774493b8ed8e9e33a8d5d1a9cbba4bf467772a9dda12a9bad04fc13e9be8015159ce02670452f15881f2397413f000813e174856617384ca282801623ba72a32ba3b63a78e6e3958dda357852d159c00204f85ce132816e059801615988ee174a3b63a78e6e27f8b262c68b2e14b8d66357888e31789a619d8ae616346772e8a10d163ca6287a844914bc01614ba861159ceba000813e1748e9e39b858d0f4c652794413f005800213c85420f48a0a226813e0ef85ba9c3846a24e85663428e7e30fa429159c5ba0108cae32a8e76085413f00083d2280813e3ae85d6)) (q (ReplayFast.packedGroup 6 0xa9842a311841a22e80a2a0183b900bc0ba10a8c46392841a3368c661648fa6a01802e04840cf0a98002033a2b60d540cf03382a604f80020ef835610984e617382da0118c520bfa0ca3b48c6a37883ba7b4987d0bfe2e663c8c123718866383858a604975e16d98f261f82fe0ee9f6227694fe0609a710b6c4e60b685cd0d5c0ce0db83560d790450dbc2a6000a2e603380460db98f2318927d0d5c2a6000813e0b6ccda319a3d235740cf0a9813e00080ce0b685d2838804616383560e0e2e60db42db03382a600094a60b68046033813e000846e423a2423998cda31997fd0b6c0ce0b68002258a21a20d8c1a98191190b6c13e0008c5a3018a623368815033c2a600082da8ad800204f82a60b680ce14a42db37e82a604f80020efa2fa3da8ad2392a1d61148daa36d85c644682da45080460e0a24226b84d624d85f23c685d65c9972d17cde2e670863e79145d73c692dd135c7fa6709a7279381d630c43833368c665a38d4235740cf3168c06924a4e632e802200e80ce8a39eca2b9890e6a48d16346905253a42db0b6953a8768046256835641442db8758a0a2818d1625289b2319a0e235742a70e0813e0a9842232542a70008382139882604f855601182a683f85d657982160e482da41aa1d63b19ed226b9ef61fe9da67939e1677486721f942db15580460e485ba0b68d1641443830a9800217c84ea0e0882e35a840204f800208588e2307a4da34684d626845f304f85f20e48382000882e0858b62399806a250804623c8ed239e8de230eded287349430858e66336a0ea13545f30e0800217c8216411846e2588a02355804639e905117cc3828f48e2d0e0c13e0a9838217c80ba855a12e92583b5213e12e85545f300083820a9852b13a840230e43830a9813e0e0a1d639280023da841a0e4882e17c804614a82da84f8daa7b39ed2339a7269c390523158fdaa1a45f33da8cda135884d0e0c82e838835e42342a70a98002301813e31685f20e0804620985d63468e0115ec9be4bf438300082a604f8c5a17c8c062088cea01199e6423894211b838215e49430118962414a2e2346894133acc5a17c8c0633684d627f890d0a9cad204f842a10980020a9804629882164118c6311b8e7a314c9624144a63011813e10a84260008c063168cae6798a6242342a72b4813e0008c063168cda0a94bfb16099812b4c13e109882d298c46e267c96228249433e9a2c1238cb6204fa3d2399a3ee25088f28c5a2423b48d6a2388a7610080ba37d4943399a3d204f800233684d68388eca8b18d6a37ba4c2100490f3168cba2b98c510ebc3ae3b442a713582a5213c9fe0b6458b24d896618f9e3a69b85327314583659849a649452f016884d14acf6a67944ff2b483ba0db803243344d73198d565f0443f9f897090d5ccda319a06a5058bd50b6cfa639242a739f821504fc2a6318800213a813e2388d6a33a845d04fe0e204f42a731882da000843e139a8a200082da04f8c6210f84fe1398e662d88cda0d5843a01a8fe23b28a762a78a822a588fe3a6a1ce305a0ae8ea82de0a981210d5c0020b6813e318843e13f84e60728e663368fe217384f23558d4e83890463b28a762a58dee410890e3a68c160d5a2161d089425b484d64f044ff13989622808d5617344d7241852a5bd97323ba972d10fc0020b6843e3138a6110fc43e04f80023498c62135a2e68388ad2411858a13ddc32720851e75044d710f813e0008d1e111c04639d443f00082da04f8e668be8b623d9a2e610f8446135a6320aea5b605644d704f8e6631880020b68cda01184fe3ae443f00082da3368f66358a2e6318813e399a2fa3758b62430899e10f8ad241184d698c82ba056980661684f60bc44d7000a2e61608bf910fc13e2d882da0008cae10f806a87a84d6616852e62a50c30008c063d9a2e60b68cda318804613f8e022b44f67000a2fa3d9844142bc4da2914f670b6813e35580023368e66301977e136856e0508eca2a7a3aa4ee81c53aed7fe2b44dd704f80020b689623758d4a2804dd70008962318813e0b68cda280a31e2828d568b984fe2b491ae375a72a32ba3de84d4d678fa972e5cf89ba5d34bfb2fe9d49340c2be2ce4c638f4813d084c212181458f593963e3b9962104fc58e20b813d1fbc962a23413f0b6800204f87ee1638a62336906a37a4a638be8441163c2da0008cda298855a3578c5e6a487ee04f9d3a8be844a01a858d298c13e3ae80020b68a623368d5e17198123598c623404ebb0008a625294e7f27f8e0137ac9fe88d4a6304f85c21fb85ba0b68dea00085ba1708cda3daa1d6885895625889a63568c5e3958a6229e82fa0c24deb0008cda10e8c4e5df8d5a25589622698a9a0be9eee0c247ef37a87ed38bc35e16d4deb085813e0b685c6170a06a7ee82da04f821617080021718d663368d5e31898123408bc6505a06a37a80b2050806a98c804a518820e96e8dbe6e6968537ac2da04f821617080026a48449340c922) (ReplayFast.packedGroup 6 0x49988960c4831e082944e85c9379082c8962cf8aaa373a70e1e8a342276831e0c4a13245590aa0828e4639d9f0646a9456870937d39de70e51191a64dca20209895aa8a0a52e4088fc65774e47512a1724dd4e2f70592626b14e035f78895082d1aa38095f2384945638b820a4df4e2f9288895384e6fe2254e032258e02518a6f5380c21e225a70e56ca14e2779265225c89657b4d53354a60137bc1720d04deb0f19c59135c7ae135a0ed378cf6e257a535375d13a3fe9231371c4ba1289cce7368e0a72a4d879e38d8670484ae6dd4d8712984be7474d6b6999a763829a81358c9ca5bd4d4f1d8875a54a4d4712b9a1d344c15693e9f3a2ce4ceb8a99d29325ca560529fbe123a60e351a1ed033c0ce4934c6b09a9b8e1a746a733a86a5318d9ee4ed8c620f89951138c4e20644c67326a6e12f1cf267c9860927fdaee256c95a191861a6aa47b354996a1039e6fa03946cf2c98b1a8c3a13d171c9fe1ec45bf84fa379039c72a3448c6a03986ce2f18b5a9879f725a88f0a2e085c616f8a6a29d8a7a9dc812e0bf99b668183fa13799412f1cb0253d46cf94aa17253d40e731a8bc63258b5a9879f725a8a52a3c2a37e2e085c616f8a6a29d8a7a9dc817604ba25a03986ce1bf91b63194c971f28c9531acb0234494fe2da87ca05d8bf918cc6327484bc72f18d1248991b64bfa52a3c28b8231a91ed344c72a3448d4e0c4975e94a8ad1353d30a344cd123538d6220f81760c093f5358c7ca94a8c95353cd1220f81764bb4d130c48bc72da8bc5325c1763254bc71f281762f1930933acd1233a4d272b88c324084d030b1874d33ae36a5cb4c97081973d319c0de66b830233046cf0a08b821b38c6531acc6a4b74a6329890611b3c3be1b380de8b54c6b319a5b21b380ea8b54c6716f882d318dc4277d83e666a4c576e6a1061a34c53326a6e530cc1023fd49ff30c92021ed89fd1ecd2aa48b87b24a049932b98991311cdda2b9a6dd1e7c79e52b879e58487b25a44c3b4d18cbd30cc7ba27f4c2b2d08b3e5ce4c133469ece67f8e452fec20653740e74fd93fe4fa80e631e95992f1c2064bb486b21a92212eee13a8159af92ead68288e9295298c23e2188a611e9c5de37387a52b7c30252c4ad30c09409299e4fe4894a632b09f15181e10657f86051e9e31a1a4479f1e7948e1e996051e7c79e5da49ff49c87be48249d32578c2d26cc9ce5c049a38be8191264cdda857487381d9089142c3da142407701da829162c87216249832878d01256c642384445b1028459252cbde91649431088bb9247c5522ea491b106891d244c9662b7490f39a8d85238c3e682148bb376a115228c42298b487b1d590c9219e236394484f011a249000c002757481b3b68001169c9d24af459716585a501bc26201b44ff1df84fd205c30e4bf47e70c592250dae0ce918405301483691d4c30253f445352184511cdcdc226040bf02f9efd0a5c2560a08ac60a5887a53445d717581211b0c066923463f05ea1ce0508a860be45f3354a37517ac7965a245d702d80be7d0403b175803a9fd45d79fd880e00880b22e745a71b08819164e3360d4458b4e693a915acae2888452b7f893b913fc7ae1ea9469135ce621cd44cf50683024d44453114a47a5a9446f4b492fa3669289114c91a8f894890e4c392502442b0c1831a48343af0eb92060c6931d0ebc3060c391d90eac31a4a5439b0e9839a4ce43a70c1830e47b43a32b191b90e6c3060c692250e4d33a20f93f50e0c21e98e436f4f393250d5c31a0c393110bfc2fe03780e64fb42ff4b880ea47c413f492935d033d36255e402f3d28681005c002005400f4638701000c13e00b8826003800215494a500bc2fe04f800e00ba2ae20b80ce4baa5b601aa4660d5826a228a12d0d5d2ea925a5bd0bfc13e00b800e0bf80c6924882e8ab80020eb84ea1008d350bfc13e003802e8ab882e033813e0bf83a200b800213a882e003a2ae8c58d361008c061578e7e346a70e9ee8bfa9069b7d0bfc00200b84ea04f800e20b80c696fa4b62eb8bc61008e7634d42a700a807a85b402f00b82a604f800e0318e5a208821639985ea0e98a650b6cd7286940a33c6875100bc13e00382a60bf841a20b80c610a8c46392800200ba24227fa46601a814298ca5b60289fe20b68ae624442ff0a9800e264a646a01813e0e68452000882e3daa0e26a4858e42382fe65a899e011a60644684ce07ba7ce5bd42ff339903e37a89fe16942a7003813e000856a0e482a610a8822919806a96d80ce88f8e4a0b6c9fe36a8e927b38c390a9c00e04f856a20a80ce04f800e15aa23e20a8002264845232b899e4239d2e6c099c207b9d49033e0fe085400f04f80ce00384220a9a2b6000400f04f80ce0a980020b682fe0038c660eb882e0e08c290bfc2da0a9813e00082fe011882e0858e6639e8ed29968c6a13f42ff033813e106842a0a980023368c661649f1a35742db04f80ce02e82a60b683aa924884d0b6c13e03380ba))) (q (q (ReplayFast.packedGroup 6 0x50a94da43e94e11e2c26a0a78242854a1f919ae17248981a6609832653c41b395a94ed069c1a6540930e88a946208e823221391a60c99761069c1b21e481a646a43833e9946106cc7920e081a788a946206981b23e943832ee8afa53b8ae22c487923aa87ca0e095ae1e282c64a982e201e826a087823219a8dde85a91ae9e588da59a90c119ac2c63b694fe7c0933e1b8a7a636682d617691261d8866946bcae295f8dde9f14afb95a9c4608f8a62378a72d0e0cf023b694fe1b8a7a644890828eca37252c8afa0e0a1791e4e1721e48f0246ad4f2418c32648947931f283aa85c94721e48eda53f8dc21b891aa0b1a17a418821e53b9f7a98e51ab1b894721e494b21d59dc91d3c2c685e8e721d3933e8b98da67bc51a788a8ae208e823243fa73a88842cf0b38049394d0e6394519f0bc919e127849a5f6519f61684a65f2519ba03814a13b5187241a1b244b5183125a10145fdafa2ee517718b9b7945bc07a0b7a0ae87342ff3c1a4c504fc2fe04f516b7768e0a796514712b9c8544dd14644d9d7d451c49e12e9d09225c89645184ae9aea7a274a51477269c7e3829c91450c0e6172881d44ede9273a84ae786513712b9c9144ac0e67f344fb11d84f9447c3de91f51172069e71443de4a6f484b675242ab33c8bd5011c0460aa4243011824117fc04617f4bcf0118bcd349c0463494a630118a611b3c0461b3510b0119659440c04699245bf01185bd304c04630441af01181ad43fc0468e1406f011806d0d0c0460d043b301183b12e7c0462e750ef011a1a139ec04639e41b701181b5439c04667f50e3011982d435c04653250cb0119f45430c0467d45053011a6c1411c0469d250430119f5d40fc04697c502b011a165408c04696e501b011911d3fec0468784ff70119f293f8c0468a84fdb011a2a93f1c0468914d430118d413efc04684f4fa701190213e3c0463e94f670119fd53c6c0467c54efb0119ed13bac0467b34bd70118bd5012c04601247671278765225dd7e2259d353b7d91a6ce83de6d74ed312f8ed266c83c66564ed30fd83ca7124ecb3b29c061299d093b2c4be12b9b6d3b1d67a2ee4ebb3ae83fa5944ebb6d183e26eb4deb7758dea6f54e7f127991939dc4ae72243d339d83d26f44e77190864a6ff46b74d386b61b686e64eb44ff13f96da5354e4f2bb8e51391ca822a3a0ad38bc16a05c8529384d86262197b114ac04614a404f507804d380d1de1d7a2f52fec3f665d49c35f997ea2ce49bf2fe94fd15ec9be15e89c2273973d26fd74e26f89da5cd48b784a88b61ec499301189923e94def05d82d5375cee21d586e2850a3b1295e2f22df49ff27f8e4d13bc4ee29582d534adbfa6ff8e967004b4b36c8b49059c1660b543ab34a93a60ea966d2eecbba2c0948134acbba85c94812eecbba882966d2eee3067eaa52a5a04b4b3a4a0ae34a4ac30c4929528cc0468878046125829e043834287f448739c8485266df6e7ff9f65165c75a16548432069e29165cf8e16543632109c46210899a3b78aba89b9122420a13244d90ba4498c9219b8046039a17a51882e218194aa0b082be28ca51253289b60d8817248389da52843630118b3252a83622eea74a38b949e3a58969210c99a3b78aba89b9122420a1324498c922108a322b0a17a51894a92b0c99a3b78aba89b9122420a13285ea20e52c499b08f8aba3b7a26e4498c920878de685c94ed225ce0a76042cb0b28d851ffc8961ff895b2029dd9225dd521fd9d35219c4be6e54803200881920dc806206461b76e861a77a478f5b096ba21196bd1dec77a51996161e5960d1dec77a1e396191ded4b61e494991ddc77a1dd94750b5c2d603fa1729d140ff0b5883603f88969c39f628f4926e571831e4e1a20e57a872a57ea6b64c042d703f889621983160c495d649b82d656792590b5c2d622588660c4926a03f926e0c595d620da70e8a7a0ca3628dd649548670b5883603f88969c391fe517945a0c995d6219943a1af895a50f85de3bd8bc6766495b22591fe0c995d603f959e517486722591fe0c995d603fa0ca51742d738080fe225886647f918651783260b595d5219c0fe22583160c495d649b916a0b5483749480fe56e88960c4831e50da7164d942d79439b526558efa60e8e668908daa3368fbd0aacaee09a82d60aa806a7d442432b08ded082ce663bb899903fc896928937e08295ea225a70e2b59c4608fa20e828a1be20d80fe0c4943a50fa13245790ba219944a090985289c8c328914867225a70e2d089da2d28aba293945903fc20a57aa0a2495820a57aa1be828886656f825a49682b69c3925a84c91564008dce08295ea08fa56a6b68f2649485de03f895a1a4486747f820a88395e917fc5fe972886537ccdc28234bcf37c9029082ce1208246633708aaa39882b61eb824645491564068c9242aa58e51f86628af420b2f38896928820a49988960c49456953937d082d5ce4a98dce2258aaa2cfa70e1e8a34208289ce499420b) (ReplayFast.packedGroup 6 0x18f4b4b1258b49344c4963444eaf83682d5325c4963254dbb36e82d53a0d1020b544e313882d5213c84e0b54e7b1258e81039c0e60b54e63125a1fd21cc49621c4e1f125987d291c4962914e071258e052ddcb760b543b312583b1383ce7a0b54dcf12590cd35fe32e0b54d231259559346c49681d4cc31259811304c4967e14b571259fc1057c4960574b53125955d2d3c4966bf4b471258d7d2cfc4967ef4b0f125a885120c4961204b0b125a7b92b7c4967ec4ad312595e52a9c4969a24a5f12590e928ac49644b45ef12585ed289c4968854a0f125a83127ac49682a49cf125a8a11dbc4961db49bf125a60d261c49693e4977125957524fc4968064917125a5d5232c49698448c7125a0b122dc49683448ab125a5ad210c496937482b125a4c9208c4967eb47bf125a3d50d9c4960d947bb125a01d1ecc49686e4797125a0811e2c4967af476b125a0b91d4c4967df47471259f751cdc4967ce46af3ba82d51a4cd1a0b545cf1259ec10dcc4960dc44d313482d5137c4de0b544e713982d5136c4da0b5416f05b82d5131c4c60b544cb13282d5172c49617245bf12585cd123c496123448b125848916ecd220b544d712587450e4c5ba0b542ef0c3836283e417b05e94cd0b2ce6a3a4884d0adc5be0b5424703f818205d92ce4c38ee2407930905dc18240780fe06092ce4c3930a05d92b68ec915642a82462be92fa2ac8df22ee42474b391ee0c18b02489417703f92ce4c3930a05d922640fa17905ec36283c4177060a17a01e8e720b18b5a1e5883e4bba06605d92de0b58abe0e98b122be8bba55d896244b92fa1b887625f698b637c84b63cd40ff0608f0e0398b5a94a8f0a8df9f725a88a6a29e83a205e80fe09182534c2875250242470608f0e3c2a37e5a89f7229e8b5a0398a6a0e8817a03fa52a09192b62b793c5091c1823c38f0a8df96a27dc8a7a2d680e629a83a205e80fe26d8aa694a84d609482b60e4940e4ff933a27a82464fe9152456887e324907625f8af60bb4253060817a1358f0e3c2a37e5a89f7229e8b5a0398a6a0e880fe2a9a52a4c391ee4be9226283825103fc0e603fa6f281d89620b242533708b52060883e09482464bb915627aa71a42442b70ad8181135cf0a2e0a52a4b793ea0adc302135417b0608f0a2e0a52a13582b605e83024fa417b06082b6135a37e94aa15a06082b6135a52a3c3817a2b443a39e4a1dd05ec2b6135830213582b60e886ae4209f722a996a23c2a52a50382ee37090867d2906e1a496a226d9f7229c8a6a3c2a52a0398b5a24d88461eca1de159893e4f182e22c287ae01e8eb605ea1fe7c246af41c96a226da52a2bd8b460c093f627aa19a4fe43a30ad84d641783a22d183021a4c2b67dc8a6a5a88f0a94a8b5a50393f627aa7924fe93c61cda0e64e4a29a4d643a341f9f722a996a23c2a52a0c082ef0bb8d8a3a99eba0b88962087a5564fd42ef6b08a3a4fd821e9ff82e10adc4d65a89f722a98a6a3c28b828dfa52a3c380e62d6930e47b930a4be92de3708252283869287792ee4ad8b4639882b61eb82ee41f83a22ee42ef2d58f0a3dd908242682ee3ad891605f8d2e22d469328382523708b5626d8b5a27aa7924bc92b621f8b4e39882b61eb90923c891224178f7a45582ee3ad897642586921ab8e0e22a828628a88c91abe11e387469328988c5159d94a4da9eb9135d6a226d9f722a98f0a2e0a37e94a8f0e2ee8b02489933a54094fe53b94da2d48dc21bb8d9a08880e222a8a5e26194b213594de27a94e21cd94728a68cc23cc44d70e88fea56944572069de5060c78a03980fe159881a06096e21d78bb9060c78a0398182135845683545671e281825cf87ca081872a5d744d7060973e1e287ca3b68f06484445781d856695041832ee878a03980fe06096e21d7881a2c0a3d253c97621eb82b62108f065d78dc2135845658f85da75085c244a983d176c4a21269e1e8be9bc9060c78a56797622c094f206092a61ee825a37392fe39c82c62ee874a34085da9b686a25d389be061847e27386ae1a486be2088f065d746af1ee825a40190023e091560bb8b0e20a8eda40e41831e292fe56797622c094f239c82c62ee80e603f8d02060847a11f86ae1ef85c282ea3d644a958e1da93965d3818668e8eae68f8f065d786ea68846af1e28e72340818211f92fe2c094f21ab974e061881e273c78a03980fe170a0ba44a876a68a47bf20787891abc1821e28e720b18922995881d060c78a39c8d024bf959e5d88b0253c82c658f87be06089be1a88a862a097a223386ad26fd2fe53c963e06097621ef9a8e5d348f31d58bb9213cd2230448171d88bb91e2d70e20594f25c3a1721e2479367ea542305a21623ca1dd1e2d4020c692fd19ad6b60c492990d8e17206cc66a53381b23c294f10d0c1720d041b319a94ce3b68b6a3bd8f0654094fe26f878a4a99faa0d88d8a36681b11e2d22682894ee1e2821e7ea8b3e3708d9a8c0a14e82686ea26d89de2738c76)) (q (ReplayFast.packedGroup 6 0x33083b63c6829a0b84a9341c85c22a482fe9e58aea17080e640182ae03283b622883420a64a9325090720a7863a17080e601e8a92330932a3a380ca29b9ec52a4d0720a7863a03989563a38f0e29b90510a6c8c61cc932a3a382320a6861255f429b0a682327b1861255442af3308c6e258896623f40cb18e82ae874a2622a480c941ccf0a41c427785882fa09d83b541cd07215180e68358e0141cc55233d506f7459e6a1299c091bbcbba1bb9319418cfea2cf4ecb40e9e1d062d562539818a51d4d0b2cc8f0e0b8403f3b28d0900ac03e00a9329417c3fa6d584ae6ce45db17684b26d9503b40e84ae1299be940edb6612f9ced401c06a01e829d1e2c78a2ed9eb5121c4863a7483f20f9671400d2921f2a7ee3894163058a36e13b4ffb02ca7f53fac2c63eec2e201e88b5381ceee2dd4df3387a1551accbb21ac45db12785d9375cee237c42a701f82a51edce0603947831e087b5096c05a096439f09f839d0cdc3e20cd46231df8dd5014c6220144f8335e8bd526ecf1a2ce42971b58295235c3da235484721189b93deddc66474f2b0bc8f2a12784ae61e4f2b61684a262d4c2b30a9989271c9c63ca4f7763f84ae63e4f3703480491dcc39e1dc8741386ceb61d48bb25f34ddb7129e061449df1374d9b212b996135fd23e478467719d8d7e6d784be72e4d7f12984ae6ef4d2734997ca5fb84ba5f64d2734984b212f9879349d8b612d9859340e7820bc98b612a97d9018e28a0184c933249d7933cd02244f4cef6ee8eba33b8ed20f9840e6d04cef3b49bba64883e26454c7333b8cf231c991d33cc4b612e992533bd99664e84b26724c9312f9b8931cc4be6604c6b12c9bf130ac4b264b4b6f12c9bed2d0c43a1744afb334813a9694af705080c60124ae35dc976e2ce4aab619a6c9293d87261d8b390aacc4e0aa49bb26e9e9d28ecdde3934a332628ced02fe7f602c80bd276d7e2624861e62647b71e687b65b349c705a902126ccb6e060465726c9aba6ff86566ed49b326c9b321949b0526cc64e1999dfd169d6f227685a525fc99a25f9b01266e5e2060497f060890e9a596fd243c9b24b348f33d9998d238d21e4be94c60c4970522ec31e4e8487f33c848d213c84e21f9d661279ced21fc4ba451484f7879cc21289d411dcc5fa01246db0c881d11b3c2d24cf46b32ef89263fe468b31c8bd5198d27a25a43ab20698cd096cbe622f88e1074c25a4ce81d25038e660ea8ef27da8e9e165c9622e143ab074940e8f483a90e9c3a6074940e8f488164f644970c981810e9c25a4ce80e64f681d250391ee0c98dee7da8181096c1d250383a68f493d9074c25a4f68b024ce8eaa1258b6a074449709683ab4f68b024cd425b3aa8b024cea5d203f41d30c3824505ec17a03980fe94a849606981d286fa54e39ca17a7ea821e08e881e2098d020d888b605281ca0d0a7960c4930e4c292fa4b78d9a8c0a14e2719d8e26d92f297ea669074c1a605ea52a12580fe07483620ea92a60969faa0c4930e8cc93090eacbba05ea0a20748362069a52a12580fe0c4930e4c292fa19892b50bbc26a08ca88a31a80e6172a30a0e5a5022669f660d088c5074c82605e41a71ca817b06992ce05e8182069831285c94cd05ec1a65c78b6a407a0fa2c48ae205e82465c68eda26d82e62be8dc24f7970a38689f22ac97025bd818621f82ee56b96ca074a0ee096915245692a6324907625f83aa3ee8af6366a1090bbcb12407817a2daa0fa3b693de27c96f62b88e1a5c0971a2be970a85e83aa05a8d9a7d38d2655b41a70698b6a0bb82450b5cdd23768fbe1ab8ea1069c2d6069831606042d783e801606d849606082d60818f7a0b5859623c96e9165c59623c96d5165cb42165a20e5189faa08787565bba63a5b745970c588f252c42075bf82065c642d77ea8dee1d8875e3cd96c906dc4960608aee7ea8f8206d82d6800826a84b8daa36c86ce35f8596177c7621d796c9165d8ce6358e9e22e8ef90b5c2d617782d628e82d64a987727ea8ffe0c98dee4188596098a22a4919eee0408a3106dc1820b581823e081b6177c3264ad41b70609faa12581b61b692a61ac8a4e28e8756177a1320c58326457868a41892fa42e927e88aa51206f85791b6caee800826a84b8db21b38e9d06dcf8206084962138a3a06084963e0884e06d831685c94b106dcf822438f760878182125884e2939faa1df87560c581b653b94de86594da1b6a7c277046dba01942a1b69de506dc23208e826288a81b6280857a7954a3b0c9930d243cf825188182125884e0c59061213ca4e30a96fe2139462976484f293970a7ea8aee0878f76865890e5bd8a3a362884e2329c1528ecaaa28e8c9242ca5e29444f830608f360608f7b0c983169539225125c4969be88365c74f778419f6e8004f37953a5d9125c1829be8ee60b5e17297642cb0b282d50e8c4960e8479312587913ccc4964614f0f125916d3bac4968104eb7125a0051b7c4961b74487125848518fc496) (ReplayFast.packedGroup 6 0x7a843cf0f3879a7a145c31f285c11ccc4ae24d9c4a77b851e49e8dd90cdc0fe0e1912a02189368be866a10583367769dca70f851e8038b727738fb225790a69b49dd10cde2fa0e1912a021893619a84160ef80ca0a483360f79c528e4879a0758092690864738b8e590cdc29224d80e6027879a49e80e61f29e1219e83363ea8b564059e3e382870d03fc38644a808624da2fa19a841603980fe72a9c1e730809e0cd8fa249e904e95d9cc503fe2fa0e1912a021893619a84160ef864672e9c1a1cc828203f8e2e8bf473302789361e29cb2257879a72b46478be838644a808624d866a0ef82921cc809e1919cee1e29ce62579ce21e6c8be95d805aa08478b9b4a32651447338be83860a4912a021893619a84160ef80e61f2927a2d59c2270ba5761928e0a8b2464703987ca30f809e19ea46a0038fa2191864a413927a95d9ade1ee9cf919ac41610b84320ef80e61f2913a19a87327429cce7099cb60a4867a1e283f61c0853614e90126949d0e413889e73f8d9e49e9cf51e2c64a2d59d111ccc0e61f287327759c5a0a4867a027851e0dd83f601f8fa23ea904e405927a0dc8b561c39e322f69e620168d9a214473303987ca12b9e0671e851e0fd864a2d59ead19ada0267184ae65c45c314783f7027829219e870246383750f7d27a039400f19e800e0cd40878be80850f3ddee0a499dd021c0e602183b701f8e1e3f1408744a841610b80e61ee80860ed869e46c820e898927a5e082490edc38603983b61e287410ede3d203980860ed8e623fd43b703283b60f38f0a1e743cf0398086398932a0538f0a039838603283cd0edd12a105838603280e62da8ef601fa0d62c08e1e398932a3c6814e0b887ba3a88e6a7d9869e0ed83cf0f3a06a81843cf06ea2e27399e8a12b9e150edcb6a28f866a4ae94961e694750e1c0ca03981c22eca06106ec9b615e88ea1a940cb3c280ca26d81ba0e18e2e15e438706fa2ba0be8b3286741bb3c281b90d9d19606041bb3bd817a8bf411322481ba26940cb17080e603281120d983b62ed8c163c28d1e1cc83850edc3b60448f0a765a2fd0edc0ca0ed817292043b703985c2032836604481722318f0a3a5a0d60e1d67a09dcb028bd41133bd8179032c27603240ff2da8efe03f40cb3c181123c2854a1708cf6032951906cdbf612f9ea5068c9be2ce41372a18a7e2878f35034ca7229e80d1032c136044854a15380ca17084f206881b23ae8dea9858ba106cc4f217080ca044854e1528f0a04d81a233d80e60e181b212f9dfa712a6160f38bd106cdbb268882ea06c82fd0e1c5c2044854a3c281820bf83620c49d8e2b041a30398f5233b8ed298681a281642af9e58341068c1a25f59bb65f482ad068c7161f281a26d397ba5ef82af253a539068c3de64a993e63d82ea19e8c42029838640b87c104dc11203285c203981362918cee986873281641373c2811215285c297390060ab41133c280e610380ca170811206883b60ab867604d812e23d803e3ae83e241743b703980ca103811206882320a682ea88a81b10a6d03a35d423368d8ca212f88a1068c0e61708142283813606890060a7823240a81ae7c48a0504dc13619d41a338b9355044c0e619d80ca1708a0225b81123988a0e06f90064d581373d48ed22508ede0f784ae6d541130398e1e19d80ca1708cf6044935685583b63d484ae12f8edd044c0e619d80ca13c90064ca81360a681a20449cc212a9bc9044ccf60fd811268943f712a811269341a33b29a366f69c5e0ba83c619e80a606883750a6c282039867603284f21f2903a0a6864212984be70a83c6403429b039903a33d88a2044c2ea06c40cb039854615585520448f0a03283f60a690064ca814e42da2e2158c57a103c56210384ae12f9b69103dd021299bf90a6c3f617082990fdcf0a15482fd0edceca0fd83b61298bf9032e3d203243f739783f66f642ff33da2fd032c0ca09dc07e03985c225e40cb044855215185c203986760bf903a032803e2a488a20ba827641c894109dc40e09d4a93039854615485c212984be0fe9a560ba907265d82770a481d6474a22a47e40cb151811203982fe40e86763c285521708c5a03282767fa93560ed84a612f8bf90edc8a20ba89420a483b5250d91a12b9939228cd4668d42ff151811203986763c2855217082fe00f8c5a09d80ca7fa935639783f60a49bca68982ea0edc1d647340cb3168546039811234085c2414a1d20328a6e29e8aee30e42ff3c285521708c7605e9fea37282af33d93550a6ce7a03941132a4855217080e613a82ae3308e1e3c28e8e0bf82760ed8112372935640180ca18e8a6e99e41133309fea25081120a688a10abc5c213a8a9215480e6258907631b8f063a58d6a7fa89422ba82ad35acdca5648d6a360924531bd07615485c213a8a9209d8c6e372907e3c2935541fcc6e17080e6032829e18e8a6e3a38f0d31bdfea31b894141dc5c20bf50737fa905302e834131bc1129e585c20398342)))) (q (q (q (ReplayFast.packedGroup 6 0x1a58a6a0f740b7052806a207852a02d8309068c75206840b705282de2918b5a81980b61d489be6f0940502dc06a291a06604880b6067881e16f814a0b7927610e842e10887be11f879a8198b5a4ec8f6e501447f11f8a6a2a08b262dfa5921a2874a274448b0e792cd067c06a0528a46207852a12285d60678121122c14a8b9848a1738aef5fc8d2613545d7052806a14a8a46175896225582de2078e8e8bc83dd175caee01a814a291852a02c856e02e857e2fe810a11f881e0c2a5623038d5a2eb8bc23178f0246685d636f4c0f291881e052806a14a830a02c80ba15f8bfa0428ec21758da12bbc06a0528a4614a881e0c28aee3684bfb207812e067e0660c2419b06680120674bd304083412e8c07224f47cf07887cd2d2e2de1d44b3f2d59ef12c8d78612e97752b0c79e02c83412a4d27a24148972b08a911d9c4ee01f893e2b38765127c49e65d47672258ac2371876645a4aef3db895e3044a939ae8a927604ac39ae84ba1279d192a4c4ae726481f021881d2a3c0c639645ab0bc85aa1278e1129cd1ea03792d9299d50e1cfa0ad297ce8e2ce473b2cd8b1e2ca873a2d14a3f66682e20839dbd283c7520138eb527fc0723b3401b35c80191eac7aa4e296091a2ca7e2868689243c90e06049db284a6ad25ae48a27647336768731250ccae3c4462f0c8818118ac62a6bd865a6e8462b18b862a6ae47ab4e393be1ea93e123ccc163a5844515bc0b202e856e21f857d04fcd7e04f8ee203348a395082c646797c63a18b49192caee31442cb3a982ca3a646332de8b5a5188b8684a803a37b816a2588a6a0e88eea3a987ba1e2462718c864a1899d2518cc63274a4877609817920fd47a20f9665209dbea6a29e967a19c9e71b447b4438c9212e84b26fe439f3589701011e0d611e8e72377839e3e980451f1e1be0c247c30b8a3663c647b73bca3b51d3e1620c240cf033874e4b980de4fc47af06ba0dd1e7c07e398479b39c89bd1e2ce5e25084be12999751d3c0ce03a81d11d2cda60b787491cdda766908f768039a6d1ccc47e23c472b2578c0d1c7dcbe1299bc51bcd2420c591f91bbcd0641b466b9508ee9198ddca77b84be6ec464752283125a6463b02185bd17ec5fa2e189628ed4513796851278d45fb2e1916603f85be3559525172c1d21bc86c648d45c727f9aed170dd466609d4e1449c3116dc0b201245632ca893a3c645239618dd5147ceaa147908e2da8eaa091451f1ca8eaa16d849b2da82450f7cb7e0c243cf1c8878d0e5ca124468f290e1d7f65fe8b390bfd7d65f48b390bdcf7a12c82fd0bbd7f612c9889062c2f60bb818a0a182ff39f991d0bdc2f60bf828672542ff771849a65942f76ac828664942ef12c84a68d7418b6a9849e6a840ff207808620940cb3b38661030e0169de8e8e82b40878f482f60e182ee0628b5e3c2808603280e60f7851e03f8142396a632970a80a03083ce224844a248a1863139a9235786760a68d0225a9f1e53e88760b7a1d20e540ff2d785620bf80fe3a3852226a42ff248a6a633682fd158c29a10382320ba81e648b92021ea920d147c0ca17280e50f7ccf638b83cf03287b50bdc18a0f383de0ae82f680b43df8f483ce03980ca17283860bb818a2d78f0a02183de05a896219d829a34094fa1a882de0af90d60e5d1de0e5851e0c7828a48b9842480451f4d087aa4c643df3878e5a1588d020f7851d158c0fe8b885232c88d09147ce1e396829a08c94fa0ba8a650f7d00699e43cf0e180863a28e6a3b143971eb91f50e1c2ee83542ff26989aa2238d5d0bbcb02039814a03287360628b5e2618b3e0b19bc20728f0a0bba5fe98ca5c21b7863a092a1790bbd39642d418b8f48189073ca02158418b3c2808603280e63c181ce33d83860628172401807a280857a0bf840d062c2ee0328f060e1a0d603981ce33d91423c2808605182de0af8f1a43582fe19d829a08c818a48a8e020ba839614886ed0bfce961a3a2f50bbc0ca3c1838683580e60738cf602182e20bba1060f3818b0a6823228f818a17142ef0b880ca3c1838683580e63c282ee0bf43cf3a59b9a2ee438745080e6261814a2cf81c28b98736418874e0b1a2ea7bc817217ea33a0129bc22a39f2d073c1ce29742ff0e18a5e0bf43870bf81cf38b81cd0dec90210e88fd0cdcfa62bb8c310bdcb3226382f503fe06a2894087039838644a842e8be80fe0218dd2669408703980ca0e1912a10b80868be80fe0cd99662ee864a2d5997d0cdc93619a80e610b84160cd8c3e0ef83ce67299ba2f7867a147837a3ec90a62d5916267443cf039833630f87ca12b99de19e851e1c7837a3ea90321f082e60ba990a073896e248927a19e871e1478c3e0de8faa40c87c20ba990a1f18eaa3ec903625a942e7b99a090cdd95a65384ae65140ff0e1912a02189368be866a105842e10c83be03280e603f833612b87320f382920f79c728e4879a07580921919a450f3c0e612b893602783de0f3851e17085121928b56) (ReplayFast.packedGroup 6 0x74a3fe0c68509066c01e7549a7a6f6819a71780a60f086d23e88f8a06e834e78d88e64a7812d06ec01e13b814a34b857e2bb419b0079d5269e9bda1c49e5a0fc8cb1007da7a6f6801e672806a06684ca73490f63f09f8280c81ba79281fe71787127fe9e5a2399dda2fa9e360fe80667ac41ff91581c30f19dd906ec01e672819a69e89721329cd243d8fce40d85323348d2e34f8c427178dee7fa887606e419b00799ca03f858669e9bda62c98ba49d819a0ef842210e9dda7929c5e796a24e029853e2fa8cc6334a8168c49cd21308abe37f8e0a22b88a60708eb63f48f2279b9e360b1824e19f8c222f392a5066c01e6729a7a6f6832a20a927679683be1089dda2fa8c36717a4563e89fde0658a4600a8e1e73480763348afa78d871620c8066427a48e35b86129fc41970ef9a7a717a4563e8904e776806a6f6893605a895e78d8066212a526923889a2889c0e193a7f26c7820e830940601291b230c401f0359a7a03f99ca0759bda69e80961c0870a49d83be007819616f84f21519e1e0669c5d065c056025896e25c9e4a1ca8a062809e362268936065401f0ef9bda0159a7a0259cd21c88936007896e25c9e4a2578a0678d889a065cc028fd401f14c813a0ef91726f68056025832a1a581967178f5a3d584267e0801e7f79e5a776a75e07f87491c8da7a734853204e83be6f68056025802a1c886960659c5e3d68f561099f827f79e5a776a75e1d2cafa9fc9c0e1c59f8d1c8c96e073470b1328dee7348fca25b89722809e491c0c8761b9c1d21b5c292776408702188de44546c703f927514dc09614d82ea3fb8b711a5c0a614fa6a9066e4560ba8fae3d7819916cd2a623086961b286d690b85b11a5d0da32386c66dc46833028f81143c3d6027850e608456f0c583220d881d1023df22023856e56d45db7769c0e661a7f1096de5a096927a78d43070c194e115cc18a9de404740f9fca0c287c63698d7a0118dbd0ebd7c64678f0d051c14a05197c6467a0ad080c5da6e1418b1a08b2a2c78cde1a48d1699e808201f806a0b782ba08080fe3388cda3398bca66683ae06285721a5869f21d81d11a5c07e1a5457338780fe407899e8b8830a8868e5a61191a292d85710ebc6822ca8b1e3378692345a67a020806a08080fe49d83ae407899e32ba2190ebcbca1a0999a2ca8b1e3378692345a67a020807e0b782ba08080fe1a58bca66682ba2da887694da33a7ae9afa3b683ae20f46972678e26218a33a6be46830b8807a3378ce20808d161a48cda00aa3ae3989bc28b883cf21d9dbd080cce2337820218aa2fa0f3462b0b78a550f3c3ce0808cda338978a345a1f61fe43cf3378ce20808b5a1a483ce0b1804e7648bb9080cd1603f8ce21a48cda2f28bb2080a266818857a0f382ba0b7999a7648e250f3cce23398cde270a6be60da015080e2fa08042f31299bee0f39ba1080cd163378ce22ec869233986821a989122f282f22069e5678b98aa3a5a0169489e526669b160809da50bcccde3388bb233986921a08cda2f2869e1a582f2805a522666862a2ee469703f8bca3378cda1a48ce21a7891233f84a627086960ae82de292a5360c2469f1a9978a1fe469712989c26fb82c60b7999a6ae9ba21c882021e3880634a46832d68b5e27d8d66818a50919bca8a260a049178dc0279584a674143732e49a590a7c07e8be8b5625e8ace0dc927a0ef9e627968bb22ed8bda78c869648e841677599c6716809e01688320a4868269d81d603b81d23cf829e11d9fa69159e5e0729cce73c8cce04e8f160dd8466178866e1c5a10676a468301682920278682791869e4168832398876a22789367339e5e3dc885233385266c6900a91f8d9635c8d8e3ea9daa405870a7ad469f0278fb23d380ee0759a761da889e733a45279746830168d9e8fc86811a5cace8be9e5a75384a2733814a01f8b3e22a446330f8462321466301e932917fccfa94845b701a814216d45d72538a310bfc33e1b982fd171c7ca9a0900115bca7689a447f6ba9ae612f9aa510ac95e02088b50f7cdde17f43a71a7827335e82723c9431f3148f8d0a2dabe6b884a66c8419f9f5993102dcbb62f08cb9024c31e074400f02d881e003405f968875a10a400f01a814a29182e20b18b1e2ca84d63f1887e13c950e2cd80b202e8092518856e49d842e0ef843a042819e257847e003a76a0a2805e910837e30f9e5d017cfa23e283a60f7805e6eba75e77543df6f2a75e78643a769da75e689428b7139c3e690805f1f8a801003c00e0f784be0179c4a6919ace1f582ea0a29325003c4f20e984be003a4423e88faa3e2901601787d61719e0677c85cf019a75d017db2e0178825171c67aa0087020a29a15003deaa7a59e0a0039b3511fca0e17143df6d09b4a68687f6a0043a70e99a2a6839a32688800f1f5828a00343a70e986621f5a8010e9c7f6a009ab60a283a5067c2e20b1950e5188e1a378830902dca4601a814a207819e49d843a14a80b66288962)) (q (ReplayFast.packedGroup 6 0x780ae75480ee20292cd02bdd5202180a9004c006004809706e9275004c006007801200b99ca10c8259004c02e672808628540070219e4a055801e13784d27549cd20019a7a07aa43d001c01e1379d521349cd21408cd20219e4a01f815600199ca0049e5a30d80961069dda7178bba13ea7563f590d240d85ae43c9ee61b889ca32340978e38dee2c48365004d752007400700784de75484d273485020219e4a05581f690285ae00180123f78fd63d184fa03c9c5e230818e796408703980ae02199ca75481ee02540e7021881e20b40af0219d5200780ae1f280e62109e5a0659a7a0a4891a1f39c5d0a4c81e83e9115065cd2e00780ae03bc0e601c81421e780ee9a5852a50940ef4bd8bd287a40af00780720219d5205580ee734850206582927178c4202b84367969dda0d2a1ea4a79e362f9837e13e8fd64348bba43c86e2320437f007819601c834a2b0a1e90d2c08600780ae10d9e5a0a49c5e0659d5203b9cd21408cd2055889a239834902bc292717819602c808675480ee7348502334801e01c815602b92d622688e6796834b78d8be611888d624d879d0a4c01e02180ee06585b602c8072754815662d98be106891a7c38aea09788da7768df62a8869a787874272987de555419702180ee734801e01c9d520559a7a04e8196717841a7c38c4a22688e67969e362f9a45a4349fa62d39025065da7a7549cd233481560078c423ac99123ec88424299e5a7768be22d59e6d03bc01e134801e0219d522109e5a30d80ee1069dda717819679b8be243484761419e1d065cba200740fb00791923ec90a62f8893e79b40ef348801d021c01e03e84c603b99ca10b808649d40ef03f801e03e9f9a717809e131815649d84327769e5a0a4819613c854a4479a7a7878fae07585363d2800603b419716f84c503edcd203e819506ed12a00740fb007807e00b99ca05584321059dda3359c5e0a4809e149837e3eb8f4a06e81d203b80fa889805a226911278d41bb0759a7a05084de4ca82d224d851100bc01e10b802d065dfd20074157007815667283be0659fd275441970ef840a6b49e59055c01e0ef802e75481960559e59065c40677641576b4801d00bc08649d84dd007dbda007802e065815667280b20ef92d679683fa77641570ff83ee0f28155065c01e06e83c60659c5e0d2816e2bd434b09b8a8d065c19606e83c60079d5278787ea0d299ca16d826e98c43c706e819613b9d5200784f21579c5e78787ea7fc9d523108506776434b07b86a906ec01e06584ee754802e06e855e7179e1e1fa834a67281ee1c1434b02c85b6291806a09b834290e89e687a41bb13b98b662f86dd065c34a06599ca00b801e6f68d2e0f080e606e84ca3e18f9a73490a613e9c5e031a11a2478a8e7968bea30d9dda23b9e720f18c8a37e916a79b83f23c48e8a5418f7d0fcddda03999ca27b856a0a4939e4f243c7050889a22f9e36257808221b8cf228243c303f85bd0d2dbda06599ca015802e007832a13c85521529c5e7348c4291f8cd20508fa23e281ba0b49e3620c8c02427835235b80fe7039276776844a9fc864e3029b1e01e9eb67db999a0d1d01a2f342d3257824f0208e61065c01e02c802e0659e5a10e92d5065c01e776808a03f802e6f6819649d84227879c5e510814201a932a3e8895e3e285ce78d41976f68bea0079dda02280fe0d28f8606585d21089c5e13e824d065c5521529c5e13e9cd1055dd52796a11a717402f007802e6729dda2ee808b6f6a7f21939b1e08385b500bde4a0079bda03580560659d5205582d28469c5e7768f521fc8bda3008bfe78d9e6e00b83469fc864e35e9b1e7db8f1e7ad820e0228a42176824a9baa62900bc09e6f6805600b8f950b4de4a7968bea8d2424f1329cd1055de4a0659d520b483c262f801e15298b62c38d2e055824d0f0dbda007a11a71783ca0159cd21b583b3149a47e3eb8f4a334809e03d80ee27284710b4dbda7929e5a2fa8c360ff88c232190de3d29dda0a49451093c986a1982d23444197065801e16184ee0939c5e23384823f98795093dbda0fb9e4a07d81ff2568705065c0e679281f616180971ff92cd007dbda69e801e75484ee146819667283ee0259e4a25c81fe2e68fde3f59f824288b8e90541ff7549e4a69e89720768d2e4bc89aa9a98b323ee409769e801e754819667281da6f683ee015809613b814a62d98be07f828214380ee7178f423e281ba10a9e367768c0211695360d49e5a79ba7f21938c5a3029b1e1a083b217f41ff06586e667241bb607834e796a65e78d419b0e3800d065c06a0079d5269e8d2e0659e4a07a89724bc88ea26ba6a61a988922c48121065c06a0079a7a754851a6f6819a0ef819602e9dda06e8dee01d9e362ab834d06ec4ee05298b662f932a2bb8f1a0e293b20689e1e4a9873e19c9dad065c19a0ef806a00784ee0529d5269e9bda71780a61b48c423e88f8a06e932a10a9e36300819506edd520d39e3699788e64a79e5a) (ReplayFast.packedGroup 6 0x5bc22a13b415b03f84cd04aceee04a40eb73183b271440cf2ac852102ac0fe3b680ce02a82163998b763a680ea2d5806d03ac0fe3b680aa08580ce399a3c63a784468b940ab0338dee83880aa29b8a6a2ee8eda0e881fd02ac21a06080fe3b6872e5d680aa2068bba1d8811e0338e729508d1667e8d8a9ba82c605e81d20888de64219f4a03f817a0748bba0338eda395831e31d882234d80ea0bf8ab6248a72102ac0ce3b6906a2ee81ba36c8c4602a414795099fa36a8c461ab40cf20d818205b8b6239980ce3b68e9a8ed8c16276881a2ee818e38380fe059a5da0ae82e2056807a2e740cf3b6816e3998e9a8ed8c16033a24236a8a26051416f07d80fe3b680ce0858ae60b28daa36c814731182b5033c0fe3b680ce8ed8e663a68d8a33f818205188365c296f625196fd051c0ce3998b622068eda8ed8e9a3058bba0638e82383869235280fe059a64224c830a0ae9bc104ae242399a3b63a68c1636a8d41033c1f60338eda95082c607a80fe0858eda03399fa36a872e06d8a3d033c0fe07d82163b680ce04a8ea63a6869239a90e104ac0fe0338bba07d82162068eda36c8daa0ad8bbe1a98a0a0c787da29e96762f1812a0e4861a03f858e1e0969d04ac0fe07d821636c8eda36a82b60338bbe0c78a7a59d8a0a1a987da047908e1928db62ee812a11482fa3fe8c6617980e21ea412b03fa25a7589e82200843d047c0fe5bd40cf2828eda26880fe3b6821607d8bba34d80ce1a9811e8b18cba05190e602d881a05b9f660648e3e0e9896a04aa30e62786425f9412b03f812a17982461ad9c420f29bb5091c23a0599029064c0b63b1416f1958272764411f06484e231884e63a98e9e36c8b262c68e6e439816e0474193091a1260649b5a0d6424709183d61029c75091dd760f99c35033c1f61a98a0a03f8eda09182160338e4a36c8daa0ad40cf03f8d362ee821603f8eda925812e1798a720338ee635f42478b19f5507dc1f6086cbba07fc0fe177881907dc0fe3b6821667ea54236c857107ac4da82441c303f85dd06ec0fe2068eda0b299fa17741970c681d1063c0fe2d8879217741472ec976503bc18e03b81466f940ef03ba609063c00203b9d85055da2e12f9a99051c4b6001413300a9dbd044d2ea2e740f303c849e66540f312b84ba65740ef12e8865039da5e12b9a4902acfbe3be8e9d022de4673f84a66fd40875188962255862901bcbba03f8dee03980aa03b8e9e16f806e258895605a817217880862e1898201281122438762005406f01b80e603b8dee03f8e9e3458bba1658e9a2068216177808a3e340ef39c8bba03b80e637b8d862ee80fe01b817a07485de2068b6a091831a2de81d25bd8302038863253340ef39a8e723a4967902ac0e637b80aa462908a2e189b1039cdee0398e963a38bba1a39b9a03f83ae16f80ee62880f103ee3e68448f1103cc07a3c38a862a0941e9b6816a1dc40ef0398e962ee868e6e6820e03f8dee49d843a2348e8e3c3896601e816aa07a3e60cd8249039cb0201b8dee03fa0d656b8299017c7621d7805e4ef40af2d6a522578824902ac96213b409722385f1022c2c68248d7a1cb88a249d864a28f40872c7984e0e1406f8f48dee01b84ee39983ae0228086258918a25989564678b62051817294e898297186060c28e266be90463a59b0220d8871022c08637b806e13b896246289662558b6239981460eb8172260a5c60c28e26838a0a24118af22389b0236688361d8908a3a5972a6f8408701b84ee37b919e2d88e669e6406f37ba0e2025808a0218e6602a80ae01b82620be8a762738ed502bcaf238992861b886be19140ab37b85be025808a021867640188f27658e2697d8c55025c08a37b85be05c8f2d022cdee3bc85f9021ce6637b85be49da686829a5821d340733d9a45d00bc73a299401f0bb83a9004cfa6086400700180122da82461ed8013445881e0049e1e1f89dd9004d2ce001c012754801e2c0802e0019e6a2658012754814250981ee672402f00480aa754401f0789a79004c0fe004801e69e81d6672806a16f9dda78782ea1f89d96533401f00480062739e69004c012717800679a801e672802e79281e669e80867968c3e1379bda2fa855a01c80b239682e601a9dda022a3be3e690a6025889a277a1ea0d8a77e06040973219e59021c55a2d040730ef85d100bc4de6f6800679a81ca734802e69e8072021812e4a79e360708d31021c8f62399e5a4799e3501cdbda0ef90c68319dda3e19c0e193834e6c79e36239a4e100bc0b215689968d4401f0019e6a62d98be07c81d67929a7a37ba31e60a81322e040130019e6a41e99ca0049d320759a79004c00679a907a28599c9001c086792800602b802e07c99c9001c012001801e01c8416025407375480721459e1d01cdd5249f80867928012055801e491841a107838a6729dda16c9e59004c156717801275480ae01c81fe67240737178012754800600780722109e5a77680e603e9a79039cd2e))) (q (q (ReplayFast.packedGroup 6 0x9318c5a12d95ca7d8a7ae86040b3011823e00884ea21d823a02c827a08d8496099427b00883ca09ac3120d8423708d9d49099c8760d0844508ec40202680c692da16a93142376e080b24b583e9011c02205080464ba80b221d838254541c73e982e1011c23e008814213a81c64468966020932a13680460568e9695a40472848b660ae82e208d90fe01141c708f802205084ea071a3ae258823a136826607b97763a3826a0aea5e6011426b008815a21d846e0c983c9056c3560564267071896208e84da8eb823e13a9b826609d460d38f923d8985a6e089620508e963a382660b7a5222638045099dd5a751805a6b9a5660a1866608b423b08f8022398841e01e8e960b88a5295982ba0bd830e50841c708f8022050823a047890630181c637b841e095c49275241c7008823a0478906099890222188822228cb6071a1828888255099c0222b68aea095c36650483ca752423f1b184e508ee7ce07ec1fa07b99c1084c2c201f82c622a41c36739e3a22f9e5d069d94e71488be71641637518e7675c40a324180a204741470708bb9033dede0b3404713b8162297402300880463ab8145011c0220b182e201e8e7203381460f086c64cf820e369a0d695690c2153827e99d9f3e06982b68f18045069cb5a21d8da2a1c93b23db414774b8349033c1460089ef267e82c60b88e720ea8f0e2a08a1228692fa06982b60848d1e05a95c237383c20334213008818a0b182e201e8e729de88b69568c1e0f083ad069c14600882c60b89ef239c99fa0ea8f0e2848a1e0f34147008901e0d29ef206282c60b88e7205181a63c38a82286a8721508e4d069c0227bc834a407814639c82c60b88976062807a2a298560f0933e0f7820e245806e05a8966903804a8f9838e36841470088e720b182e225d841e1b183ae3ee89561718762616985e2ce40cf467839623285a9021ceee051402300882120be81d2021827a03381a60df835a99082e281c92fa0fe811e11685663b69149069c2fa0748022095827a4c2808600882fa07480ce518823a0698756206886a0848316486965e81c811d08ec0ce51880862ea40cf0be81d202180ce85c8ba9033c08603380aa09e930a0be81d208f92fa08780860df8022111a14d033c27a4c282fa074823e4be8d9a008808606980ce3998b621d5823a0ae81aa280857a79498aa8cea2ed08ec0860698756206827a4c280221f98869008c27a03382fa074802208e8349008c34239984ca37b8032008826201b8ece24f8ea1098cade123a33a3a8423b0be81d20d0802208e8dee03381a63998b6225e86c6107875a01b8c966168b4508ec27a0be81d2021930a06984ba08e82ae0478cbe31e8282775423b0be81d2021a1721bc421302182fa074826202a826609e930a0d0886a0848e160b242130338e660be81d2432823a021827a4c2826209a80aa099834221a82120e1834a15b9ac50e1c0ce0be81d2399807e43242fb0d28322060808702180cd0a0c756171427b83880cd069c1a60748386033808613341a70e188764ac831685c920d033c0ce4c2849a0d281a618b81d1033d2b603384c6130849a0d283220748aba17184ca14892f9095e6424be40cf12692b213184c20d2825607484ca4be80ce1714257126929212682828bf82ba0b8807a130851e0d292b21dfa0ee45590aa3708e2231d86fa2b184c6148862209592fa161827a08d82fa2bd85b611344c713184e2126834a1348316483920a2ea860621e44d30d2849a13884c613092a248892b23ff84d1138c49a0d285c6131834a85c85ca0748322095c34a95484c2147849a4a892b209587a5131df6212684c5134c49a1718349133c3224ac44c3126834a4c186da130a17248b44c312684c24c144cb08f8ad689787c1131c1821f98349130c3160d244bb1bd86ca48d44b77d8a2fd021c34a21d80860e6449f9d3811d111c4460e2448b0d8801503fcada23f405f03f805d011c0fe011448303f848903ec0fe03e42f303f82f111cc0fe250446f03f8a3504fc0fe04f439f03f839d118c0fe22e445b03f85a5114c0fe3cc444703f8999081c0fe081443f03f890d10dc0fe25f442303f88e1107c0fe2c2441b03f84fd102c0fe1de429703f82950fec0fe11b43f303f84510fbc0fe16243e703f93990dbc0fe0db43d703f95ad0f2c0fe16843c703fa6510ecc0fe2b443ab03fa81d0e9c0fe273439303f98a10e2c0fe5bf438703f92ad0dfc0fe4b2435b03f92c10d2c0fe4b3433703f97010c7c0fe4f4430b03f952d0bfc0fe55b42f703f95650bbc0fe4f542eb03f96c50b2c0fe4a242b703f8f110a4c0fe533427303f9719096c0fe5c2424703f971508ac0fe5a6421b3de82f616042170528799064c192241811d07fc0fe114884d07dc0fe2bc411f2c0a3221a78b02047964a06041eb2238d5106ece720b18b5a0b8807a99e40871ed8e660219f6906ae22a880946206a8fa506dc0fe2a18d2616f854a8224193462a3ce23082f6028418f3ad84ed) (ReplayFast.packedGroup 6 0x3e18f9211d8f622dc9c520ec9dce183805276840b7026805a06e800225880921b183be15c8c160718cd22f683c213c88c600a8056031821e02d811e0189e6230d822e9d78f863e684764298b723229c6637e83b259583ee778422f18da0d618440b725885728848c160088092026889a03888be26780b621d94620c7830e4cc40c70088092258822e04788be6c6807a39880c508bc96215c8c1602681fa6c98002024809a07e9b1a30d883225885722f686c60ef83c213c80560ca822668485526b28b723e88f8a413909e0d48d9614b4227075802107ec96200a8e1e024807a0128e62053a2e22b68b822428a7e07e41c70089cc60719cda0189ad601e81d63989a4d018c0629d841bb016809a00080061e286ee12a8226737802218e80ba13c86c60ef805600184aa2fd855211a809e9108fa23e286760d49536193861e7369ad606e9ca1089ceda206822609e849d089c81a3b68022089811e27c825602e8021089c022038869d016d9266f7822600880ba6d88cd20269bce08980062fc822e0009926090840e1b1842611a8c4220c83320ef809e0f084f29108fa24278d6e3eb8f4a3ea901619d802201681420a6867a9fa889a03887e20fd870e37e8d926f88c0a36f806e3878a0a4088ac9090c00636789e24129a2611da11a1b183c211a83be13ca47d08bc09a6f382260018bf26d89926000803e22f8c361b1a49a0ef9b4625290d27e990a233483c20ec84f215492a634e82320a687a22be42270269bce64982260289bd625888be008811e4c881d63879a26398807a0a88b0290e89ee8bf422705980926f4420719483d278f9c661e19e75078ddd27739dde1e19c3d06ee0d67db40f701b8a25033d04a415905a11d8f963d383760d486ba03d409b00081ba0f0895e008809a15280ce076c1f20759a71026d27a06e895e008809a1e281f210341bb49e808239888b6008809a034c78a02ec1d608c404701280d221640030008046026c9663068571011c02202e8022000804602481ba75180020249d4e6e099821008962062a77a3059d5a026932a01e85f66b9409b00881420d740932588c0615c40478be8003008835e0768002024809a0118b5208181e20479d460019d4e2f7998201f82821e78af674c893627c82be755a576005845230d905637e8c7d081c28200882d20d741db000809202680462d4828200881ba0b4895e10a83720768265026c02261681ee2c8409300080226178ace49e81b9011c0020088006024827e0d781ee2b380021e789360a082d200884f6011409300082829b3894e081404706e85c1000c02231c81ee34997f213b8002052825e00840030a084ee10a800204781e231c9c32026814a5fc8d26011807a0b7879a28a4047008811e0389ae60119ae66e0805613b80069a48f863e484763d8822e089a5667498c0a35e82aa755a47e14ea3a5000cc7270c809e02680066e0805613b814a22680024ca807a6b980469a48f963d2a3c1011db821938ce9000c28213b842a05297f234989362538aee27c84f2000879a17080469488cae09080910a1cb16032428302e802109fd982128996509edcc622c9cc909ac79a3a84213167827106ec59e02881ee5dd977a06e8962253800631c84a2659820794e814a08481a106ed776028826606e881a08142670018c72128a6ce65941bb06281ba9de950e3078219097c4d6157835d081e21a08142573878e6221d807a0749462038a43a99b811d08ec4f20f042372d58ea107ec9628eb8e8e99e41e3660823a75341c773388be731416707c8021056c2b63998ea104bca7e284911a23f41133a58e8e99e85ba0b58f660ad40df0ad8e3646640b702d9b19033d9c207998fd00cc03205080cd02ec1fa09540b778c8a2e79840930eaa2fe0ad82ba9ed404702e82fe008804602d81d202480de09c86fe66940bb00880b606540933c080b6008809206040b7008887602cc26a060404704b811221d804602d802202ca1725458ba61b1816601a80ba0128fa6097954102cc12e044887601180b6008815a545827a02c415b04482e60d8412f044887609e9fd2044806a04b8126298834280f88760568e622a9876e88aa566108415b3c68166071412f21d81062fb892a1378a0a1a99d49044e15602e815a01180b62e9812e01aa76e044a2fe8198df285580ba05692ea01180b600884de078826608d41e375381e269d426710183e270c42377759d2a0f69c3d02dc0b608d812d02dc06a21d80b632f82b60418e663c68ea20b8a63e09940b701a80b60418f1a6b482670b88fa605281661b184ed02dce3238d8e4221d806a6e980b64bda2722e797522ea9b9a9f19eb508fc1d669f40c767181d669d4047011823e031835e008423b22f9d45031c23e13a80c6855812e02e815a117823723d88fa9db806a0448b7e8bf415b9db802201a811205640c721d804688a84ea008951609e9a5a02c81e61fb9d4902cc3ea6e04047011823e05084ea02c92ea100809a031a4b6)) (q (ReplayFast.packedGroup 6 0x84e80fa004914e0ad887627c8131004cb563a88e6a03a80fa7bca13a1b1842e000801221d9dbe09b805f0178bb9004c07e1b1842e10583c20ad8a06282816a03f8a9e377806203d860a01280128bf40ff1b18432393a2fe03dc1be2e740eb3a980ea02a80f503ac0ea21d923a01b8b821ec40f72d58d8503ac002950814502fdcfe7a984ae791408f94c840d011c08e03a83c201189b621d80f624880be00080fe835814503fc54e15289a903dc046047802203a887607489ca0cd8b020c140eb011811e00889de060408f01186a6011811e00889d621d80220658389011c08e26d86c605a817202e806e072879a01180ea03d89060428f1a04580fe23f8a6e29d8ae682b81a219a998e0ad411702389b602e806e05c86c601180f6241810a3c689c60469fea03580ea05a879a24d889a2a68a962a288861b7a0ae1aca59209a866a3e38d8a3b683ee04588164a98bba074827209682220a541177739dd66eb871a70f40f71b180ea05a80ba01b879a072817210e8caa3278d0e3b580f6240866e81289261d48b4a1808bd503dca6e2b684720e88d1903aca6a29f8379011c08e26d80ba01b817205a86c6259804628781b6012404702389b602e806e0f0854a151816a259866a09a895221581ca9a5879a1b1804638d83aa94e8261011c9b60118b5a625843d011c17205a898226e810a01140bb49e80b9023c08e00840cf94c8a91031e77a17ba4ad023c3c226d808e87d8579023c9b603a89b6031808e22080ce398824e0e981be01a8d0e835829a91783d503ac6c6036c88200a85723018c1a241811616da5164ca40cf3408b5e26d89a608c8b2e077a67a01a8789031c54a15388e9023c8822d786c602e842e10c808e29e8ff102ec6c610b843224140a718e8a02152854e42d40a302a82460ba82ee2bf8229027c3f208040170058201026c66285e40670c48021018c892862405b0ad80ed014d96e12b8051015c90604781b201484be067405367c9e9900fc906047990623088ae6404017005841a102401b22b811d005c5ea1dd8409001dd6a22f9d75000c002026801a94c80560278c260168016001914e0564007016801a0278c26000809a94c80a20f0805600180521b184160ef807e0478a0a28181c2069803e24d896e3328066018a00a08381ae63f405b0068002026a532028809e3098c12016893627c811e00f80660188876957405b026801a304807e00a805a21d824900fc09a000801a94c86c610583c213c8056001803e027829e30983be00881a603688be52f8e0a78f409f8188019019c0560018052000801a026a5321b184160ef99be67399a667199d26438bf23358e0a3dca69a320406301580060148002006809a94c86c610583be66f99ce669994e67199d266788322fc8cd6332832e38282d9016c3b60064057000809a006a5320288c1e2588571014c09a000801a94c80a20148c1e2588a25014c002026801a94c80a20f084f222781ca1b184160ef80061cd805265999a665399c6333813a029a4363e89fde11987161c987466748e0a52f4053000801a026a53202886c6105889e0f084f20728006089873500fddd6773a00e70f401b000801a00f85560f0403f00f800200681ca014878a00883a602e405330180f500fc00200681ca02680a222780220f0803e2588cc233680f68358c160148d5a26280567be88762c0811e07480e20f599b9015c0a2005a21a0ad40533558b06280403f026800208e801a07280061e2803e11aa00e20e401b014800200685468b9863a121405300080c6006814a02680021b183be109805266f992667399a6653806630083c215298fe923864e194861e64399d2667807a3028da67db82de0d140530008022006809a0f0854a08f83c2152802201481d668940531b183be10983c213c854a01480920018022052805a91f8fa23e2a692075979a5e79a660158652187807a6a09a624ca9f6e253a011016c1d669040570159a6e6909a666848c0291f864e93d40530768021006c09a000805a06e801a6739e3a0148c0630080561b183c215c83be10984f224d89627779c62793809e22c80ce2124053026801a78e99ce06e805a0289e5e07089620ff811e15c81fa305828a0189e75006c1ba016809a000805266f99663008cd202d80a267189620f08c3600a88c615c84f230599d203a83b215499a666ea0d663f861604e999e1c9867200640eb06e800202d80c711286c502dcc0601b8571014c1ba016809a000805202880b630180561b183c20ef842613c857224d81e2031864e78b9c56300809e910a0b69d640c701581e2193828e03a805630088b216440b706e809a01480a2016800202d8c0200886c60f083be10984f203181f201598ae62a9c567749a726c5809e910814201e8fa24ca8f8a24d89560b7835215d8205031c02205f81d902dc16678b405306e805a026800225883c2024802200a88c615c84f230580b678c80526c4807a39881d669b405378f86c60efa762) (ReplayFast.packedGroup 6 0x255a2e654380068448032047a64e07aa53a18a804a12089ca1678e125d2404b61a84b25f9403300a896287d801d00ac02a005800a004919a3a28c72349801e2d68002008887607c847a25393b294e82ba017402b002801213b814a005919a3a2801e3c088b6020807a94d809a0984017002801205b801e0028002004804e3468872086806e387802a15c88763018c162c18032027801699c901e2e0813d00cd46284a807a29e8032012404f0078e723a68c161658571007c00a00480aa013908a34680ee007988e39c8e9a305868615c404f0028002004804e39c80523a58056016893601b8d1e2588966255a2e613c800601c82b601d807e93ba44a205843501fd0420308c5a3138c9a10797ca2b88aaa61a98021e1988101dc2c601340732d895461cc873a410405b15c8c06306805a8b980062809baa8868a768d582b5016c5723068c06064899e6eaa21a2ba82b697ba2fd015cbb23458571014c04e002801234984ee5fc82b2002801213b814a5fc8d260139ef239c80aa057805294e82c627a800625385d66eaa21a29d998e01640535fc8d2613b815e0f195461a08f39013c00a004804e39b8e8e063404f0028012013950e02d8051013c0020088d2613b97f231c818e052875294881a201381ee0ae847e2ea865a45d405300280020048e9654397c601b919e99e8e1e33088c615c8082064a21a2678a026ea82b62baa2fe0ae917a3afa1ee0a983ba8d690be3538309002c0020088012014a6ce1e7807603c81ee002405301191820008022004a2fa2b38bee49e8b5603c91363a8a33e01489f204788be07b8161014c012000913603c802205681ee05888be863811d011c14a1e6a2fa08d403f3a78ea639b8e722d5818d002c1d60394007241811e000800600f800a22c999212c9935002cc6a75b4007241811e000800a01188c22db8005011cc2a000400b22b88be00240431eea0f62a9403f6fd84b275d402f53f8ee20a4402700881d20e683020a44013004814a1e6802605c86c600b894e258866a18e85461528042260803e0128a7e0668135010c42a2d68b622a28b5e0ea8a060f19662003892d00fc012009802e052896219a863a152894e1e6854609a842a1b18172072a53a26ea5228168bb22f2803e407a53636f403f010810a9478b964c88ed60f1402f0098012052879a011802e19a8d1a0b18b8602a98ea63ba0ad00bc01200983c215285461b183be05c814a1e681ca011803e3398d1e25989565438e9601c82c67f280fa391a2fa270805200b868a10e8135014d8e65ea98ae636980e63898de19786c100fc0120098172052826a24f80120f0854a1b18022011803e10e8052000403f00f8012009814a0f081721528b9e1e6804601fa2fe015895218aa06685e8f6e38640570038056000407f21d81ca1b183c20ad854a3b58a960e3834100fc012009814a09a86c605c8e360f0893e151844a2f4800d009c0120098a460008046008a6ce00f83c2152805300281d6055403f004814a4ca807a020879a0098ea219a803e8168752029901e94da33900fcfea0044027004814a026950d004c01201186c6014802621d8b5a1b1801200f818a17b807601f806a1ec932a2b6812e7b18e8e2e2407f06285ee004804601f80c6244407f000808a241811e65b84a60674077307857100fc012011840e02380be10b80ce0479f2200f40271b180120118026014c06e10c842e02e811e8be80be49e803f0148001009c0263878076398932a3c6814e02a86c60088012011809201f840e02380be0ce842e03399327c881d600f40931b180221789a9e0ce842e075993101fc18a17b80120118e8e15c8c1e270a6be0e4a2ed01dce1e0088012011807e020807a01a840e0b8818a17b81520f0808a360803d009c0aa1b180120118b5e024802a01d80ae178840e06288c617b85723a383c2036808a306811e03287ae8bf8026043a642026800265b86122ea87620bc40cb0ae99ea18f40af00a807e1e7a0dd024c01201b817224880c901dc0aa1b18012011807606a8092178840e3a588c62eaa0d659e409310c842e01f893e27ea2fa8748e4e05640778bfa89e0f040131b18012024896200a857201d82de3058c1a02b88768449dbd02bc07a30689622678a022178882598824901dc01225885723058c1a30783c2062a3ae02486c601d899e280888259880ae9caa21a01a8ca63da8a8204440af02aa2fe45ea7360ad83ee1c7845501dc96215c8c1630788c621d8a5228f917d004c01249e80122578e1e01d82d20348021004c0ea3b68022004806e340802a38780f6407887603880fe08c81d61e2806a4ca8f1a05380ae0b840ff2c0a439038c8762da83c200889ee04787b2000878a03881d608c81be40e87d60db40f7004806e387802a34080ea0f086c628281ce2d7888203d82b611ca72a886806a16d8f1a99e91063a28c2e39440f701b81ce2d78d02399917a99e90068bf401300480633998235004c6c610b843203a8b56))))) (q (q (ReplayFast.packedGroup 4 0x1a886b2068910a1b3a54e00d86020daa766048855e3f88441003c0060058002052826a362800a2918eda035802200388760d081f62ea81020419516047859a1ba833e2968c7a44c8fb6104401f0118015006c0062c68235005c00600484ee018800a0ad801621d8b02094401700180121d9400b004803e001c002008801200190ae5438962255800a005a53a96d986a079978d005c962008a46661b81e65e4400b000800a2108006052950e0b190ae1e68e4625589623478ce68b9806a0088012167841e3f680162d6a44a10da4ed005c002107802216782c6004904294e8c9a551a5b65e5821205e83e5002c002001814a54382c642b879a39189568bc89662588d1e339a2e601a8022004800a167841e005904294e8982025812e96d910a0e783360a481865e940172a28b5e0a188fe0e7a4ed002c002001814a54382c642b89561e6a2f225989620048aaa293800a8bea53a2a2a4ee23f8019002c12e002811d001c00200189fe01b400b2ca8b26618986a22b8a4d001c00227f800201a8e1e3c682e24ca80120eb8e8e42280aa21d8b8220340030078b5a005802a3a3800221d80ca0094003005802a3a58e8e0078f022d6800a0008022004806e2588966) (ReplayFast.packedGroup 3 0x36b9065003c0121f49fe6003401354080123b680aa7b6802d004c17a07482920c6832205d400f00184b5002c002381400702c8021000c00a0008012001806a005800e60e8f02006919a34984ee0378e8a38e8daa38a8db2291814a24e85622bb93b206886b227a90ee59f881204990ca264401b005800e001983a00480022108b563a89ef2085801a28ea17207f401b0018b563a882160018b3e004800200280160038f028bf983a008946200e87ba01088968418276189859e02884620744017001801200697f1003c016052879a0008a46004800601a801e3498aee00382ba)) (q (ReplayFast.packedGroup 2 0xc016060800252c82922ee87560c8848a074400300094fe0018bb9000c01239980023e7800a3bb820a04a80aa53780863a694ee538811e89d89f6211400700392a600194ee00580aa060a6624c0401721d8025001c0120a4997a3998b620b19bc20008dba060832207480068eda0fe) (ReplayFast.packedGroup 0 0x2c0800200988760198181))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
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
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  intro h16 h56 h70 h72 h78 h81 h90 h92 h94 h95 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31306 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1006,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1006,Z1006⟩,⟨Z1640,(zp false [18,23] [40] 1 0 (by decide)),Z1640,Z1640⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z175,(zb 54 2 (by decide)),Z175,Z175⟩,⟨Z1152,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z1885,(zp false [3,6,33] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1299,(zp true [22,26,31] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [3,51,53] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z3063,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1434,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1434,Z1434⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R u126 (zu 63 1 [61,59,47] (by decide)) 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1037 u92 92),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1731,(zp false [20,54] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1168,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1168,Z1168⟩,⟨(R Z1967 u6 6),(zp false [3,17,63] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2827,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2827,Z2827⟩⟩,⟨⟨Z500,(R (zp true [7,19,47] [] 0 0 (by decide)) u72 72),Z500,Z500⟩,⟨Z1318,(zp true [22,47,59] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2201,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨Z3095,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3095,Z3095⟩⟩,⟨⟨Z898,(zp true [11,14,62] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 41 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R Z1089 u81 81),(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z308,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z308,Z308⟩,⟨(R Z1200 u95 95),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2021,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2021,Z2021⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z565,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z565,Z565⟩,⟨Z1371,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z960,(zp true [11,21,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1577,(zp false [3,39] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1119 u6 6),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1856,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R Z2680 u120 120),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1232,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1232,Z1232⟩,⟨Z2053,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u95 95),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,(zp true [28,31,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z990,(zp true [11,28,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1593,(zp false [17,20] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 27 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1015,(zp true [14,19,22] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨(R u16 Z1644 16),(zp false [20,23] [40] 1 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z182,(zb 57 1 (by decide)),Z182,Z182⟩,⟨Z1156,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨Z1889,(zp false [3,9,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [20,51,57] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [22,28,47] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3073,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z786 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1439,(zp true [31,47,59] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨(R u45 Z2312 45),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1041 u92 92),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1756,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1756,Z1756⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1180,(zp true [19,26,62] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u70 Z1976 70),(zp false [3,18,39] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2832,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2832,Z2832⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1322,(zp true [22,59,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R Z2206 u110 110),(zp false [6,20,51] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z907,(zp true [11,19,31] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R Z1517 u94 94),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 42 1 (by decide)),Z88,Z88⟩,⟨(R Z1094 u81 81),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2654 u56 56),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z321,(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),Z321,Z321⟩,⟨Z1209,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1209,Z1209⟩,⟨Z2029,(zp false [3,23,51] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2950,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,(zp true [26,28,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z969,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z969,Z969⟩,⟨Z1581,(zp false [6,23] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 51 0 (by decide)),Z139,Z139⟩,⟨(R u70 Z1127 70),(zp true [14,31,59] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [7,11,19] [] 0 0 (by decide)) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [21,28,59] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2060,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1422,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1422,Z1422⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z994,(zp true [11,31,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1627,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 29 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1021,(zp true [14,19,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R (R (R Z1673 u92 92) u94 94) u95 95),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z1673 u92 92) u94 94) u95 95),(R (R (R Z1673 u92 92) u94 94) u95 95)⟩,⟨bk113.2.1.1.1.1,(zp false [18,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 59 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1160,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u126 Z2778 126),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z475,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z475,Z475⟩,⟨Z1310,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1310,Z1310⟩,⟨Z2155,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z3077,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,14,28] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1471,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1065,(zp true [14,22,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1772,(zp false [23,33] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1187,(zp true [19,31,35] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u70 Z1985 70),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2836 u120 120),(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1326,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp true [11,19,62] [] 0 0 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1530,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1530,Z1530⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 44 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1099,(zp true [14,28,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1841,(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),Z1841,Z1841⟩,⟨Z2668,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z326,(zp true [21,31] [32] 0 1 (by decide)),Z326,Z326⟩,⟨Z1218,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1218,Z1218⟩,⟨Z2043,(zp false [3,24,39] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2971 u62 62),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1408 u92 92) u95 95),(zp true [26,31,59] [] 0 0 (by decide)),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2241 107),(zp false [9,17,20] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [33,53,57] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z980,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z980,Z980⟩,⟨Z1585,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),Z1585,Z1585⟩,⟨bk49.1.1.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 51 5 (by decide)),Z159,Z159⟩,⟨Z1134,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1134,Z1134⟩,⟨Z1875,(zp false [39,54] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1266,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1266,Z1266⟩,⟨(R Z2072 u56 56),(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1426,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1426,Z1426⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,20,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z998,(zp true [11,31,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u16 Z1631 16),(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 30 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1028,(zp true [14,21,22] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,39] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2575,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z193 u72 72),(zb 59 3 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨Z1939,(zp false [3,17,39] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2801,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1314,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1314,Z1314⟩,⟨Z2176,(zp false [6,17,51] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3083,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1489,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1489,Z1489⟩,⟨bk109.1.2.1.1.2,(zp false [9,39,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1076,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1780,(zp false [23,51] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2626,(zp false [18,33,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1196 u95 95),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2006,(zp false [3,20,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk49.2.2.2.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1361,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp true [11,21,35] [] 0 0 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1573,(zp false [3,23] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨Z2456,(zp false [17,20,53] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1106,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1106,Z1106⟩,⟨Z1850,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨(R Z2675 u120 120),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z343,(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),Z343,Z343⟩,⟨(R Z1226 u56 56),(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2048,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u72 72),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1414,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1414,Z1414⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z985 u81 81),(zp true [11,26,47] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1589,(zp false [9,23] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 53 4 (by decide)),Z164,Z164⟩,⟨Z1148,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1880,(zp false [53,57] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1279,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1279,Z1279⟩,⟨Z2086,(zp false [3,39,53] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1430,(zp true [31,35,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(R u126 (zu 63 1 [62,61,47] (by decide)) 126)⟩,⟨⟨Z1002,(zp true [11,35,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1636,(zp false [17,53] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1007,(zp true [11,47,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u16 Z1641 16),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z176,(m.conC 3 (by decide)),Z176,Z176⟩,⟨Z1153,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1153,Z1153⟩,⟨Z1886,(zp false [3,6,39] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2757 u56 56),(zp false [20,39,63] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [22,26,47] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [3,51,63] [] 0 0 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3065,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1435,(zp true [31,41,47] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u126 (zu 63 1 [61,59,31] (by decide)) 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 11 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1038,(zp true [14,21,35] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1742,(zp false [20,57] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 7 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1175,(zp true [19,26,28] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R Z1969 u6 6),(zp false [3,18,20] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2828,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1319,(zp true [22,47,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R Z2202 u110 110),(zp false [6,18,53] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3099,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z904,(zp true [11,19,22] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk45.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1090 u81 81),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2651 u56 56),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,(zp true [14,21] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1201,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1201,Z1201⟩,⟨Z2023,(R (zp false [3,23,30] [] 0 0 (by decide)) u95 95),Z2023,Z2023⟩,⟨Z2942,(zp false [23,53,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,25,26] [] 0 0 (by decide)) u72 72) u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1377,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1377,Z1377⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z962,(zp true [11,21,62] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1578,(zp false [3,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1122,(zp true [14,31,41] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1858,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨Z2681,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1238,(zp true [21,26,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2054,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨bk43.2.2.2.1.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(zp true [28,31,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z991,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z991,Z991⟩,⟨Z1594,(zp false [17,20] [46] 0 1 (by decide)),Z1594,Z1594⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 27 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1016,(zp true [14,19,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u16 Z1645 16),(zp false [20,23] [46] 0 1 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z183,(zb 57 3 (by decide)),Z183,Z183⟩,⟨Z1157,(zp true [19,22,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1890,(zp false [3,17,18] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u126 Z2768 126),(zp false [20,53,54] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1306 u81 81),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,9,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3074,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,14,21] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1466,(zp true [31,47,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1044,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1044,Z1044⟩,⟨Z1768,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1181,(zp true [19,28,31] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u70 Z1979 70),(zp false [3,18,51] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2833,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1323,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3103 u92 92),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z908,(zp true [11,19,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1520,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1520,Z1520⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1095,(zp true [14,26,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1833,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z1833,Z1833⟩,⟨Z2662,(zp false [20,23,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z323,(zp true [19,26] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1212,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1212,Z1212⟩,⟨Z2032,(zp false [3,23,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2956,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z589,(R (R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u72 72) u90 90) u120 120),Z589,Z589⟩,⟨Z1400,(zp true [26,28,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 Z3195 126),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z970,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z970,Z970⟩,⟨Z1582,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1582,Z1582⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨Z1128,(zp true [14,31,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1869,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1869,Z1869⟩,⟨bk49.2.1.2.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2062,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1423,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z995,(zp true [11,31,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u16 Z1628 16),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 29 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1022,(zp true [14,19,47] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95)⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z190 u72 72),(zb 59 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1161,(zp true [19,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u126 Z2780 126),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1311,(zp true [22,31,59] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2172,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2172,Z2172⟩,⟨Z3078,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z797 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1477,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1068,(zp true [14,22,28] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1775,(zp false [23,33] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [7,19] [32] 0 1 (by decide)) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1190,(zp true [19,31,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u70 Z1988 70),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2837 u120 120),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1327,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1540 u14 14),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1100,(zp true [14,28,38] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1843,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1843,Z1843⟩,⟨Z2669,(zp false [20,24,53] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z340,(zp true [21,35] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1222,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1222,Z1222⟩,⟨Z2044,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2044,Z2044⟩,⟨(R Z2972 u62 62),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2242,(zp false [9,17,23] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [39,51,53] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z982,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z982,Z982⟩,⟨Z1586,(zp false [6,39] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 53 0 (by decide)),Z160,Z160⟩,⟨(R u70 Z1137 70),(zp true [14,38,62] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,(zp false [39,57] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1275,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1275,Z1275⟩,⟨Z2076,(zp false [3,33,39] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z724,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨Z1427,(zp true [28,47,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z999,(zp true [11,35,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1632,(zp false [17,39] [40] 1 0 (by decide)),Z1632,Z1632⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1031,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1031,Z1031⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 59 4 (by decide)),Z194,Z194⟩,⟨Z1165,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z1943,(zp false [3,17,51] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2807,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,19,26] [] 0 0 (by decide)) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1315,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1315,Z1315⟩,⟨Z2177,(zp false [6,17,53] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3089,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1490,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,⟨bk109.2.1.2.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1077,(zp true [14,22,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1781,(zp false [23,51] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2628,(zp false [18,39,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u72 72) u120 120),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1197,(zp true [19,35,59] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2012,(zp false [3,20,53] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1362,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z957,(zp true [11,21,37] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1574,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1574,Z1574⟩,⟨Z2478,(zp false [17,20,63] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1108,(zp true [14,28,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1851,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1851,Z1851⟩,⟨(R Z2676 u120 120),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z344,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z344,Z344⟩,⟨(R Z1227 u56 56),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2049,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨(R u126 Z2984 126),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1415,(zp true [26,47,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z986 u81 81),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1590,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 53 5 (by decide)),Z165,Z165⟩,⟨Z1149,(zp true [14,47,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1882,(zp false [3,6,17] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z372,Z372⟩,⟨Z1280,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1280,Z1280⟩,⟨(R Z2096 u120 120),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3047,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1431,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1431,Z1431⟩,⟨bk45.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u126 (zu 63 1 [62,61,31] (by decide)) 126)⟩,⟨⟨Z1003,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1003,Z1003⟩,⟨(R u16 Z1637 16),(zp false [17,63] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1008,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨(R u16 Z1642 16),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z177,(zb 54 5 (by decide)),Z177,Z177⟩,⟨Z1154,(zp true [19,21,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1887,(zp false [3,6,53] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2758 u56 56) u62 62),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [22,26,62] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [3,53,54] [] 0 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z3067,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1437,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1437,Z1437⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u126 (zu 63 1 [61,47,31] (by decide)) 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 33 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1039 u92 92),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1754,(zp false [20,63] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 62 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1177,(zp true [19,26,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1972,(zp false [3,18,23] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2830,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,19,59] [] 0 0 (by decide)) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1320,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1320,Z1320⟩,⟨(R Z2203 u110 110),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3100 u92 92),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z905,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z905,Z905⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1091 u81 81),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,63] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2652,(zp false [20,23,33] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z310,(zp true [14,47] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1204,(zp true [19,38,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2025,(zp false [3,23,33] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2946,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u72 72) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1381,Z1381⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 Z3185 126),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z967,(zp true [11,22,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1579,(zp false [6,20] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2486 u80 80),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u70 Z1124 70),(zp true [14,31,47] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1859,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [21,28,31] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2056,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨bk43.2.2.1.2.2.2,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94) u95 95),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1420,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95)⟩,⟨⟨Z992,(zp true [11,31,35] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1625,(zp false [17,23] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 28 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1018,(zp true [14,19,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1647,(zp false [20,24] [40] 1 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z187,(zb 57 4 (by decide)),Z187,Z187⟩,⟨Z1158,(zp true [19,22,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk45.1.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u126 Z2769 126),(zp false [20,53,57] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z455,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z455,Z455⟩,⟨Z1308,(zp true [22,31,38] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3075,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z794 16),(zp true [11,14,22] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1467,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1467,Z1467⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1063,(zp true [14,21,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1770,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1770,Z1770⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1184,(zp true [19,28,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1981,(zp false [3,18,53] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2834 u120 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1324,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3104 u92 92),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z921,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z921,Z921⟩,⟨Z1521,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 42 3 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1096,(zp true [14,28,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1837,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),Z1837,Z1837⟩,⟨Z2663,(zp false [20,23,57] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z324,(zp true [19,35] [32] 0 1 (by decide)),Z324,Z324⟩,⟨Z1213,(zp true [21,22,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2038,(zp false [3,23,54] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2962,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z593,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z593,Z593⟩,⟨Z1401,(zp true [26,31,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [33,39,53] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z971,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z971,Z971⟩,⟨Z1583,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 51 2 (by decide)),Z148,Z148⟩,⟨(R u70 Z1131 70),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1870,(zp false [33,39] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z359,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u72 72) u90 90),Z359,Z359⟩,⟨Z1254,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1254,Z1254⟩,⟨Z2064,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2064,Z2064⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1424,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1424,Z1424⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,20,30] [] 0 0 (by decide)) u95 95),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z996,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1629,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1629,Z1629⟩,⟨Z2522,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 30 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1025,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1025,Z1025⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z191,(zb 59 2 (by decide)),Z191,Z191⟩,⟨Z1162,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2783 u120 120),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1312,(zp true [22,31,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2173,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),Z2173,Z2173⟩,⟨Z3079,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z3079,Z3079⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1487,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1487,Z1487⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 37 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1070,(zp true [14,22,31] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1778,(zp false [23,39] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1193,(zp true [19,31,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z1990 u110 110),(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2838 u120 120),(zp false [23,33,39] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1330,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z932 u81 81),(zp true [11,21,26] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1541 u62 62),(zp false [3,20] [40] 1 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨Z2435,(zp false [17,20,39] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1102,(zp true [14,28,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1847,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1847,Z1847⟩,⟨Z2670,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z341,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨(R Z1223 u56 56),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2046,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2046,Z2046⟩,⟨(R u126 Z2973 126),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3211,(zp false [51,53,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z983 u81 81),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1587,(zp false [6,39] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨(R u49 Z2505 49),(zp false [17,24,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 1 (by decide)),Z161,Z161⟩,⟨(R u70 Z1140 70),(zp true [14,41,47] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1877,(zp false [39,63] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.2.1.1,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z363,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z363,Z363⟩,⟨Z1276,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1276,Z1276⟩,⟨Z2077,(zp false [3,33,51] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [27,30,39] [] 0 0 (by decide)) u92 92) u95 95),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1428,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1428,Z1428⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1000,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1000,Z1000⟩,⟨(R u16 Z1633 16),(zp false [17,39] [46] 0 1 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1034,(zp true [14,21,26] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1166,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1166,Z1166⟩,⟨Z1955,(zp false [3,17,53] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2809 u56 56),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,19,28] [] 0 0 (by decide)) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1316,(zp true [22,38,62] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2178,(zp false [6,17,54] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3090,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3090,Z3090⟩⟩,⟨⟨Z883,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1509,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [17,18,20] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 39 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1082,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1082,Z1082⟩,⟨Z1782,(zp false [23,53] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2648,(zp false [18,51,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zp true [11,19] [32] 0 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1198 u95 95),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2017,(zp false [3,20,54] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1365,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z958,(zp true [11,21,38] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1575,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1575,Z1575⟩,⟨(R Z2482 u110 110),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1110,(zp true [14,31,35] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1852,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z1852,Z1852⟩,⟨(R Z2677 u120 120),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z345,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z345,Z345⟩,⟨Z1228,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1228,Z1228⟩,⟨Z2050,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2050,Z2050⟩,⟨(R u126 Z2989 126),(R (zp false [24,30,39] [] 0 0 (by decide)) u95 95),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1416,(zp true [28,31,35] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R Z988 u81 81),(zp true [11,26,59] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1591,(zp false [17,18] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 54 0 (by decide)),Z166,Z166⟩,⟨Z1150,(zp true [14,47,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1883,(zp false [3,6,20] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,33,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,14,19] [] 0 0 (by decide)) u72 72),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1292,(zp true [21,59,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R Z2097 u72 72),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z3052,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1432,(zp true [31,37,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.2.1.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z1004,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1004,Z1004⟩,⟨Z1638,(zp false [17,63] [46] 0 1 (by decide)),Z1638,Z1638⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 27 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1009,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1009,Z1009⟩,⟨Z1643,(zp false [18,39] [46] 0 1 (by decide)),Z1643,Z1643⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z181,(m.conC 9 (by decide)),Z181,Z181⟩,⟨Z1155,(zp true [19,21,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1888,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨(R Z2759 u62 62),(zp false [20,51,54] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [22,28,31] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,9,17] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3070,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1438,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1438,Z1438⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 63 1 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 1 (by decide)),Z35,Z35⟩,⟨(R Z1040 u92 92),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1755,(zp false [20,63] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(m.conC 6 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1178,(zp true [19,26,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1973 70),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2831,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z512,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z512,Z512⟩,⟨Z1321,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2204 u110 110),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3101 u92 92),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z906,(zp true [11,19,26] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1093 u81 81),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2653 u56 56),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z320,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1207,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1207,Z1207⟩,⟨Z2026,(zp false [3,23,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2949,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2949,Z2949⟩⟩,⟨⟨Z579,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),Z579,Z579⟩,⟨Z1382,(zp true [26,28,31] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 Z3186 126),(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z968,(zp true [11,22,31] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1580,(zp false [6,23] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1125,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1125,Z1125⟩,⟨Z1862,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2058,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1421,(zp true [28,31,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z993,(zp true [11,31,37] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1626,(zp false [17,23] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 29 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(zp true [14,19,38] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95),(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z188 u72 72),(m.conC 2 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1159,(zp true [19,22,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u126 Z2777 126),(zp false [20,53,63] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z459,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z459,Z459⟩,⟨Z1309,(zp true [22,31,47] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1468,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1468,Z1468⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1064,(zp true [14,21,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1771,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1771,Z1771⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1186,(zp true [19,28,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u70 Z1982 70),(zp false [3,20,23] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2835 u120 120),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1325,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z922,(zp true [11,19,59] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1524,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1524,Z1524⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1097,(zp true [14,28,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1840,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1840,Z1840⟩,⟨Z2664,(zp false [20,23,63] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z325,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z325,Z325⟩,⟨Z1215,(zp true [21,22,31] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2041,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2041,Z2041⟩,⟨(R Z2968 u62 62),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,39,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [33,39,63] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z979,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z979,Z979⟩,⟨Z1584,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 51 4 (by decide)),Z158,Z158⟩,⟨(R u70 Z1133 70),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1873,(zp false [33,57] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z360,Z360⟩,⟨Z1255,(zp true [21,35,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2067,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),Z2067,Z2067⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1425,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1425,Z1425⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,20,33] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z997,(zp true [11,31,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1630,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1630,Z1630⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 30 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1027,(zp true [14,19,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [20,33] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2574,(zp false [18,20,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z192 u72 72),(m.conC 8 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1163,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2787,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1313,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1313,Z1313⟩,⟨Z2175,(zp false [6,17,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3080,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1488,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1488,Z1488⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1072,(zp true [14,22,47] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1779,(zp false [23,39] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1195 u95 95),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1996,(zp false [3,20,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2893,(zp false [23,33,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1360,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp true [11,21,28] [] 0 0 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),(zp false [3,23] [40] 1 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u16 Z2455 16),(zp false [17,20,51] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1104,(zp true [14,28,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1849,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1849,Z1849⟩,⟨Z2674,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z342,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z342,Z342⟩,⟨(R Z1224 u56 56),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2047,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2047,Z2047⟩,⟨(R u126 Z2978 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,28,31] [] 0 0 (by decide)) u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3220,(zp false [51,53,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R Z984 u81 81),(zp true [11,26,31] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1588,(zp false [9,20] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 53 2 (by decide)),Z162,Z162⟩,⟨(R Z1143 u94 94),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1879,(zp false [39,63] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1278,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1278,Z1278⟩,⟨Z2080,(zp false [3,39,51] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [27,30,53] [] 0 0 (by decide)) u92 92) u95 95),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z750,(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),Z750,Z750⟩,⟨Z1429,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1429,Z1429⟩,⟨bk107.2.2.1.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u126 (zu 63 1 [62,61,59] (by decide)) 126)⟩,⟨⟨Z1001,(zp true [11,35,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1634,(zp false [17,53] [40] 1 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.2.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1036 u92 92),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(m.conC 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1167,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨(R Z1965 u6 6),(zp false [3,17,54] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2810 u56 56),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,19,31] [] 0 0 (by decide)) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1317,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨Z2179,(zp false [6,17,63] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3092,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z894,(zp true [11,14,59] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1510,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1510,Z1510⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1083,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1083,Z1083⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2649 u56 56),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z300,(zp true [11,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1199 u95 95),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2018,(zp false [3,20,57] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1368,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1368,Z1368⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z959,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨Z1576,(zp false [3,39] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 10 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1113,(zp true [14,31,37] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1853,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1853,Z1853⟩,⟨(R Z2679 u120 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z346,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z346,Z346⟩,⟨Z1229,(zp true [21,26,28] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2051,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨(R Z2996 u90 90),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1417,(zp true [28,31,37] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z989,(zp true [11,28,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1592,(zp false [17,18] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 54 1 (by decide)),Z167,Z167⟩,⟨Z1151,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1151,Z1151⟩,⟨Z1884,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,⟨Z2734,(zp false [20,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z406,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z406,Z406⟩,⟨Z1293,(zp true [22,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [3,39,63] [] 0 0 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z3061,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R Z776 u95 95),(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u72 72) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1433,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk45.1.2.2.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨(R u16 Z1639 16),(zp false [18,20] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 26 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
