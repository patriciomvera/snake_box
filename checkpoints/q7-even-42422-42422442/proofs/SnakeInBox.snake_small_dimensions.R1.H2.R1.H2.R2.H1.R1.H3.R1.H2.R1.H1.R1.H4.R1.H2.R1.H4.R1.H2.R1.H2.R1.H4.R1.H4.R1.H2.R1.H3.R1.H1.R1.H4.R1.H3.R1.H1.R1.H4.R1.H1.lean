import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s38583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136904835801273) (lf 140753864228980) (lf 57349)) (node (lf 57727112241161) (lf 12214362166) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 138551887888456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 9298167925027583557696) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 141303956250849) (lf 1071947978161750054) (lf 110511187370117)) (node (lf 16040468623) (lf 954852741804097566) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285802504266) (lf 9298059816646293913624) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 108807751488355205487591464) (lf 1071972721200316458) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268876933) (lf 3195187) (lf 1153049059901898802) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 918841539252813888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1080987069898653896) (lf 9150593953745941037086) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8855504637150434525356) (lf 8560036922513145774088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1810581) (lf 3162467) (lf 8781695128555888640080) (lf 1810581)) (node (lf 35738356244535) (lf 109961766567966) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1135039059036438640) (lf 761931) (lf 761931)) (node (lf 7852679219) (lf 1153029266679037972) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597579) (lf 2056427) (lf 8560081973902582349860) (lf 1597579)) (node (lf 97318121808009) (lf 13826023502) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9150593983432754987092) (lf 7852630117) (lf 7852630117))) (node (node (lf 1663115) (lf 3178761) (lf 1044928579018129450) (lf 1663115)) (node (lf 1071961176328683662) (lf 954870334661230632) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523139599) (lf 7379454321087469649950) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789159081) (lf 127557510299752) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268893331) (lf 3408193) (lf 1044949475108126800) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 1008916280780783688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 9150422822457658785832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16040943823) (lf 1071931485487333384) (lf 16040943823) (lf 16040943823))) (node (node (lf 106113677910169) (lf 3211631) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325111) (lf 123156577386536) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 8855337975369133785142) (lf 2056395) (lf 2056395)) (node (lf 13724936101522781798484) (lf 91270203015206) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1351813) (lf 1153060609606910172) (lf 1098968476816998436) (lf 1351813)) (node (lf 1342104577679573002) (lf 16912769148) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912455614601) (lf 8855193843688383250456) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 116009215361044) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789794823) (lf 3424537) (lf 1044936280431722544) (lf 43432789794823)) (node (lf 1080969475564863656) (lf 136352529481848) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071971074416656582) (lf 8855256897381701435422) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906726091) (lf 950373883335802942) (lf 15906726091) (lf 15906726091))) (node (node (lf 1261056275853262856) (lf 3457353) (lf 936856480001851452) (lf 1261056275853262856)) (node (lf 16711622825) (lf 1117009268907638868) (lf 16711622825) (lf 16711622825)) (node (lf 1777815) (lf 9298167911833444024360) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510992464) (lf 140747018305550) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 105565330604086) (lf 106115691389089) (lf 106115691389089)) (node (lf 16980353237) (lf 9150449853951027707962) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618513108) (lf 855781796473192498) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11208351879) (lf 137455464202430) (lf 828759099599880230) (lf 11208351879)) (node (lf 130303739125925) (lf 1080953530968047640) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 8855256894083166552088) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 950352991003951142) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3162407) (lf 1153035865627951152) (lf 10403094675)) (node (lf 12013838485) (lf 1135014320695902262) (lf 12013838485) (lf 12013838485)) (node (lf 12396716473473078771784) (lf 7527172388865490616350) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091627) (lf 738678308946083848) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080595987) (lf 3359063) (lf 140753326932028) (lf 2080595987)) (node (lf 138001528610995) (lf 100065759117336) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 1116994973712973882) (lf 8120901705) (lf 8120901705)) (node (lf 132507057856721) (lf 1153012774004375572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10847144912192639614982) (lf 136352529055779) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 136351925076026) (lf 614467) (lf 614467)) (node (lf 141302345375905) (lf 9150593969139103825978) (lf 141302345375905) (lf 141302345375905)) (node (lf 66528440393833) (lf 936853186835775550) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9187586568371679461560) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 12482797626) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 131955086458956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 8265096218100487585864) (lf 1990891) (lf 1990891))) (node (node (lf 900803497552822404) (lf 3162371) (lf 6567833617236861780010) (lf 900803497552822404)) (node (lf 12819193999) (lf 1080953531370700830) (lf 12819193999) (lf 12819193999)) (node (lf 14027432139) (lf 9298077831044803428376) (lf 14027432139) (lf 14027432139)) (node (lf 132506789404841) (lf 116010288382000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295441557) (lf 3424567) (lf 114361557975100) (lf 14295441557)) (node (lf 101717107957927) (lf 1008911880586788928) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1116987276863143976) (lf 1745107) (lf 1745107)) (node (lf 1957999) (lf 6567833598545164107784) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3178857) (lf 1153051262549065832) (lf 10551960982613777399830)) (node (lf 1432179320012849182) (lf 123155906297886) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 679963) (lf 7822257256844736544822) (lf 679963) (lf 679963)) (node (lf 16577880243) (lf 1153051256911921172) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 2072701) (lf 7010564478907416199204) (lf 1089541)) (node (lf 128104447385737) (lf 14228676692) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 138554572243056) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 9298276029010826690656) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3162383) (lf 8560145027595900534826) (lf 11476885643)) (node (lf 1369155863667154984) (lf 1135014319756378152) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100949364644900102929465414) (lf 9150341752166807830558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 116011630624828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 3522881) (lf 140753059119208) (lf 10671546515)) (node (lf 12416639129) (lf 1135017068199903304) (lf 12416639129) (lf 12416639129)) (node (lf 974937) (lf 9298023796645367906344) (lf 974937) (lf 974937)) (node (lf 1958095) (lf 1153035862943596552) (lf 1958095) (lf 1958095))) (node (node (lf 15100813465) (lf 3375473) (lf 15100813465) (lf 15100813465)) (node (lf 12819292319) (lf 12215222326) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9298077847537477845046) (lf 1810525) (lf 1810525)) (node (lf 16980549875) (lf 855777398426681386) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1105927) (lf 17249034479) (lf 8707745998485074772004) (lf 1105927)) (node (lf 12550774955) (lf 878288798956634136) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906181) (lf 900814493675225112) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 950373880517230612) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480971) (lf 3359007) (lf 855780690384879664) (lf 10671480971)) (node (lf 11289920815357025861650) (lf 878307492667850806) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1071970524325265550) (lf 7527109338470707314718) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943787) (lf 1098994320709419076) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715631349909) (lf 3440973) (lf 140750642249788) (lf 101715631349909)) (node (lf 1531963) (lf 1117015865977405536) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 837769597792239670) (lf 2023623) (lf 2023623)) (node (lf 13577312604388730732592) (lf 738678309751390228) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1315106069256880132) (lf 3539321) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115288670369) (lf 116560447045686) (lf 106115288670369) (lf 106115288670369)) (node (lf 2072797) (lf 8265042167208377647162) (lf 2072797) (lf 2072797)) (node (lf 8121147447) (lf 104465953980478) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7305658333200028598407) (lf 17249050817) (lf 828760199111524390) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 756694358199435294) (lf 15906250925) (lf 15906250925)) (node (lf 5302214667) (lf 7527109335172172431384) (lf 5302214667) (lf 5302214667)) (node (lf 62129454243913) (lf 950367284655325222) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 3309863) (lf 1153055656837546032) (lf 1220629)) (node (lf 16443187365) (lf 918836589504331834) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573321) (lf 9298059819944828796958) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127639725) (lf 1044923083607834632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 3539287) (lf 8560172060188781084734) (lf 1269907)) (node (lf 855786745484361882) (lf 112160387203096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 954875282731991116) (lf 14564368585) (lf 14564368585)) (node (lf 132507057660081) (lf 7231916391796985692180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100616656707719) (lf 10940039198) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 113262583201856) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 9298276008120105762874) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 13872496543863466164312) (lf 1044942876427747396) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1335429) (lf 8389615731) (lf 6494019616045590200356) (lf 1335429)) (node (lf 128104447402149) (lf 13087801408) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181895) (lf 123159127523406) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 9298276015816687157320) (lf 1990819) (lf 1990819))) (node (node (lf 900812294652502148) (lf 3260675) (lf 7674647268860702900266) (lf 900812294652502148)) (node (lf 16040583335) (lf 1134996726899245086) (lf 16040583335) (lf 16040583335)) (node (lf 14027432133) (lf 9298113859841822457880) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803301) (lf 116010422599730) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408773) (lf 3391803) (lf 134152767569980) (lf 14295408773)) (node (lf 135802505339063) (lf 1116998271643877440) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 8264961092519480180776) (lf 1744981) (lf 1744981)) (node (lf 1648379043718676558) (lf 1153018270757289992) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 720663361889681550) (lf 3309929) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953575607) (lf 11544100904) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 9297996782744185028662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727597867123) (lf 855774099891798052) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 2483200005) (lf 14020088513050675347516) (lf 855785095276511268) (lf 2483200005)) (node (lf 128105521160329) (lf 16107462768) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 7379409281792660979736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 950367282642059272) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758734475) (lf 3178773) (lf 1153029268155433002) (lf 13758734475)) (node (lf 16174686381) (lf 109962706837576) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644899552838074382) (lf 954857689606422558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 129749620514876) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3227973) (lf 1099009163311087726) (lf 12282159239)) (node (lf 136902151184567) (lf 954875284275494988) (lf 136902151184567) (lf 136902151184567)) (node (lf 679959) (lf 8855337967672552390696) (lf 679959) (lf 679959)) (node (lf 62129856946225) (lf 7231790287708884205582) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 303139) (lf 3506545) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 13691617356) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 8855446061760190873654) (lf 6241820749) (lf 6241820749)) (node (lf 16980582645) (lf 101166882226224) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2617368583) (lf 17248936127) (lf 9003074047650059616292) (lf 2617368583)) (node (lf 129205167038635) (lf 837759151089598488) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 1116987275789402136) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 116009886548010) (lf 7986798631) (lf 7986798631))) (node (node (lf 113810124955783) (lf 3490079) (lf 1062946276330930224) (lf 113810124955783)) (node (lf 12550824083) (lf 927841589735833654) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 9297996769550045495326) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 1099005866588143720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 119309428007049) (lf 3440975) (lf 1098992666072973372) (lf 119309428007049)) (node (lf 33539064487979) (lf 1135030264486920288) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 1080963977670688822) (lf 1777753) (lf 1777753)) (node (lf 132507192107185) (lf 140748226986004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15369314469) (lf 3391869) (lf 15369314469) (lf 15369314469)) (node (lf 869299194036617376) (lf 138550679928886) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 7822338323837052616762) (lf 1843297) (lf 1843297)) (node (lf 16712130791) (lf 17181376672) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9740205152082650513412) (lf 17248952545) (lf 882806693175001126) (lf 9740205152082650513412)) (node (lf 12819243179) (lf 819744752982736926) (lf 12819243179) (lf 12819243179)) (node (lf 8634004080183119200394) (lf 9150422813661565763608) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 950357389318963242) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243039678253408274) (lf 3244331) (lf 1062947375842558002) (lf 1243039678253408274)) (node (lf 134152768077988) (lf 1008913531397734458) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178579145) (lf 9150503881753393463326) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091597) (lf 6493992579054663139336) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671579275) (lf 3318163) (lf 1153035866970128452) (lf 10671579275)) (node (lf 1126002723126591642) (lf 131951596797976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711950553) (lf 1135020367338766414) (lf 16711950553) (lf 16711950553)) (node (lf 141303419117745) (lf 1062950677062189076) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 127005875298439) (lf 11274838056) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 136352327729216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 7822338327135587500096) (lf 876647) (lf 876647)) (node (lf 141303956299961) (lf 1062963872007028816) (lf 141303956299961) (lf 141303956299961))))) (node (node (node (node (lf 1335431) (lf 16980599027) (lf 828759099465662500) (lf 1335431)) (node (lf 101716168335497) (lf 13691543628) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 123159530176596) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 9298167931624653324364) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885902347) (lf 3350935) (lf 936849888971980842) (lf 2885902347)) (node (lf 1071961176731369638) (lf 878301994170105896) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15906480325) (lf 9298239960631389061144) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899561) (lf 1098994319501459506) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3691192343) (lf 3309885) (lf 140750240546878) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 918844288233209928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 7527109343968265453608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 882780298319200264) (lf 16175194343) (lf 16175194343))) (node (node (lf 855771350710796430) (lf 3244397) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581247) (lf 109962437656616) (lf 1581247) (lf 1581247)) (node (lf 1810587) (lf 7822284278442500816950) (lf 1810587) (lf 1810587)) (node (lf 68727597867093) (lf 1062939682751217700) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000343173) (lf 141304224719085) (lf 882795691481989156) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 16644333688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 9297870665461944008728) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 116010825924622) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679533) (lf 3293461) (lf 8560090987698906873904) (lf 1679533)) (node (lf 106114751766697) (lf 123156846370912) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858267791) (lf 7084369466302363254814) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 134154579509308) (lf 7449960491) (lf 7449960491))) (node (node (lf 1261021641035644936) (lf 3211591) (lf 1044939574134423612) (lf 1261021641035644936)) (node (lf 12953526441) (lf 1135019269370642508) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038938879508502) (lf 8855355982071061905448) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695761) (lf 1153011674090078222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351843) (lf 3309941) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 16107536496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 9298276005921082507318) (lf 15101305037) (lf 15101305037)) (node (lf 139104664461525) (lf 1098975076840013872) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134560903) (lf 140754267586798) (lf 765703200144965670) (lf 10134560903)) (node (lf 97318390292645) (lf 918841536568459288) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 7379517368183718068248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 134154579869812) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3227941) (lf 7231979457584931782704) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1080971125167358006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 8265006123018195828766) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788193594314408036) (lf 8559928836122088685576) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 1099005860212703292) (lf 7969822186296669536392)) (node (lf 94905178124558541550665754) (lf 1135043458626453624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 918836590108311610) (lf 5973385241) (lf 5973385241)) (node (lf 141303419363537) (lf 8781388850795878055956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8412490009117514285188) (lf 3506557) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027619828400288) (lf 113262180548666) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457348688) (lf 8265096210403906191418) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2023655) (lf 129753110380604) (lf 2023655) (lf 2023655)))) (node (node (node (lf 92919001325703) (lf 141304224751841) (lf 882796790993616934) (lf 92919001325703)) (node (lf 11879637135) (lf 878307491057238046) (lf 11879637135) (lf 11879637135)) (node (lf 59928820162629) (lf 7822320290746845429784) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 950367284923760682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268876947) (lf 3211569) (lf 8560145031993947045938) (lf 10268876947)) (node (lf 1499191) (lf 1116999922454822970) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 8855392005370522796062) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127590573) (lf 1153011673687425032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1319067) (lf 3473761) (lf 1153051260133146692) (lf 1319067)) (node (lf 1423205656265465914) (lf 11544018974) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711884953) (lf 1080987067414872160) (lf 16711884953) (lf 16711884953)) (node (lf 9445818464107209818288) (lf 1098959680723976212) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 22542605918217) (lf 1409091) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 116561655005256) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 9298077853035035983936) (lf 1925349) (lf 1925349)) (node (lf 136905641238713) (lf 140753058922600) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 90117) (lf 9445854497302812360920) (lf 6272640672762163413028) (lf 90117)) (node (lf 26940786647049) (lf 13087719478) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 113263388508236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 9150666030031676768320) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111941) (lf 141303956119745) (lf 1098969576328626214) (lf 110512261111941)) (node (lf 12819194023) (lf 954870333990141982) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285601153092) (lf 7822338305145354944536) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751488355205353373736) (lf 1098994318964588586) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1253525) (lf 3227955) (lf 1153051258925187122) (lf 1253525)) (node (lf 11437512784544503578646) (lf 927847087293972544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 9298167906335885885470) (lf 1728595) (lf 1728595)) (node (lf 9298240007368015970476) (lf 1153012773199069192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120957017735316) (lf 3195235) (lf 1153049061915164752) (lf 120957017735316)) (node (lf 35738356244511) (lf 112160789856286) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 7084387493895012302902) (lf 1007709) (lf 1007709)) (node (lf 16577896691) (lf 1153035863748902932) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 2056379) (lf 8781442902787499622436) (lf 1335443)) (node (lf 128104984289445) (lf 14227767331) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 136354475212896) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 9298167936022699835476) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3211529) (lf 1062942977796046890) (lf 10403045515)) (node (lf 1450033) (lf 1080971124227833896) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 7527028273677414498334) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835670185) (lf 129756533555308) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3440961) (lf 1062963873617641552) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1080973874818842696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 7379562412976084877352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1958123) (lf 140746615652360) (lf 1958123) (lf 1958123))) (node (node (lf 123705863954585) (lf 3244399) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 131952670539816) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 9298059833138968330294) (lf 1663131) (lf 1663131)) (node (lf 139104933028083) (lf 801734202898137130) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1613957) (lf 1139548161054703836) (lf 140748494700580) (lf 1613957)) (node (lf 1342130966965346338) (lf 16912449603) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128106595147913) (lf 9297915701458217795608) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 950352989795991572) (lf 1892455) (lf 1892455))) (node (node (lf 1215988393071165446) (lf 3473689) (lf 1062950678941237296) (lf 1215988393071165446)) (node (lf 1466419) (lf 138551552737404) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 9150404802561591132190) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906726059) (lf 1062965523287736382) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056275853246472) (lf 3539273) (lf 1062957271447273532) (lf 1261056275853246472)) (node (lf 16711622809) (lf 1135023667417153620) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 9150666016837537234984) (lf 1728711) (lf 1728711)) (node (lf 13577312605488510992432) (lf 8707745986390446866446) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1315073083908046852) (lf 3449251) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197744825) (lf 109963377180726) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810645) (lf 9298023806540972556346) (lf 1810645) (lf 1810645)) (node (lf 2023543) (lf 1062947379332612146) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 17249050873) (lf 792724797909237798) (lf 13355835527)) (node (lf 15906218155) (lf 1080971123154092056) (lf 15906218155) (lf 15906218155)) (node (lf 7181279307) (lf 9150404799263056248856) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 950357389050527782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3211559) (lf 8707908134668730171440) (lf 12013707411)) (node (lf 16443138213) (lf 864793393975787578) (lf 16443138213) (lf 16443138213)) (node (lf 12396716473473078755400) (lf 8265042151815214858270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873101) (lf 792721504474628104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080595979) (lf 3424599) (lf 1099009158747635772) (lf 2080595979)) (node (lf 105015911211163) (lf 102264782405656) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 1135009372222488634) (lf 5973286937) (lf 5973286937)) (node (lf 132507057856689) (lf 7231889370199221420052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282306727) (lf 10939990040) (lf 12282306727) (lf 12282306727)) (node (lf 1614019) (lf 138550948364346) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 9298167921729048674362) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 13872496543863466164312) (lf 1062953976402378814) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1106053) (lf 9445854497302006923448) (lf 747687702123823140) (lf 1106053)) (node (lf 97318121824421) (lf 13087752250) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 136353133035596) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8855392028460266979400) (lf 1925315) (lf 1925315))) (node (node (lf 900812293645844612) (lf 3195139) (lf 7674638261661448142890) (lf 900812293645844612)) (node (lf 16040583339) (lf 1080971123556745246) (lf 16040583339) (lf 16040583339)) (node (lf 13758980293) (lf 8265096191712208519192) (lf 13758980293) (lf 13758980293)) (node (lf 136904835915977) (lf 950367285326413872) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220741) (lf 3506487) (lf 127555697705020) (lf 1220741)) (node (lf 135802102669491) (lf 1008913531800387648) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 6863008542915004121128) (lf 1728707) (lf 1728707)) (node (lf 1648379043718709350) (lf 792708305234821128) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10551960982613777399822) (lf 3211625) (lf 1153055660595642472) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 131951999451166) (lf 12953575611) (lf 12953575611)) (node (lf 1007691) (lf 8264979114614571089974) (lf 1007691) (lf 1007691)) (node (lf 16846315699) (lf 1153055654958497812) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1409359877) (lf 68727732084845) (lf 7674647265562168016932) (lf 1409359877)) (node (lf 101716705222793) (lf 15033720928) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 116009886015530) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3211535) (lf 8707718980185845383210) (lf 13624500363)) (node (lf 167133284016168) (lf 100067102187574) (lf 167133284016168) (lf 167133284016168)) (node (lf 100948774286038799349235726) (lf 9297915704756752678942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 114354779979836) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282159251) (lf 3547567) (lf 1071986466035187820) (lf 12282159251)) (node (lf 16711622839) (lf 1135017070347386952) (lf 16711622839) (lf 16711622839)) (node (lf 729111) (lf 7527172394363048755240) (lf 729111) (lf 729111)) (node (lf 1974385) (lf 1153049057083326472) (lf 1974385) (lf 1974385))) (node (node (lf 15101075617) (lf 3441009) (lf 15101075617) (lf 15101075617)) (node (lf 1564855) (lf 12483657786) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 8265096208204882935862) (lf 6510321749) (lf 6510321749)) (node (lf 16443662549) (lf 1098971778305130538) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1006706695) (lf 17249034431) (lf 1153029267752779812) (lf 1006706695)) (node (lf 11611234443) (lf 94568939978776) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 954857689203769368) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1044951121959649300) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3408159) (lf 882802288551755824) (lf 113810124955787)) (node (lf 12550856883) (lf 900819991971561526) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 7822257243650597011486) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1062963868517163088) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094446217) (lf 3457357) (lf 1044949469739221052) (lf 101715094446217)) (node (lf 34638710399027) (lf 1135030259721961507) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 918834391085056054) (lf 1630359) (lf 1630359)) (node (lf 132507192107241) (lf 792721505279934484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611218085) (lf 3187075) (lf 11611218085) (lf 11611218085)) (node (lf 141300197695665) (lf 123157516910646) (lf 141300197695665) (lf 141300197695665)) (node (lf 794719) (lf 8855337977568157040698) (lf 794719) (lf 794719)) (node (lf 7986896951) (lf 107764488863812) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1122313) (lf 17249018097) (lf 7674647266661679644710) (lf 1122313)) (node (lf 15906218149) (lf 878294296917508126) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 7822257240352062128152) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 1062965521677123622) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46730922074131) (lf 3326247) (lf 101167015624754) (lf 46730922074131)) (node (lf 16443187349) (lf 918841538850160698) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595529) (lf 7822338308443889827870) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091621) (lf 140748226887688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269899) (lf 3359067) (lf 8560226103384309628990) (lf 1269899)) (node (lf 1126004372998078634) (lf 113259898847256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 1008918478260535372) (lf 16711885013) (lf 16711885013)) (node (lf 141303419314385) (lf 8560081965106489327636) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282290311) (lf 10603749406) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 7527172407557188288576) (lf 843877) (lf 843877)) (node (lf 1693419988264484952) (lf 1098986071956291652) (lf 1693419988264484952) (lf 1693419988264484952))))) (node (node (node (node (lf 1597573) (lf 8389615723) (lf 6567806592340562624548) (lf 1597573)) (node (lf 101716705222823) (lf 13423108168) (lf 101716705222823) (lf 101716705222823)) (node (lf 98531217785703672605851654) (lf 131955220676686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 8265096220299510841420) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3293443) (lf 8560090984400371990570) (lf 1138699)) (node (lf 16040386703) (lf 1135014319085289502) (lf 16040386703) (lf 16040386703)) (node (lf 130306960662733) (lf 8855446045267516456984) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 950367285460631602) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3178813) (lf 17181376572) (lf 1237015)) (node (lf 101717107859607) (lf 1116999922857476160) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 9297978760649094119464) (lf 64327135043605) (lf 64327135043605)) (node (lf 1648378493627318350) (lf 8560090965708674318344) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 855771900802187414) (lf 3342697) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691372703) (lf 100066832859176) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 7379562420672666271798) (lf 1810643) (lf 1810643)) (node (lf 66528306159701) (lf 882795697656070180) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630683653) (lf 14020088513050675216444) (lf 1044936279626416164) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 16107044931) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877828) (lf 7822131139562495524888) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1098994316682887176) (lf 15638241445) (lf 15638241445))) (node (node (lf 1417349) (lf 3195157) (lf 9003074050948594499626) (lf 1417349)) (node (lf 12953460905) (lf 109964250415176) (lf 12953460905) (lf 12953460905)) (node (lf 114912858300615) (lf 1008900885134966814) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255283307) (lf 129756532932668) (lf 8255283307) (lf 8255283307))) (node (node (lf 6715326495144419672198) (lf 3260741) (lf 140753461772398) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 1008918479804039244) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 9298059825442386935848) (lf 974919) (lf 974919)) (node (lf 62129856913489) (lf 8707529813608332689422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 319523) (lf 3195253) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 13825835086) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369941) (lf 9150593966940080570422) (lf 8389369941) (lf 8389369941)) (node (lf 136905641205973) (lf 96767761154096) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4764852231) (lf 16846348479) (lf 1153051257985663012) (lf 4764852231)) (node (lf 12550758539) (lf 878304192119652376) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1135001674298916888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 116010289201200) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3522847) (lf 1071953475719888944) (lf 13892706439)) (node (lf 16308986035) (lf 954870335600754742) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412361) (lf 7379562407478526738462) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 140753058463827) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6789122479188201341064) (lf 3457359) (lf 140751447654460) (lf 6789122479188201341064)) (node (lf 33539064487963) (lf 1117024662070427760) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288981) (lf 1116992774689718326) (lf 6510288981) (lf 6510288981)) (node (lf 141303419363561) (lf 6493992585651732906004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11611185285) (lf 3416479) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231119024) (lf 105565599039546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 8265060181606887161914) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16712130743) (lf 104464342564924) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 79791760605869319544422404) (lf 17248952513) (lf 1044936279760633894) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 878301993499017246) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 9297996766251510611992) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 116010826154026) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981044251920580612) (lf 3309867) (lf 1098976173398392882) (lf 10182981044251920580612)) (node (lf 134152768077972) (lf 1080966172666970147) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353741) (lf 9298077834343338311710) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091565) (lf 738665109706276872) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12550660251) (lf 3375457) (lf 8707908145663846449220) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 136349643374616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 1008922876307046484) (lf 15101272217) (lf 15101272217)) (node (lf 9445818464107210014928) (lf 882786895388966932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8486322021408760414342) (lf 13087604776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 138551351017536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 8265060184905422045248) (lf 942187) (lf 942187)) (node (lf 136905775456441) (lf 1098992669026058320) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1597575) (lf 16980599019) (lf 792723698397610020) (lf 1597575)) (node (lf 128105521160359) (lf 13690830915) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 131955623329876) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 9298239989218691383372) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171595) (lf 3482023) (lf 1062950678538584106) (lf 1171595)) (node (lf 1071953479747289230) (lf 837761900606865448) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15906611405) (lf 9298275989428408090648) (lf 15906611405) (lf 15906611405)) (node (lf 128108474212521) (lf 14161477692) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080563219) (lf 3277119) (lf 936856486981271620) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 927851487487967304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 7822257249148155150376) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194319) (lf 936823494652952584) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805829785) (lf 3309933) (lf 10805829785) (lf 10805829785)) (node (lf 12953575583) (lf 112161460944936) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 9150449851752004452406) (lf 1728715) (lf 1728715)) (node (lf 66528306045013) (lf 1098968479770247204) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 11074084997) (lf 9445872513900345131228) (lf 1044925280483246116) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 16643981379) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 6715371531134182948888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 116008006680590) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729888388) (lf 3326229) (lf 101166881407024) (lf 112161729888388)) (node (lf 132503030833321) (lf 123158389948512) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967695) (lf 7527091324072197799966) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 17180549180) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573011789929414664) (lf 3293511) (lf 1062953972912341052) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 1008919579315667022) (lf 12953526425) (lf 12953526425)) (node (lf 1777875) (lf 8265096200508301541416) (lf 1777875) (lf 1777875)) (node (lf 62129722695729) (lf 747675607495917582) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368227) (lf 3252619) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 16644407416) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 7379562422871689527354) (lf 16980386013) (lf 16980386013)) (node (lf 16980549861) (lf 140749300826160) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208302727) (lf 140754267586750) (lf 7010528451209908797478) (lf 11208302727)) (node (lf 11879686315) (lf 954870333587488792) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443769480) (lf 7527091320773662916632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 17181179987) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812111379) (lf 3260709) (lf 7674701315354766327856) (lf 1812111379)) (node (lf 12416606373) (lf 1135007169977434147) (lf 12416606373) (lf 12416606373)) (node (lf 62127843418185) (lf 8855301933377975222302) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429734148749317144652) (lf 6493920521460625080328) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 140753058463804) (lf 7969822190145161576584)) (node (lf 94905178124558541550600218) (lf 86871619387416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 954865387127341114) (lf 6510288969) (lf 6510288969)) (node (lf 141303419363505) (lf 1153011674492731412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8855392020763685584954) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2023607) (lf 130852622024764) (lf 2023607) (lf 2023607)))) (node (node (node (lf 110511187370119) (lf 141304224686305) (lf 936839987327369254) (lf 110511187370119)) (node (lf 16040468647) (lf 900827138461597726) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114947140) (lf 8265042148516679974936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820840) (lf 950373881993625642) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10268876947) (lf 3244337) (lf 8707718984583891894322) (lf 10268876947)) (node (lf 34638307680295) (lf 900825489529700416) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 9150539910550412492830) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139104127393965) (lf 6494001586253917896712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269909) (lf 3490145) (lf 1153052359644790852) (lf 1269909)) (node (lf 173731159187514) (lf 100066161770526) (lf 173731159187514) (lf 173731159187514)) (node (lf 9150593986187708924056) (lf 1117015864433901664) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445818464106941382832) (lf 140747420958740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 57727112241189) (lf 1597612) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 9150512907644345892928) (lf 1990885) (lf 1990885)) (node (lf 141303956185305) (lf 1099008062188847212) (lf 141303956185305) (lf 141303956185305)))))) (node (node (node (node (node (lf 155653) (lf 9445854497302812360888) (lf 6494001601647080685604) (lf 155653)) (node (lf 57727649128485) (lf 12482723875) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 9298276011418640646208) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 141303419248833) (lf 140748628918310) (lf 110512261243017)) (node (lf 11476983951) (lf 1008895937332641822) (lf 11476983951) (lf 11476983951)) (node (lf 12249124504285802504260) (lf 8265060162915189489688) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803303) (lf 140751649718314) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295441557) (lf 3309875) (lf 104465953177660) (lf 14295441557)) (node (lf 11437512780695877238806) (lf 954868685058244672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 696403) (lf 9150666011339979096094) (lf 696403) (lf 696403)) (node (lf 9298226494919463764140) (lf 6494019600652427411464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3309923) (lf 1153051260938453072) (lf 1302559)) (node (lf 35738356211743) (lf 113260301500446) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 7379535399074901999670) (lf 761883) (lf 761883)) (node (lf 16846332147) (lf 1153049057888632852) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597587) (lf 16846315707) (lf 1153018272636338212) (lf 1597587)) (node (lf 101716168319113) (lf 14228414548) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 138553498501216) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 9298276022413756923988) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3227913) (lf 140748897353770) (lf 11476787339)) (node (lf 62126769446953) (lf 1116999921246863400) (lf 62126769446953) (lf 62126769446953)) (node (lf 43435743043599) (lf 8264898036627138740254) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063176) (lf 134154580066420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893319) (lf 3473729) (lf 1098992670636671056) (lf 10268893319)) (node (lf 12953526455) (lf 1117002669690388552) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 7527136365566029725736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040911055) (lf 8560172030501967134728) (lf 16040911055) (lf 16040911055))) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564859) (lf 136350717116456) (lf 1564859) (lf 1564859)) (node (lf 2056347) (lf 7822338321638029361206) (lf 2056347) (lf 2056347)) (node (lf 16712114419) (lf 101166479573034) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 13221666949) (lf 1153060609204256988) (lf 8560145024297365651492) (lf 13221666949)) (node (lf 1342130965958639626) (lf 16913031292) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107132035269) (lf 819749700382408728) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 950356288330924052) (lf 7449944167) (lf 7449944167))) (node (node (lf 1216014781350232070) (lf 3490073) (lf 1098979475960266800) (lf 1216014781350232070)) (node (lf 11289668611578869858322) (lf 837769597188259894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1071971074416656526) (lf 9297978755151535980574) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846282987) (lf 950373883738456132) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349911) (lf 3375437) (lf 1071964470836232252) (lf 101715631349911)) (node (lf 136902151184537) (lf 1080987066810892384) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023635) (lf 9298239969427482083368) (lf 2023635) (lf 2023635)) (node (lf 13577312605488510795824) (lf 1153049057485979662) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1315106069458231330) (lf 3473785) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691323553) (lf 112162400469046) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353229) (lf 7527172404258653405242) (lf 16980353229) (lf 16980353229)) (node (lf 8121147507) (lf 140749435043890) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11208417415) (lf 17249050865) (lf 8560081975002093977638) (lf 11208417415)) (node (lf 11879686309) (lf 1116999920173121560) (lf 11879686309) (lf 11879686309)) (node (lf 5167996939) (lf 9297978751853001097240) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 116010826121254) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3227943) (lf 1153049059767681072) (lf 12013723795)) (node (lf 16443138197) (lf 878307492936286266) (lf 16443138197) (lf 16443138197)) (node (lf 114912858317001) (lf 8855337962174994251806) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873069) (lf 101165808287752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3959676955) (lf 3473751) (lf 140753461166140) (lf 3959676955)) (node (lf 138001528610987) (lf 105563317338136) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 1080973873275338824) (lf 8120901657) (lf 8120901657)) (node (lf 141303419347153) (lf 8707628896098669903892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11342766215) (lf 10201096216) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 109964048269376) (lf 1630403) (lf 1630403)) (node (lf 1013430876934635680) (lf 9150666026733141884986) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1693419988264583272) (lf 1098982773421408318) (lf 1693419988264583272) (lf 1693419988264583272))))) (node (node (node (node (lf 1138821) (lf 9445854496202495295672) (lf 8560036937906308562980) (lf 1138821)) (node (lf 101716168335525) (lf 12886237248) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 138552156323916) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 8855446071655795523656) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3227907) (lf 8560081977201117233194) (lf 7379454317793297612932)) (node (lf 16040419471) (lf 1116982328389730334) (lf 16040419471) (lf 16040419471)) (node (lf 15906480331) (lf 8855392002071987912728) (lf 15906480331) (lf 15906480331)) (node (lf 136904835915945) (lf 1098994319367241776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295408773) (lf 3522871) (lf 129754720993340) (lf 14295408773)) (node (lf 105015777091751) (lf 1080969474624847936) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 7084369471799921393704) (lf 1990867) (lf 1990867)) (node (lf 13503521126143666995278) (lf 7231916385199915925512) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10551960982613777367054) (lf 3228009) (lf 1153055660864077932) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 136350046027806) (lf 106115691405471) (lf 106115691405471)) (node (lf 614427) (lf 8855274924974350483510) (lf 614427) (lf 614427)) (node (lf 9224480056519836713138) (lf 792723705108496420) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 68727329366077) (lf 8560090981101837107236) (lf 2483101701)) (node (lf 128105521225897) (lf 15033172035) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933166948361) (lf 6198817661073102192664) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 950352988990685192) (lf 15906709733) (lf 15906709733))) (node (node (lf 1417355) (lf 3244303) (lf 1153025969620500522) (lf 1417355)) (node (lf 11879686313) (lf 102266125443130) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 819749700785061918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 116012436029500) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546503) (lf 3178821) (lf 1099008063799459948) (lf 10671546503)) (node (lf 106115288719529) (lf 927853686511222860) (lf 106115288719529) (lf 106115288719529)) (node (lf 680007) (lf 7822320299542938452008) (lf 680007) (lf 680007)) (node (lf 62129856946281) (lf 1153051256106614792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819292319) (lf 12886310976) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 8855392018564662329398) (lf 6510321741) (lf 6510321741)) (node (lf 139104933028069) (lf 140748898172970) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2617319431) (lf 17249001711) (lf 1153035864822644772) (lf 2617319431)) (node (lf 15772000427) (lf 107213927677976) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 1008900884732313624) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986864231) (lf 1062965520469164052) (lf 7986864231) (lf 7986864231))) (node (node (lf 13892706443) (lf 3440927) (lf 936845484885508144) (lf 13892706443)) (node (lf 12282388627) (lf 900827140072210486) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 8264979101420431556638) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 1098994321514725456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715631349897) (lf 3490125) (lf 1062963868517138492) (lf 101715631349897)) (node (lf 34638710399019) (lf 1135030262339436640) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 954863188104085558) (lf 2023575) (lf 2023575)) (node (lf 141303419363565) (lf 87970862825492) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695649) (lf 131953610063926) (lf 141300197695649) (lf 141300197695649)) (node (lf 778319) (lf 9150485882748046737466) (lf 778319) (lf 778319)) (node (lf 7986798647) (lf 129754721419372) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 40134926082057) (lf 17249018081) (lf 8560090982201348735014) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 94568940027934) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 8264979098121896673304) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1098994318696153126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46730922074117) (lf 3162411) (lf 1062950679075455026) (lf 46730922074117)) (node (lf 16443023509) (lf 954870335869190202) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353743) (lf 8265060166213724373022) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823949) (lf 6125057697579801018376) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1532059) (lf 3391835) (lf 1153051259730493502) (lf 1532059)) (node (lf 1126004372998078618) (lf 116558433779736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 1117004869317623884) (lf 14564368537) (lf 14564368537)) (node (lf 141303419314353) (lf 1153018271562596372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15503646887) (lf 13087522846) (lf 15503646887) (lf 15503646887)) (node (lf 55531042054213) (lf 123158187999296) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 9150485886046581620800) (lf 876645) (lf 876645)) (node (lf 1693419988130267224) (lf 140750643003460) (lf 1693419988130267224) (lf 1693419988130267224))))) (node (node (node (node (lf 1138823) (lf 8389615675) (lf 765702100633337892) (lf 1138823)) (node (lf 97318121824393) (lf 13422362691) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 136353267253326) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 8855392030659290234956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3318163) (lf 8707664936990316838954) (lf 2885804043)) (node (lf 16040583311) (lf 819747494782369827) (lf 16040583311) (lf 16040583311)) (node (lf 14832771277) (lf 9150593950447406153752) (lf 14832771277) (lf 14832771277)) (node (lf 132506789388457) (lf 1044951123972915250) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080579607) (lf 3244349) (lf 936853188446388286) (lf 2080579607)) (node (lf 135802102669479) (lf 1135012670153392192) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 7084387486198430908456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 101164197052424) (lf 16175194347) (lf 16175194347))) (node (node (lf 855771900802187406) (lf 3178861) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575607) (lf 102265856147496) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 7527136373262611120182) (lf 1810635) (lf 1810635)) (node (lf 68727329415253) (lf 936838893184614436) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 14020088513050138345532) (lf 1062950678135930916) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 16107724912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 8264852997332330070040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 950340894765252622) (lf 16443613413) (lf 16443613413))) (node (node (lf 1679493) (lf 3227925) (lf 801737494722134064) (lf 1679493)) (node (lf 16174686377) (lf 116559776604244) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 1116987276192055326) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 129749620613180) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253401) (lf 3293509) (lf 140753864425588) (lf 1253401)) (node (lf 136901614297257) (lf 1080976073842098252) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 7822338313941447966760) (lf 581655) (lf 581655)) (node (lf 62129856913457) (lf 87970460172302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352291) (lf 3228021) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 14228488276) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 16712114405) (lf 855780696961564720) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4765048839) (lf 16846282943) (lf 9003083054849314373668) (lf 4765048839)) (node (lf 15772115115) (lf 900809545872900120) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 6863008534118911098904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 14161477792) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892837519) (lf 3178789) (lf 1098975073886765104) (lf 13892837519)) (node (lf 16308920467) (lf 1008913531129298998) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434569) (lf 7527136360068471586846) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930661) (lf 1099008065611399276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7969714099905612644488) (lf 3293521) (lf 1062977062656868412) (lf 7969714099905612644488)) (node (lf 67624059232307) (lf 1135039058432458864) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 1135007173199233078) (lf 5973385289) (lf 5973385289)) (node (lf 132507192074449) (lf 738671706776043540) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15369347237) (lf 3441021) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231119008) (lf 109963645616186) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517712) (lf 8855355991966666555450) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2023667) (lf 107762877497404) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9740205152083657170950) (lf 17248821441) (lf 140749837746214) (lf 9740205152083657170950)) (node (lf 16040468651) (lf 837759151492251678) (lf 16040468651) (lf 16040468651)) (node (lf 44535388921925) (lf 8265006119719660945432) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 116009885728810) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678052057092) (lf 3326251) (lf 140749434224690) (lf 1243039678052057092)) (node (lf 134152365310100) (lf 1080966176089964602) (lf 134152365310100) (lf 134152365310100)) (node (lf 132506252353737) (lf 7822347315643144585246) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057627309) (lf 8560027915313891016712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550627475) (lf 3408225) (lf 1153049061109858372) (lf 12550627475)) (node (lf 68723839311931) (lf 138548666662936) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885001) (lf 1080980470345105492) (lf 16711885001) (lf 16711885001)) (node (lf 9445818464107210014896) (lf 1062930883168141332) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1384489) (lf 1409059) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 112163608428616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 8855355995265201438784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283625) (lf 140751448309840) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1204363) (lf 16980598971) (lf 7010555471708161441828) (lf 1204363)) (node (lf 128104447402121) (lf 13691805772) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 136353669906516) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 9150593980134220103758) (lf 7047258181) (lf 7047258181))) (node (node (lf 1269899) (lf 3514795) (lf 140749837778986) (lf 1269899)) (node (lf 1071961176731369614) (lf 900827139132686376) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898132676) (lf 6715371534432717832222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 116011631575108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080563207) (lf 3350935) (lf 1044942878038360132) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 954873083104755784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 8264979106917989695528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974511) (lf 1044909887320457224) (lf 1974511) (lf 1974511))) (node (node (lf 12953329823) (lf 3342701) (lf 12953329823) (lf 12953329823)) (node (lf 12819325111) (lf 113260972589096) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 7822320307239519846454) (lf 2056403) (lf 2056403)) (node (lf 68727329300565) (lf 140748495519780) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 13221568645) (lf 1153060609606975724) (lf 1062939679261163556) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 16644595832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 7379454317788934766616) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 950367283044712462) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3375385) (lf 882806693846089776) (lf 1171471)) (node (lf 132504104607917) (lf 131952939393136) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 7822239229252087496734) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 17181597756) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261056275853262868) (lf 3375433) (lf 1071961172301299772) (lf 1261056275853262868)) (node (lf 16711688377) (lf 1008922877850550356) (lf 16711688377) (lf 16711688377)) (node (lf 1777863) (lf 8855392010868080934952) (lf 1777863) (lf 1777863)) (node (lf 62129722499121) (lf 1062927584633257998) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1400995) (lf 3375481) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 16912842876) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843421) (lf 7527136375461634375738) (lf 1843421) (lf 1843421)) (node (lf 16980549845) (lf 101167016443954) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355786375) (lf 140754267521214) (lf 7231889380094826070054) (lf 13355786375)) (node (lf 130304007577771) (lf 1008895936929988632) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 7822239225953552613400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 950352990869733412) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3309861) (lf 8707718983484380266544) (lf 3422724115)) (node (lf 12416606357) (lf 1135007172595253302) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192781) (lf 9150449838557864919070) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788191944845590604) (lf 666607515668217864) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 1071986461069115452) (lf 7969822190145161560200)) (node (lf 94905178115550791936065562) (lf 92369177608216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120967257) (lf 1008908582655885370) (lf 8120967257) (lf 8120967257)) (node (lf 132507191877809) (lf 747678906030800916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10846928731713944436742) (lf 3383707) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 9298113878533520130106) (lf 123709622460577) (lf 123709622460577)) (node (lf 16577781943) (lf 134151156957244) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110512261111943) (lf 141304224686273) (lf 1044926379994873894) (lf 110512261111943)) (node (lf 12819243151) (lf 918823944785068062) (lf 12819243151) (lf 12819243151)) (node (lf 12249052440094493458500) (lf 8855337958876459368472) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108807456308923179341512744) (lf 1044951123436044330) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220755) (lf 3326257) (lf 1153025970157371442) (lf 1220755)) (node (lf 34638307581975) (lf 900827140743299136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898670284) (lf 9298113863140357341214) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9298240007368016167116) (lf 6567788562548890320904) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1319061) (lf 3514795) (lf 1153055658179723332) (lf 1319061)) (node (lf 173731159212093) (lf 102265185058846) (lf 173731159212093) (lf 173731159212093)) (node (lf 778333) (lf 1135030262943416416) (lf 778333) (lf 778333)) (node (lf 9445818463007429755056) (lf 8707745989688981749780) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26940786663433) (lf 12214255651) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907571875973) (lf 131954818023496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 8265096213702441074752) (lf 1876163) (lf 1876163)) (node (lf 141303956185273) (lf 140753327358060) (lf 141303956185273) (lf 141303956185273)))))) (node (node (node (node (node (lf 90119) (lf 9445854497302812229816) (lf 6567788577942053109796) (lf 90119)) (node (lf 57727112224777) (lf 12483584058) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 123158993305676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 8855355999663247949896) (lf 1892515) (lf 1892515))) (node (node (lf 756688309476966532) (lf 9482761497348356702400) (lf 8560172046994641551398) (lf 756688309476966532)) (node (lf 16040419495) (lf 1008913529518686238) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323595) (lf 8855355973274968883224) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 116010826203184) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876933) (lf 3359031) (lf 107764488110140) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 954870336271843392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680003) (lf 9298275992726942973982) (lf 680003) (lf 680003)) (node (lf 9298240007367613317292) (lf 8560054936911655288840) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960965571011592206) (lf 3342691) (lf 9003074085033454960744) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 116558836432926) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 7527109351664846848054) (lf 680011) (lf 680011)) (node (lf 16443662515) (lf 8781713109969049321492) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 16846250171) (lf 801730897652367396) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 14227767363) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 136355548954736) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 9298240000213807661152) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3293449) (lf 7674701312056231444522) (lf 13624270987)) (node (lf 167130062790696) (lf 1134999476013858856) (lf 167130062790696) (lf 167130062790696)) (node (lf 61028197556239) (lf 8855193846986918133790) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063144) (lf 17181597880) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12282175639) (lf 3506497) (lf 1062977067757174888) (lf 12282175639)) (node (lf 12416639145) (lf 1117002671837872200) (lf 12416639145) (lf 12416639145)) (node (lf 729159) (lf 9150449844055423057960) (lf 729159) (lf 729159)) (node (lf 1958119) (lf 1153029265873731592) (lf 1958119) (lf 1958119))) (node (node (lf 12953329817) (lf 3342703) (lf 12953329817) (lf 12953329817)) (node (lf 12819325087) (lf 138549740404776) (lf 12819325087) (lf 12819325087)) (node (lf 1126020867216195738) (lf 8265060179407863906358) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 139104664576213) (lf 93469226270762) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221798021) (lf 17249034487) (lf 1153025969217847332) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 734173610880778264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 837764098891923480) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 116008409333780) (lf 7986815079) (lf 7986815079))) (node (node (lf 1216014782356905990) (lf 3522841) (lf 140749837828144) (lf 1216014782356905990)) (node (lf 11289920813158002606098) (lf 878304194132918326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1071971074416623758) (lf 7379535385880762466334) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943819) (lf 1062965523690389572) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3391821) (lf 1098986069003108412) (lf 101715094462601)) (node (lf 9150449853405433495704) (lf 1080987068958376032) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728663) (lf 9298275998224501112872) (lf 1728663) (lf 1728663)) (node (lf 13577312605488242360368) (lf 1153055654555844622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10773348921001831055364) (lf 3506553) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744801) (lf 113261912113206) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810637) (lf 7822320309438543102010) (lf 1810637) (lf 1810637)) (node (lf 8121147495) (lf 12349341756) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13356032135) (lf 17249050849) (lf 1153018272770555942) (lf 13356032135)) (node (lf 130304007577765) (lf 1135014318682636312) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181295691) (lf 7379535382582227583000) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642343) (lf 116009617293350) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3260711) (lf 1153051258790969392) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 900827140340645946) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573325) (lf 9150485867354883948574) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127639757) (lf 87970057519112) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302683) (lf 3490135) (lf 140753863868476) (lf 1302683)) (node (lf 138001260109995) (lf 109961363914776) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 1117002670294368328) (lf 15101272277) (lf 15101272277)) (node (lf 141303419347121) (lf 792714902304587796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15503532199) (lf 13087473688) (lf 15503532199) (lf 15503532199)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691488) (lf 9298239979323086733370) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 1693419988264583256) (lf 140750240350270) (lf 1693419988264583256) (lf 1693419988264583256))))) (node (node (node (node (lf 1204357) (lf 2056315) (lf 1153012775078117412) (lf 1204357)) (node (lf 92919941079177) (lf 12885450816) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912860231) (lf 116562057658446) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 9298239987019668127816) (lf 1990851) (lf 1990851))) (node (node (lf 900812294652502150) (lf 3252619) (lf 1153018273038991402) (lf 900812294652502150)) (node (lf 12819161231) (lf 1116999920575774750) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323589) (lf 9150539907251877609496) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 116010826219570) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1745045) (lf 3359035) (lf 130854232637500) (lf 1745045)) (node (lf 105015777091735) (lf 1080971125838446656) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 7822239234749645635624) (lf 1728659) (lf 1728659)) (node (lf 1648379043718709326) (lf 8560081958509419560968) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 86441664369572064459407374) (lf 3260777) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 138549069316126) (lf 12953575611) (lf 12953575611)) (node (lf 1007643) (lf 9150422830154240180278) (lf 1007643) (lf 1007643)) (node (lf 2007157) (lf 90170691387428) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 14020088513050675347548) (lf 101166076100644) (lf 4630585349)) (node (lf 128104984289417) (lf 15033983072) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 774706007527112728) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 116010825875464) (lf 16443580645) (lf 16443580645))) (node (node (lf 1679499) (lf 3293455) (lf 8707746001783609655338) (lf 1679499)) (node (lf 12953460909) (lf 107214867365946) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929432590) (lf 837764099294576670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 127557509644348) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282224791) (lf 3195205) (lf 140753327554668) (lf 12282224791)) (node (lf 106115288719513) (lf 954875282128011340) (lf 106115288719513) (lf 106115288719513)) (node (lf 974931) (lf 8265042157312772997160) (lf 974931) (lf 974931)) (node (lf 62129856946257) (lf 1153055654153191432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1008911880453079192) (lf 3482023) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564831) (lf 13423181896) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 9298113876334496874550) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028053) (lf 801737501433020464) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4764803079) (lf 17249001663) (lf 1153049058962374692) (lf 4764803079)) (node (lf 102815948431499) (lf 878301993096364056) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 1080958478770372632) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 1098994317488193556) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3473695) (lf 1044931877553012784) (lf 10671480967)) (node (lf 16308953267) (lf 918841538581725238) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 9150422816960100646942) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 1062977069569114216) (lf 1941613) (lf 1941613))) (node (node (lf 119309428072601) (lf 3359055) (lf 1071971067906097212) (lf 119309428072601)) (node (lf 67624193466427) (lf 1135030259721961539) (lf 67624193466427) (lf 67624193466427)) (node (lf 1108004269683425430) (lf 1008906383632629814) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 132507192107217) (lf 1098966279941685268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11342749829) (lf 3375485) (lf 11342749829) (lf 11342749829)) (node (lf 141300197630113) (lf 136351656640566) (lf 141300197630113) (lf 141300197630113)) (node (lf 778271) (lf 9298059835337991585850) (lf 778271) (lf 778271)) (node (lf 2040055) (lf 134152767930484) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9740061028098481635332) (lf 17249018049) (lf 101166210318374) (lf 9740061028098481635332)) (node (lf 11879669927) (lf 107213927727134) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 8855274908481676066840) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 950356289807319082) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1243006692703223812) (lf 3195179) (lf 1044932977064640562) (lf 1243006692703223812)) (node (lf 101167016476820) (lf 1008908582051905594) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556937) (lf 8855355976573503766558) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823917) (lf 6272631650169745866760) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671579283) (lf 3490139) (lf 8560226106682844512324) (lf 10671579283)) (node (lf 1126004372998013082) (lf 123155503644696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 1135019267827138636) (lf 15101272265) (lf 15101272265)) (node (lf 132506789224625) (lf 101165002358804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15503515783) (lf 11275624488) (lf 15503515783) (lf 15503515783)) (node (lf 46734412128261) (lf 131954281152576) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 9298059838636526469184) (lf 942181) (lf 942181)) (node (lf 141303956300009) (lf 1044949473497514064) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1204359) (lf 2072827) (lf 6567833613938326896676) (lf 1204359)) (node (lf 128104984289447) (lf 13423370312) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 138552290541646) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 9298113888429124780108) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3326211) (lf 1153019372550635562) (lf 5033287691)) (node (lf 855780697633505422) (lf 819747502097350696) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15906513101) (lf 9298167903037351002136) (lf 15906513101) (lf 15906513101)) (node (lf 136904835899593) (lf 1062965522482430002) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1677910023) (lf 3277117) (lf 1062953978012991550) (lf 1677910023)) (node (lf 135801968418983) (lf 1135014321366990912) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 7379535391378320605224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194343) (lf 140749837500424) (lf 16175194343) (lf 16175194343))) (node (node (lf 855771900802154638) (lf 3195245) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 7600923349557583544374) (lf 2056413) (lf 2056413)) (node (lf 68727597867109) (lf 1044925284241702948) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1122437) (lf 14020088509751603462204) (lf 140749837729828) (lf 1122437)) (node (lf 8560081976655523119240) (lf 16643981347) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527523827993837576) (lf 8855148807692109463576) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 950352989393338382) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758734469) (lf 3277077) (lf 7010564485504485965872) (lf 13758734469)) (node (lf 16174817457) (lf 116561320181844) (lf 16174817457) (lf 16174817457)) (node (lf 114912858300559) (lf 6863008537417445982238) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 130856044576828) (lf 7315742763) (lf 7315742763))) (node (node (lf 13745439023113) (lf 3342661) (lf 936853181466918972) (lf 13745439023113)) (node (lf 136901614297241) (lf 1117004870861127756) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 8265060171711282511912) (lf 974871) (lf 974871)) (node (lf 62129856716849) (lf 738668408241160206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 417827) (lf 3277173) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 15033794656) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305045) (lf 9298239977124063477814) (lf 15101305045) (lf 15101305045)) (node (lf 16712114389) (lf 1044931881311469616) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9597689991) (lf 16577847487) (lf 1153055656032239652) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 900827138058944536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 7084369463003828371480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 116011631378500) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3195173) (lf 140749300006960) (lf 927828394254614662)) (node (lf 133603213631667) (lf 1080963977066709046) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 7822284265248361283614) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 6493893499862860808200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 1071984262045827132) (lf 7969822190145161576596)) (node (lf 34638576115755) (lf 1135039060579942512) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 900822191598796858) (lf 8120901717) (lf 8120901717)) (node (lf 132507192074417) (lf 8707601874500905631764) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15369281669) (lf 3473789) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620231053472) (lf 112162668904506) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457348696) (lf 9298077849736501100602) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16577880247) (lf 127554087092284) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9740205152083657170948) (lf 141304224751857) (lf 855775192826740774) (lf 9740205152083657170948)) (node (lf 12819243175) (lf 864780749256523806) (lf 12819243175) (lf 12819243175)) (node (lf 59928551710789) (lf 9298023787849274884120) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 950363986388828202) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243039678253408260) (lf 3178801) (lf 7674701316454277955634) (lf 1243039678253408260)) (node (lf 134152767963284) (lf 1080971125435793466) (lf 134152767963284) (lf 134152767963284)) (node (lf 8855446076609906966728) (lf 8265096195010743402526) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104127590605) (lf 8781388844198808289288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627467) (lf 3440993) (lf 8781713136357328388164) (lf 12550627467)) (node (lf 173727132655674) (lf 92369580261406) (lf 173727132655674) (lf 173727132655674)) (node (lf 14564270233) (lf 1135023665873649748) (lf 14564270233) (lf 14564270233)) (node (lf 8892402629997261095088) (lf 1071938082557100052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786663461) (lf 1409187) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 113263120072776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 9150503900445091135552) (lf 1892581) (lf 1892581)) (node (lf 141303956283577) (lf 1099005863165591656) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1335435) (lf 2056435) (lf 7231916400593078714404) (lf 1335435)) (node (lf 101716705222821) (lf 13825065027) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 138552693194836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 8855446078252865290324) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3547567) (lf 882798990016872490) (lf 1400971)) (node (lf 1071961176731336846) (lf 918841537642201128) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1695823) (lf 7084306415907579953182) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 116012436881488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691241495) (lf 3375425) (lf 140750643200068) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 954873085252239432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 8855274917277769089064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194319) (lf 1062924286098374664) (lf 16175194319) (lf 16175194319))) (node (node (lf 15100813471) (lf 3162479) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309471) (lf 116559507521576) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 8265042165009354391606) (lf 1728667) (lf 1728667)) (node (lf 13724918087124272316500) (lf 792724804620124198) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1220741) (lf 1153060609606975708) (lf 1071946878650122276) (lf 1220741)) (node (lf 1400875) (lf 16912449571) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8264898033328603856920) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1098994317085540366) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 3408153) (lf 936849889374634032) (lf 43432789794827)) (node (lf 132504104607913) (lf 136350985904248) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532684431) (lf 8264961087021922041886) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 17180647484) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573011789929414664) (lf 3424585) (lf 140750239547452) (lf 10330573011789929414664)) (node (lf 12416524441) (lf 1080980471888609364) (lf 12416524441) (lf 12416524441)) (node (lf 2023641) (lf 9150593959243499175976) (lf 2023641) (lf 2023641)) (node (lf 62129454063665) (lf 1071934784022216718) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466531) (lf 3408249) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 102266795671606) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 7822284280641524072506) (lf 14832804045) (lf 14832804045)) (node (lf 16443547861) (lf 97867272781874) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134610055) (lf 140753999085758) (lf 8560054953404329705510) (lf 10134610055)) (node (lf 11611234469) (lf 1008913529116033048) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 8264961083723387158552) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 116009483075620) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3326245) (lf 8781587024572645507120) (lf 10134659219)) (node (lf 16443187379) (lf 1135007169977540662) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192777) (lf 9298023791147809767454) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314358860) (lf 8559955857719852957704) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1269787) (lf 3490133) (lf 1099008059235991612) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 11543969816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 1080966176693944378) (lf 6510288921) (lf 6510288921)) (node (lf 141303419347177) (lf 7231871355800711905300) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10847144904496058220550) (lf 1335363) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581699) (lf 131953878499386) (lf 581699) (lf 581699)) (node (lf 141302345441441) (lf 8855446063959214129210) (lf 141302345441441) (lf 141302345441441)) (node (lf 2039929) (lf 17181179964) (lf 2039929) (lf 2039929)))) (node (node (node (lf 92919001325701) (lf 141304224555201) (lf 1062940778772791334) (lf 92919001325701)) (node (lf 16040583345) (lf 918841536971112478) (lf 16040583345) (lf 16040583345)) (node (lf 12249124497688531386436) (lf 9150485864056349065240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751456828358694338600) (lf 1062965521945559082) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14295408787) (lf 3162419) (lf 8560226096787239862322) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 918839888039215168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1080987069898670280) (lf 8855446048566051340318) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9298240007368016167084) (lf 747672308961034248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1810593) (lf 3539297) (lf 8707908152260916215888) (lf 1810593)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 1117024660526923888) (lf 761939) (lf 761939)) (node (lf 1990771) (lf 8781532965983954173972) (lf 1990771) (lf 1990771))) (node (node (lf 57727649128487) (lf 12215148598) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 136352864600136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 9150539929242110165056) (lf 1876131) (lf 1876131)) (node (lf 141303956054201) (lf 140753461575790) (lf 141303956054201) (lf 141303956054201)))))))
set_option maxRecDepth 524288 in
private def p38583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c93b53058e361302981c39b0326169442d53018736465295ed2bd11914bfe410881f0c294886286922091a3234495883b8a5fb208c1d38860a5f714242df8520a5f31b5c97bc46109014bd62848520a5e70fdc28e52f1823e256a977c5af0b96247c4b989cf0772176439e8834a5db18b437f52eb92f625f449383bca5d303a409e52e78a121472972c97d12f54b8e2e4883aa5c3041429052df8656201a96ec15d02794b6e08a895aa5b30ebc96bc71d10bd024620c854e811f023c0058090a5130ebc42d46918d224a22406c6550c5a203296ac52b0bad4b4e39187270c294b463d287b50c294b3e38e8858a59b0b2c1b452cb82e60652964c81506ea20ca963c5c910814b16165836ca5872164960c7150e2e185295fc57902ad4af64ee897287270e4c0978192a57715e43d652b9835216f40c148bf8ab2141445f490d9256243295bd197256b0edc959c97b256325f449352af8aea1a7440552ad82424aae0928026910715c444152a98b8a1bc442052a781d2060a952c10303054a8e0828182a543095430a529f810e116294ec1ed0645220e0d58882a537157c2eb529993ba247c1db4101820203e40135297882a116a94ac9d313a1256e2e7838302ca0622441c5bd1106179a4acc9c312b522fe28c813d12b2274c45f5293874a216a948c8230f9e21bc1c7885aa50715c4941528f8246055a946c65510b14a2e41985d723a347444e852898f9e1a1430a88210e2a21623d6c12702ad1e8e3d187ad0c294a1e4be88d0a50b0dfc0c452838b7621e42f352818fce49fe4bd897d138d49f61db927b9192277448f5279824e1f6c18e5277824646820e3c035038d49d62b485c30a3d49ce2df83f70a3d49c62b28140a4df01c4470c8e113962282330c6610cbe153a936c82324d71f6c42d4067837619840335269938e499e4be88c4a4cb23fc46a52638c5a1a9a930c5eb0bda1c2a92fc62f0d4d49763168700a4b71b0c04f826304ad02a605485a6a4b315d42a752078d7e123218bc1bf0f120c5c90381f2a4af1ae492945dd8a7a14fc2ee4917934a245a92ac817107d494e04a8244a4a3193c385524f916e269446d524d8fa615d43518808a497172441f524991da235249ac9711269126e90d88d4839306c40e4448d891a126c2d352478916169a36ec6b70db9491612d8256a47f1cb491f483d8e5a20f2921c419004d49061ee851307e523660d88095048223c44dd88d90391481e00b82d88553235c90382a8a47f1ac436c523d8ad2153a406c74b0d51019e03381f2900b201429f880ca47723ec4c6c9bb131905de0bb8175004d48e64ee89bca46f23c444791f091132224004523582ea0db2445c88b001148ce32287350cf526d64da9231937626624d9c9b3139a262a917d2130e0910261f18499081148b61ee86270a260fd2915c8b111ff272c47f522987660d341bb48c78282227e44f88c693731e8407a88951371489e48189bb11e120f635886450db217d44ca89cb13011fee41e859710891fbe32d81f30d4e019403387fb0fde153a912c0630a9d488e1f18408a443207c3c6521f8caa1aa290ec933136f26944db4997932e481e4e688f8933b06e490348999132267290dc9cb11c1486632a87f50d4d23964ca86da911f223c47249878bea22644c352178d6e090a90ac6fd24271afc36085a6a42323844e588f683e3185401381f10c2a009c3ee920f82620c82906c8f7055523be4e688eea417037416248b987c6011c31f8404912b225445c5209837218cc903c04103b123b64e588ec9203238c4e68900a40b15a4901c5c30a4148064dd8930a3ff06e4023863f03b147f64cc91fb937623628fcc625006207228fbc6cb0156095a8fac6db23e723b44e589948e0f16dc2b385e48e071c0c2fc8706a3e306d402881dea3df277446451eda3de47b426d84cd182547be8f68bfd09a22fda8bfc4db0ce645fa8f6cc03181213545fa4d67809a192c0ef4d099a1219dc6b34d3d9a8a350c3cc8d3ca3d7074c08582f6a3d302ac2d351e78f0e18bc3e051e583560ce41ec51e3814e169a8f0c3bb113b27044e189228bbb177c2ee88590b421302357c6af1942339c33a8ce4913727144e3889b113a250446284390a6a04fa8efc9c51a0b26bc4a046af8d5e32a43398ca68d5f19dc33c8d048d5b1abc2fb86aca3bb14242b3854e9deb07fc0fb8ef48323059c0c851dba3b61cfc39e9126a3b7430439c90c2a3b30dc4363c827104a185222ed1ab033205c60b8802688af117429e84568d8b1b1c36285a6a3af15dc0ac51d582d205ac01351d392ea1a0e4e989588d031a0c2f58680a3a3274c4ba51cf88c211f28e6c46f099108e60dc81bb0471472e2a788470b4d472619f810902b1471e20a846b09ca130a8e2c81d238709241b751c189d246fe20a84c6a37b105427484c2a377208c42e51b989de46de2dc85e2a36b207442151b38fb6208c43091b1851a0dba1b5c14102bb23244ee88bc82a705742a0815286d30dac2d28368a35f1adc36c51ad8c8a1ae438651ab825205bc0cc51a98c5e1a928d3c6e7234b1bdc30a51a38dd21be430a51a182e6064a8cfc5490a7e021422c519d8aca1f9a8cdc19b2329464e1c29192a3331ccc3979154a32f172c2a985ab0bad46560b38192a327047c0c451918abe174a04ec09d0142169a8c7c1b1038d) (ReplayFast.packedGroup 6 0x46728c9c5cf23254f862bc93e0a767205c9d9537783524dda980c19d26014aee19b92baa4eb142493a43178cbe0c5a916c0332459495e0da9256a49b0cd4926440187c61002203c3e3080d1e36286878c81cf143c07341d9837207620f9c1bb03e5149628485248a3f142428f45238a12148a238c3e708e1100e1f18402880b0f8c202441f87ca107a12bc1bd04ad0b660df82d8a46315bc91853a3873e4e8a1c9c19d07254eae40b93aaa71b0e549c652218faa488292dc1bd24b547de0de91f6a37315bc8dc5437804e04040908154a86b04bc1d481988a4315ac29054338e0650c636b912e8a43170c284810f0a4150be36b8fcca85b061c2c684aaa857118423d45218f6e1482a14c1192323157c2e5814126324642a13c55f232e5096463897ea8471a7440153af8b921ec440b8863107d21de43b85c90f624ebc41f884527f5508601b8086a83f18bc3e0941d8c061a9aa0dc119060d4a363ec928ca8331ee43d392c0a82f21143708840827319e409c537f8b861424087937e8dc31b849aa48458dd61eec4225415882a153aa09c1fd20dd50463e7851ca81f2444465540d87d21152a05c4430a9d4a6e2898e8ca46316e427785e4926348c4498529393b225364be894c92f7257c4ec49418e121d02462c6330d51230e3e7886b0a392306403880b0f4a1a4228ec823252510de2e5929b12f625dc4be89c3138e23049f641398a1201b42b281390a6e14cc0a088c3118a26bc4be8941138e10dc3f683e90f1e14729f6c56500da19e49f645d78b96175a4e8c55d13a150263e487e6827314242b28679280e1fac29a89c5138e26bc4be8941118a10dc09c83e901d2147aa03c56500da19e40a092690fd550162dc84e7093927464e88832a70f0ca49c354038b9e04540c45401913a0ed2464c67511914ffe07492f4a7fb14ac46452398cf21faa4a7d239129d4fee40d88190c294fe62cc85a5108524fe4e1893ea7ef4c6409c53f58ac605029f9c8c11386248c1db53f193ee27ec30a53b78b764eda9f7c06d175d4fb69eb8140a7d7219440b92cea7d3205c1d793b2a7cf16ec43d85e6a7b71c749ed49039376240a9f2d27f0fd54b7e3e987b125bd4f8e033854ea7c31f4c19b880aa7bf0eac43053dd8f921faa970c56d25c149ae1d6926aa7b70ebc42e53d9875e064a28bc5050a2d068e2dd85730346179a9b8c5cf26e123262e783bb123e248c4ee89c3119227040c493d78a6e1faa9eac6bd26a9359633a86791ac94f4e1f59174a7a3103421c49ab8e9227044e189aaa79f23244ee89bd0fd54f3615283baa797218c9e4c7cf100d224e004897111254eb61d093aca78b20749e2531b8b9e4c6a970c7bd25c14f1e08a813ca50b173c3e18537250a0c729e2c3a527654b161ce92c4a78714140748518a783105498253bf8a9605524afc97d12bd4ef63568ff8a77727744a753b9903a1ec441f4143854a2ee209cc1430a5604e29dbc87b26914bce28492f2a4e7142493953b592520ef29d9c86527631c7442e49ad935e26b29d7c7d10d0a200a9d6c2cb24f14eae43193a98f9e216a970c5090b824b829d3c119060a08040a0527d8b9e49f293cc32924f127463f3831b8636274293dc383022a0edc93d895aa74b4a54490536b8aca4daa988d36d0fcd04460889310a74704bc9d0c17303314e7e3398438a73b1704421526d8fb649b29cdc46b0b4d49b61d0926d2733208c9c8d39110c14e5e1f4840d0ce610ca9cac2f706120bd29c9c45f0b4d4e4638e8886a71f05b4962431b93a626fa18cc3190a9a0c6a9c6c7db27094e1e0829386a71705b4165938990460db2962c81d25894e1e093856d02ad4e164349340a707165c2cc836ca70314143cc8518a6ff1ef4290537d86ea0eda9bdc8670bd14de61d0926ca6ef15cc990537581d24dce0b68182a643049c1949320a6e3062493d83baa6df1cb4417536d8d0626fa945c5cb0aba16bc94552058a1248129b5c13d24d246729b4c39907a14d9e2de930110ea15042f353658f321f9a488c9d312214d8e28283eb0a29241e4ee8906a6c326fc3f352a38b864a8a9afc72326a94d761cc8fe6a6b70bac0c153598a824c029abc16d268525864ee89610a714d563ea87d90c294d460ce9350a6a71af431a8700a6a34c041cd854d10b54a661c2929925e14d3e8ff82f6a4ab172492a52038a12480a9a6c509020a15b4290534b8f1e1f9a9a4c4f50ade178a94cc8c906ea4a629a3c573266924ae0b692a4925324ac49452b192f60dd4958534582064d0e2e4818292a726bc4a95341902e216a99fc7bd0b8220fa99ec33b02a54cee19d83d8a67321fc99953378ce61b5c8aa533590ce4cce2dd85e6a6631584997c6730fd54cb602e808aa543067c993439382ce0e4a2e9c55b09be174a16bc6c7073a0db41b782d725414cae32d86a8a65302740135327825e0ea48ca53258192009a991c39107a94c860818156a63f16e427985e2a63b15348d0c38d23414b5648f892713ba25f4464897b25aa062298dd29b022a25fc0c488d39256234a484c9c312114c664bb93179386230298ac6d723194c4e2de92f4a62303fc013530d8b924c3293ed27d03114ac695883b6a61f274c4e88834a61b207441f530b923e249c4ee897d119225ec0c485850bad4c264ee89070605466e09183a323354c1e1d191a0a4ef)) (q (ReplayFast.packedGroup 6 0x19be8cb8979135a0e1c1bb8915122648044b683f10bd617b436a866f0e861d2426b87128017080c0fe8209206e41d489481d90cb6002c0f947ef828201ac09e80e90f1e1fbc351924d100a20241e787c305e608ec16181db060a2ea23f7c78f0fde1f4c404869720e142f60ce8b78a0e31e3c074899d05ed1fbe5c8878f20e204f407485130fde4d3c88f47ef879e1fba838c11917511fbe3c7813d028203a428982f723fe42f474e81fd041241c488e86970fdd5486a908c4b0abe35caa90c5590aa63132a8fcbb52a3e2edc8cb897712e20c9419c8b910cea1fb49ee87991aa9547e19e8bbaaa3b0724a8dc93711bd546634f8804aa2f1c943908614aa2b18dc2025513939e20baa31c51528c61212a88c5b1239e518c28a550f902a259aa86c939138d542e31d8400aa1321b49e4550791a62722a82c9c72a074b942eb5501867e054aa7fc125011553f6021851ea9f7208c43054f9882a1302a7bc079024a0552a7ac58b090153ce4b8893f285952a636b94a908f53f2e4ec92e50bb11bae1f58fca8dc31bac37054f188c2259aa77c53f0a9a0552a76c043080553ae2a68156a9d318ec20354e7881a4912a30c5ab0aa613641f59460a8cb519428c54e58332538e06480cf004d53862e394dfa3aa060aa6ec57906865362472c5f511c9536e43587cf101553663e788c0a9af4af42ea54d590c6205ca69c7cf10b1534634c8614a99f18fc91154cd85de479c17b54cb92a625e2a64c4cf2489531e0219222a97b040ca5e54c5870e0594a1e54c3824a50daa60c41509f91e8e39387230f4552fe35e8700a97b0d0c0a954bb931252e64b6870aa96f1524264548b902e2194a45448b8a12169c28f804309165242a5ad3110a3152ce0218404a96325ec41754af8a9a064aa3ec4eb28f952b627a85bd0ade1792a55c4812953162c41754a7807a0222a52c7db075a21829a5d34b25e94a2640b9288a93b05b440e949ca947015c04454a1875e527e411885aa93b210441f85a70c6a1b0438053c38f1e4f0aa4dc5370fcd5266193920ea92f1bc495488450b4212740218406a92b0ea490754938fae0b3c3c65491813a02eaa47c56726fd5236433881729171f6c1d5885aa58b05b49624d678ace359a934d47524d24f72a44c0390111521e31791a928af180c3e0412b8256515aa42c8cd12a22742a41d47524d250e2a06c5590a0a04542e787c9287226f44df89610d06102ca068514a9031b5441753ff8f1e4ffa25ec6c5097a11c2a3fc78f25c551f620a84c2a8f715a49bf5479815e009aa3bc3eb28d551d608c8140a8e718d437f49d38262274aa38c5711102178aa37c043244618dc31d8842a8db1e3c421546b8b561e648cb91d3a3a61452a34c71b0989519e8f7818ca8cb1a0c4ba85d691fb23f4153546392962572a30c5170d0625d42ea545f821e1f02a2ec129004d516e1d793aaa8b3157c2ed5457859a039aa2ac63b0809226e44d87eaa6c34db428a44af817a103425748bf8ab21e642d98519117e1a0c29b9360a8a716f42f254518f92156428287990b6650e44de89bf12c21a0c211851485530aa48c7544f88c212aa9a1c1672685513630f918ea89704a407351f9a3f214921aac35512cd512640b885ca88f224c4b55445884e2582a21c6310809483e0f1832083d307a4907542da85a1f8a985c971261650641f4878f0a49222644488b0a8831e64a1c48fd930e23f2a1fd27f0bb550b62998432a83319cc3f653c1a3de25cc2ed530b927e25c433984330a661faa96ac81710b1494ea0c8858a48b1184254523f8cca08f290bc2cb0631482e3188400a3f322e417b488b805603ac038888b1145472601c803d0a3d46ce0988ef580ba153a6b3c5b70bc527763c786cf105d274e0958026918321ac46049d18b9a50b23f7c1bb0fdd27362d789d09397172c98549c38b964b5244dc56311351a46435869093830e748d949bb89d64f020e3c62b038d26be30c923e934f06f492249a58366494a4cfc1fd1de9264e0db920a930b08046b34983836a485a4c0c1b123f125f62b691c88317173c0c541dd836607722edc5cb0bb50b1e0db82c6859306dc16442c5836e0b120efc1b303bd07860d981e0848b06d41224241836a0902121c1b50485091e0da824687e30f741f843f387ba0fca1fac3dd07e907160d881c48957173425545198a0a146228ac5050a2917662e585d8831f173c0c741878b9e061a0c6c5cf031912c62e684b0895f173425744a98b9a12a2256c5cd0959070e0d881c28b2325f42c8493992fa24e2446c9bb111922d64dd88b4914b26ec4524969939a25a2445c9cd111524be4e6892e9167273445948d7939a235a4a5c9af129524ee4e1893a92e3270c4e0496593a625924a3c9d3128d259e4ee8966921f2774487491d923a269a4b7c91d132524de48e8936882725c4209495592e22552457c971115d229e4b888a69237269448d48b7934a22da2fac9cb0be922264e5888892db272c4cf48a9939622a22fac9810be925ae4c285f492d3260c2fa459192de16424b3c96b0b2125964b685908a73259429c496392d214e249dc9630a7124e64b38538882724ec20948979272104a004c897001122464488008911b223400445d38b96174aa1ec11f0313173c0c445d58b961752979c5690b7e4bcaa1dc1670336048c0c954398f92) (q (ReplayFast.packedGroup 6 0x116aae5c0e7004d5726439839b07ad571e01f94fca4a7205c3709252ab8b12ac4a9853882e356940cb8195025a05c2ae1d35510bd57062e191952b4a059c2a0812d032a147c04d8043004d56fe40a8832a6bf4bfc209c85b26be2172027c58708c2118c4b0896b009e104aadec481090a118c49683f2ab77157c2eb55b98cfa56de4b788deab6b059cad9c5c7030556c646594c4a87b15042a584588fdf1fbca1e55af8936077aad6c28d033156aea078358a8cb16aca3255a9833a4d0aad3d51b07e1512e0ed830682df05bca2551a182524682ad2c1292329568e0b38182a34b1af48d255a18b8a1bec420559f8cfa01c4acec8a71321566e25d84fcab33133c23084acab2f1bcc420559584920da2ac9c5a110b95176096945cab23155c2b08c78ab1f0ae4381550daa1a1faaa57c5990b2e0e6ca57839b10b54c463cc9310ab1b1c743ba555b8b72556a4a0c6cf1281562e36b8815106956260358454a6234c4428a558782d211c42d354638b620faca3145918b222762ac2c39907ad560e0b2838725bb047c96e943cab031f24aaf557f84ae0a34abec82110c155e62ae9578aaf7045496e9402aaf3155c2b28c8aaaef16c428c4e218cb2195c2a74c8f991e157c7105575928e1202aa1c62f2a8555ce0da81c6aae31bc437980baaadf046409e556d8b6252d2ab5c7e72ad349fc2ea55678aca25c498b87eb0a6e04f2ab2c3eb2a21090604a8240aac713b42f4556184920dc2aafc5570f3216cca5a555d82324daaaadc4f30bd155662b785e6aaaf23bc47c5555870a047c4e583b6aaa705b49c45207a40e175aaa8c3fb021a49d2a19d43308a5553e44c86daaa9b23b4122554ba57a2302aa4c5c50de212729f7d3ef1721551e2ba869d08a5551694a8832801324dc004407d80fa009aaa1c62d0ff5550606a84c8925b17d4496553f848a0d72005cbad0356002aa9ec7690bc520163ed92d687170e3c9d8400b80162eb4402838aaa771e3c4b89438aa4b016ca10480587322012961c6e12585201640b8869100a2172a19c03d2445313692a85c910d2205c420863502da0e3c8dd836f270a1af40de854526aa30be1f385a6956b18f43e0438b87162eb40058ab5175a1f6c1ca8bb910e64b5a55ac19d156a312c6268c4f185e3114439919712e647bca629433188d2ad65db8ab51769548e4399433871e4abe38e91ba9893510493f919687172eb4005838b072a1f3c437885f100b1c745dc438b975a5484005838b217a2ed44028bac918316ac2ea48058a0a173c94887cf176e2ef44fb89fb17522ebc5dc8bab0b5620540b294c5119647bc4b2897308be175426584d3067a2ecc460871b0a7a13023f7d2bd232d0e2e43787cf17720cf4957400b975a06ac5db952500162eb49c695210fde292c5268c491896311426f85ab033a1754617897323de5314623838b27a91fbe4028bb5232e25cca9191ef28661fba402c39927551a6634c8804aa4b54945db55298f32520aa92cbad001654a42bd95250a8214fc198886f072a217c190827b07a554965d6800b2a5254942bd553987321ca442f5537a3de5312a9ac80b10b6217c3da95338caa4bfaa98c54d033154a6a948bb52a42002c8cb897712e22ef45d78799283154a60059528aa5f07ac013552d90b6217c88e880b1042207ca95c6550c5e1852a94cbad2a522eec1ca87db0e5621bc198880b100e217c32a862f0cde1aa2a94cbad177654969489524aa4f4bfc42c5525976a42f45d48bab232e547e1c3816512e647bca1e400b975a002ca8f853f07324e12a91c97712e249543c794391751547e5db8bad2a42547c0058b5f175a15d42a0853f2a4a0e541908bb5232e25dc4b88bbb177a1e64a915525976a15d455ad19712ee25c45de8ba928822eea005c00b156a2eb2a91d03703c62e429e4c1e30469020e03e8083004d2ade347869b0c292ad655a8abb1572548a55acab514962934a914ab5a69e4f2455b8ab52a454f2692a938d232e25dc4b893c8aa470e649ea5433a71a2b0455f8d5327aa0dfc1c7943d02ca35829ead255102e21a42e488410c6a4e149ea885ca7932ea43d8943917754d3e3c7925590d24952942c6bd0c29481e93f9438a23f0e6442d400b80162ed288ec86f2791002e0058bbca0eb1ca414f507192d624d41f850378cea1fb23f7c19d19691d2612a836e8e2725dc98b8973120e046409e814101d201ac179823b0586076c182400b975a5484a8f800b16bd19be15983d2878b48041f8400b975a42f45db919712ee4c5c4b88975252a25cc8f785b3022a0504035800b17761e64a3594410fda1f9c1f48ba90cca19d43e184591722152c1f28417078a0acc89a8665218e08f439d82e3105e163c94243c58cca08e41e783c7047a0c740e882e3059e185497f90c510c21cec35e912c8017465c4bb9317175a42f408a814100d625d43418973120e16cc39587ef0a2a0fa400586a308b21524437880a801716cc8cb89750d0614541f48bad12f226b4395800b0fa621bc89a880b0f4a1ed4332868b0cde0f14381912f0dab1b5c5d843c5878a0a8c75389f713f6185436a84cb0e8e1c2442f46d588da171c24e8179240d19be1c883d280172e442d9919712ea1a0c28a8977262e2eb485e8115027a03b40a084210e5621bc89a87b50016431c1e2911922262ea433784732865) (ReplayFast.packedGroup 6 0x21a499f4a9b902e21a452593d5270a17f442e86fb153631348434a9b8df62a6a555c9ad12f12a6e52593d5270a00943ea938d1536313416c4a9b94964f54002886906d22abc84b90f5069a43f254bc1ab2671292e434881710ba292c38e8a9a9497292c0de81b90022007c0dd85ff270a1514434881710ba2aac9c287d910d24eac15c82bd2c0a2a5a555c3d704da1bec20485c12bfd2a6e5558abd27562afc00293850fb221a4b028b910cea3bea525c1bd03724e143ec8869102e21749d58a4b153642a4b0288410eae1704136900295372a6c555c1bf000a21a487e81bd037e0da4556938d155621a41c38a6d056657c2525c1bd037e0da40028a972c1a2a6c52590ef21f2424c1a68aac953721a4b0b4a4b8c1a17fc40b886914961c049634a4b952e4e142a4853f102e21a49d5938d0b8a20fc3c78abf15562af43398ab1237211648cf8ab900d6292c2ae9482952f001477d81bd037e0da440b8869271a342c6ac8a9715364d44b008a689ab306e40dd81bf040a07fc8034d0b800a06f40df836903723bf46ac9017204e342c1578aac9dfb06f40df8369000a2a6c5c890051dfa0abc85a5005837e001443490fc9dfb06f40df834d055e42226accefb002206ec0df801903f63564043833b20d13bee0de81bf06d206e40dd902d20da43bc87c9093069a2ab454d81f7055e42e2776c6370c761fea6b2cd65040a07fc1048eec9acb359410381fb1df535968028ef08def171437b88409a132e446b28d091afd35666ac820703f63bf26acd06d03f23c4a071c0e305b1342e814834d202519be0fd81c4800b21a440b885d0cde4cfc002900304ea342c161881710d2217400290470d7a4cfc801827506d21d449c287d90faa1f0c9d590ad1ac235646ad8d5f0e0216c43dd8639107e0bc42dd83391aba4f945c84d0b84f6342a7c8c55d09ba55aa685d07720b60d2c82c466f90d2205c00282c3270a21749c68f910cde21043fd93830f76421c39182fb2c162b1456393548cdf4e143ec8869102e21749d58d0b21520ce43374d0b90d2205c42e86bd1f220bec00282c3270a1f643ea938d1a160ce4b0683d320fa09d41b487012c162b1456391a49a174e140028869102e21747c882fb05864eac9c6904504ea0da468590a11a91342e17d960b1a162b145638d8f0dc219d46c6504590d2001440b933f20053e467c89045208d42a63a59262a08b21a440b885d267e001441483b1200609d48b495430c7218dc82290a8a2d34e14434881710ba1af41618369000a1f643ea93ab0ea21c0485690a10566498a856caad155e4692843c1bd0d92583c12b504790d240c640b92c6a0070ec41eb83d30676002a7c8c869102e4b1c40b886910ba001480186bd270a0acc8238b9103f640c41e48f90a0fb07443dd82f0a0bf2d243398b20a0bb125c27e43798cca006c00983e306f1407600c801b26a9400e9c2800510d20f4c19c83b1102e0f5c19d901d10ba1af480190478c7257ec0ec5003a0062e4280ec8410b82002a80ac63903b1400e0fd81ff20392a6600d837995462a94339929f1539001640b88690b922104131938d270a1f543ec8869102e172442096172c324eac3799263107e584437c86fb0f7a217435e95fb244620a41d8800506f2417c82d90592006585482e437985860da44208379215a0becb0d834b202a07ec54b8a9923450de6161836921524284b0e400585860da49c693850faa1f6443488170b922104b0b961927561bcc931883f2c221be437d87bd10ba1af4afd922310520ec41bc961f000a41168b49044800b20a483e8351000a411cb0d507dac3e44fa1bcd07d06f141de1a8835720ed41f6842900f000b187c0024379a10e41f41bc900ca2d344e48b483798c5600161a88379000a245448991fb11da07240018246ac3f0d5cb0ec2fb2c372b1456391a2ac3306ec0f9801b234500162f985ed06a20de448a91fb1206072400282c8ac2f0ce415c83d2ac2b0d2c1bc861f006a584e48a91fb0391584613382e907a52cee59d96111646137458c561189be136459a4b3b968e2c8426a8b3aac1f00849aa560d90d20afc19c83d2ac170d5c1a590a4a143582c1ab834b2141582e89c8351215158260d08192aa97154caa555ff82f257fc14b560789ce178a0d6c1ad26715816aa186a6a76321a440b93b0ac0755a43f55047a08e0bec8075005840240129f2c55d0cea4f942eb5601870e43f2affc4bd0b4d57f6011802526a957ee008801326a957e62db85670bcd57de5b884dd16d157d6229823108a957ce2ae85d6a4a7494c42055f1833a0f5aaf7c53f25b157b642e885f0fb24bfaaf5c5ad0ba903462d684dd0ba9032e06880cb004d57a627c95e78efa12ec3ba55e58b864b9a444c02b280606342c4816302c2012c49d80f507be2222af1d3550c2a1c9c42c55e19082494c41f53ff92e24c5c9ff543f8aba137ca1f932e860b06cc0db8304aaeb55d44ba55df8b864dcaaeec5af0ba9576e45b80f4ab83159409e53ff8aca50e49ff813caabb1f24aae5325ab4a57048ca8167032a043409693248b33165c2cc836ea6971f242b294c502ca233496e897101d24d2aaecc24904d9575e38e885f10ba14fc3ec85970a3e4bd431d92feabab13fc93984fcaba711bc01355d1898e13142a585a3033149ce2b49272ab9f1b0423855cd8ad2)))) (q (q (ReplayFast.packedGroup 6 0x15b4b40863b29fa1012b4ac16b02d2040c19f8153006e5a529ccc3a527321472b4fc169037e0b6430791d49c7338e42a7569d8aee292c082844702a91f9626e84d1182101de28285b112c901d603a800100ed14a63f285290fd95a662d885572d315a6e3e492a6ad3319cc1f59361a6c21fb2b4bc1652a1d417e2ab905ea41f0eac3ed81270666483ab4ac0bb03965a4e17b82ef0f0e0b62b48c0cd23995a3e1528b90ad1b29c45398026ad17173c5df8bc7179a2f44b2c881502ca11842c8568987060e145df5687824a01ec0aa568584a6092405d5683810a5402b40c105240559fe081833f02ad59f6999853f251159ee2e1816d2cf3043c0c156778e3e46fab38d357007e59c2953d2a72abd59d62b784e90bc959ce2da83eb262159c640e91c506de094c05d566f8f1e58ee2de963a92f716d43cc83eb259225ec28a51dfa5ea4d9c3c783e90fda477c219563b8ace043c97a558b825a037c013413f82321f242b28971262e2424b03813f060e199403581db039608da61ec6750ce630f287ec20521f940a60ff9028a3b71f249f24a9ba3b62a6aabfc5b52b150296052957ea9071594a4154778ab651da81bc565206d4cbe2ad932ea4d3159493454198ab65062b04c3392c7507be0dd81eea43318bc90c466f8c3e19ba647d579191d51ae2a9946aac0f15949ee54758aca51d244bc3df112d549610a9524a153195485455918b72581aa84c1232c1153462b29590a7170e849c541c78ae254220d8c1b1038d4d9e2b394d0a08f06a482341ad8ae606b20d2c1a526cd4cfe40e933eacdb0b4c91055d3898e131420e95d2acd7059c0cd8182acd321cc1e956678fb21f5497f92c110b948f6284923caccb134c20684a8acc747bc2e7881512b605942988966897b169c05384bca51f066c947566185ee0bbc3c387c0acbf0f8c2e1965d821e147ab2dc50b07ca15e43e7854eacb30dd4ac54fb19f920ecc7d8565787320012b2ac55f0ab22cf2b29c5b529554e260b6838f2711594655d80b91665593e08192ba9497170c525540587c60f9ca02564d8ace16dc973564b8f32462a180c3450f9e21bc18054b187c6292a82fc7992961403611081d89f2316940c14f0f94ca19cc52b4f018b5a3e426b2d05f168d267e6b28f0f133e40341018f00ac930f8c1f2857708b10d8e1b185a6ac8f142c1f2963f8fb658fa596c5c907ce142c0b6881d0b4d2c6e26595472a922cb426784d916352cb659684d3163155261f183e72a91292e2b68a4aac8b205c1f3850b0b92059c2d356438b5a133c230957511814c164a58978a0cb0f9c1f293049e1f3594787902103f24192aa3c3e307ca551a111c223241159062bc850b07ca1f4cb1fc1270a9d552eaa58188ac7b04bc190563b83960ae411e53cb8f6215e41a193caac730e5416c563796020fac58349a7813e269ab1ac86b29a554d680986fd0d7e2162a58c5b329621462a68c5b70a3d1a3634694d0906f15c443687cf2a6a5422418c8310b0620da823c5bd208d4d2e1c3934aac67160c2c7931a81c7038c17856318c5e1fd4355562f802a02ea204c0430c6e1022b16c1bf037a0dc2b15c6cd0c2926160d98984ac53037401587811371589e225849ca4cb4994164562580b6021aadbd5b70cf5588e4e583baac4306f412b860b004d40560209014ac3f493c07752eba5d6465ab0ec1652805586e319822900760762aa6c21d2a99586633d95b7231d585e386896d1311585645388dcac2308bcb07c76f058158363b182c0a707128c609424b849a092c0f7938303e5582e32e81f2ac0b1d7c9315601889e022a0f7c60503de009aaffc65b03e557ee02d8057053557c605995dd815a009aa97c24b2a5d492692b9249039156e691382c6aa9b196caa1c05b03e5535e35b8244a8c749940e451f3a3e6495a9eac6b92a994f2616d836ca7631ac436d5385894646b21aac7f50f810d4e1a98354a707006c30a5351809a425a963c8d7253f23e41555211812a09128d2c4310cf9467e35c8244a2d31cac15550fd8c3e1cd432295b9038943e639a90ef8c8a19f285fc737055542d60289096a15b01440ef50a1911e077a84bc64f03bd424e04a902aa113026c06b5087864e4f2283ec0510c96077a813c051204d41de2ec85db0b02149c25548c18aa62302836c5ad29ad41ae03888a511f541a64b788eaa0b7015c06b5059973a133c5cd50478ae6179a180c57910150bfe180853705fd146e178851b05dd4116016918ea05b111c45c502b8d720aacaab8244a05301443259027855648440ef50178bd617c436d4b31881a134c2554b2f96622cbc01350138d7a1bf2803c56b0b821ebc9735005889618c401e8406a00706a4a564efd8aaa518a77dc62d0c6a200a6acc55b09a61752070c0e10146009a697c55b2bb9342e2ad85da907b186441e4abf8a4e14d42ea92bd03111fa63e486790fd12af62b0867329e52ac601e86310896101254dd123217e1cec8904a998cea19cc697400590d240c42e48004952f0b6417a4a4b820a147a002c0051536292c9ea88170c1617f4434885d06760f4c3a882af0e01001654d881710d220fc52593d5270a009400287d90faa152429f93ab271a313416c8a972762217430585fd00361c04b08961703e642a41f180130036021c22c85010e5247b4835902b21fe07ec54c4aaf902e) (ReplayFast.packedGroup 6 0x175c4b991ef18c2324c5bd8bd116c22efc707d61d06fe0012706c87314e229cc66288458b92495440b88450f524b0c4204c9398c231345e84c618b5a15742eb897712e24d9256ccb7b2e062efa28ccc610a322fbc530c123260114666308bef0a3229846498e0d0aca2b6407483931b621f24087970d1c3e389c2d8934f29692b661c98db10f9206740b393431c4e59cc7078e1e94c3298456c95dc94c32b640ce816714c2060a707c5c303052b6656c80e928c22ff256cc55d0b5a06749a18ad923a636863cc8c2895b30e4c0ce934315b2383c6248c7c95b314442ae85ad1b421e646db45198a32324c56c8e1f168b043c2e1819d2b452b665a28b47033a2b6408583972ab92b661c98db10f9216c42b28b45168e06740b384732686060c713859726220fa40ce816707364c04ad281950a82152c2a6812d01362184013959b15b11466ac585192bbb043c60d4519ab1614643c792051835562e28c87990f1e4954614555d82ce562c8ca45198a322984aae558b832a026cac5555d872606740b3818301d2043c646955d1b5929862e18c1a8a3315742d68a612b5203a428c8683137e5774a1c8b7094c3298461455dd87262f3256cc03708a929861c9946b07d24c0409681290b5a15742eb897712e2157456c87c928721f8c5308a630cca50f462780372bb92b6656b8ad92be2354255fcabf0865530622c94c108ad5cb6aee8bacae5702f42644c6198c22fbab94c5ad0aba175cb93c97712e25022b92c0e9035e4d5ab73c5ad09b25b9ab8cd47b0812115ab7dc53f293d318663096fb2e322e2ab91c57726414cf60d3810326795c863cc9408865f1f6c1ca8127065e069c0a981572e3f15dcb8f4da19b5a474c6d05719834e040c19d815329d65c6409393210aee0e54b8fc03707a20c84b8ec2152e37016c04557198206069c19d8153006e173c23996f52e322d1c5a28db11bbe059440a97171c3e155c3cc96fd137e5022b8bc1032e2d5bf694a86830b6a155c3cc85152dfa01da8e9c4d907d6474c2ea57198aba5bd408181a70676054c01b85b50bae25cc8f79719298a2f7ab8cc10308e62b5c56c8d8d2e0636b4b8bc56d29fa4a8cb4391d4adf72e2cb7d8c20ae2b0da41848298ae271ca443085a12e23131426484150a015c3e31a957da02655f437e570d81d2043caaf8e1eae175ad4b84c82302da14242e185a70d9611c405d95c70e5214fca7d57018b4e1b14b8051e9904647a41b75707855e0f4ab82c3e90a495c063948470adf75bec630855d0b6a175c4ba89770d064c5cb8080e9021e4e049e38c8cae035c045b857038b6a15742eb850528d61e64b7f5701ae0611cc19285c32df21eac3df81150b6a15742eb897323de0e543ed970102ca061c05e8a3514622ee496982af10c20a7c0f692feadf35be497a5703983616d42ae85d70a0a51ac3cc96ff2e034e2c5ef56ff92ea4a544b985cf0b6a059440a89672dfb11dc41756fb98c216d42ae85d712ee25c44b991ef08e62dc45e68c492872531460d878f17be170c087852502da208c1c7836f00865a12b7cc56923f15bdea8b94fa98c3318461456f5871e05b4411836f034e040c19d94eb07a209d4a7d507583c60acc83a56e391721492630d6e318c15bce420826926755bc60dc82eeaddf13645fe56ed8f1e5bae2b69680adc711cc660c1a70b92040c9a2833b0b4a05ac0a9803710d2210499d8269017531866308c3719fe16b4b71938d19815b8e2b285d72a7625daa9bd34f287131869c696e3192616b4649855d18c2175c62689732a6e31bab71d38d189a5b8ab74c56502821fac035866504755b9e2178484adc75b8c6ef8db1298a2334a9dd53b24a95b8eb729255000a1e3c1bf96e2adcb16b4add56e392e625dc8f789712c3a50e46c656e1a78e5b7e98c95baa8db1b3ca3656ddad6a2ef2b6dc2a5174d537e05994deadb30c6c2944925935a2492b4cc7992d315b5e339867517315b561ba927aada715bc2749296ada33f4c2f09136ad8b5ad4b6253fd82ca0e0c9fe96c8ad8b16f443396c4ad9f050c5c856cd93561faab65d2d310c15af6b5e8fc6aac305b440e9560abc716f443388171082492c37486f90f52578a09fc1cb02321f244b88909027e50e418180e90f1e0b0c17a56c982ca0e0c9b856c78f9204544de89bf138e47bc483929524ce500c18195c10b1e0b0c074882f0f1e0bd2b62c3a5293a1514a4f56c1ad823f32a7ad6c31fb1160e2c194f480fb2adc2b784e9082a114c22d803d00f95b0e8b085e1229905761c181152c3a057493856c1a25e17848915217873a485ab2ec5bd0ace5972b5fc5650fd55af688485e122255aee0f182ad039643ec2279086ad730c6c41756b7837a027c01346898d121a5497f50ed8e3a0eac14f509ba21a426c1a890ecad6b0e9441191c2ad67040cb4151c382da470a87dc3272157072c1195095a12a42ac87d835122754256b5990a306964252b59c357069a43c2b58c3e50a16153aac3c01d0a1e561a9b0c55726c15abe13d827710c15ab6525856d28aa5a02a61c54129855aae16880e6ad5314ec2a38154ad4f17e430086aa81cf048407354eb8a7e53aab52c1ef03e543560928068a1970fac33c9174863f06fc0dd831e9ecf432c86a85131ecd4efe29e93bead47116c22a863124455a8602b8037011553f60818a4b0b86)) (q (ReplayFast.packedGroup 6 0x3ffc7dd87351ff13fc60f883b1030a1c4c2e1952308e65be43df8ff1226650c2a89c7db10bd45fe40a8e0d2a2544ce2e185092d71445e93190c722661cd48944fe384d21c0a0f8c3b1030a1c4c36b85c32a4616d423987df03e20f341e195df030616940b483250672445c7e192050a021ab48bf8bfa9f870b7c7ec8fe31ee23f0a88bc8290e06560cac5901304d60b6443082f50f861e3cb1c41f1aa460ec40c287130b8614242398ff1078e0f3cb7c87bf2d7207c284dd1f7013e169c81ac82104ad07c623985c32df21eac3df8509176e07c40b688232aa647a41b785a7037e09441f3847126aa5bda7b8c34b17b907c623985c32df21e3c3d586d7176e445c28885b503e23dc4171825f2c72426c3e48d8a9ee33dc488682ef206a0b6401880d901ea225448c8377070e2f2a0f8c0b3015a11cc2e196f90fb607c40dc82e304be0c7484d8af113a507c69a780b3015a11cc2e196f90f561efc177826d037e28bc12681f0ad7320a437e88210d825a5e0bc85a6ac732dbcad8c565240e20545ee558b8c6a18dc29255838bf6182437e5537904647a4b84836e9fe30ec40c287130dae170ca91882908e6577c0c196f90f563fc40b495371f9955de1ca956d855e0f42a9bc26904d60f44b1c82ee9fe3170cb7c87ab0f7e060c0b581690b4a577c38180bb0022004c02095c72aa20bbc29f850105b20e54430951723da3fc2a91c3b1030a1cac15f81ab0b7a060c2d29522aa5f0af4ac255238762061439582bf0b7a06ac442944b8bce14fc88f509d856e0f62706c5cf2d2d22ce2ab85611c110afe28c82bf0e2642745ad944b1c1a15745c788b32a6d3836a91938d1c19548e4028cc4a897562c3e480e92abe043c5c3509d986a512c07485650f92548c6818a87150a495484e878f2ada33daa91c7c901d2557c0878cf6a89732fc1928cb3148f0af4a974713857e1c4c523944b01d24dacb945505899e57aaa25c0e926d61f24087955f16d94dae08f96e526325702523cb6f0a32548c3898519057e291c074811f0f9257049b588bd0f1e47bc92a94c51bc5291e52395230b9e31b40b28815021e322cb7e95b0948f548c3e480e92abe159408795831bb11c4e15f87132896291c5b0544b900a1462903d6b90fcd294604f80ba948f157407496e512ee4c5c9e3424f849e0dba389c5190e26201462f4713857e1464a918713148e595c6da4a47864a291a389c0e9021e201445f8daa857f1c4c5c48a510e261464a9182be94bb170c43ed2052dc5211631a87c0857f481c15f8a5f14ba325c43e8844857f2f7415f8d41870e159408f87c9298a23344b893171212581ca1c8141060e1e3c10092551a814e9e3e48971121250e4181878f05860bca15fc387023e1f2415f8339298a23344b893171212512cb745207a40e31b41cc816510e6205452e8a5f0b9e531446595d72dfa322a929c399227d48e620e84c8a40f2f7440a8165070e159408f85cf0f9211cc5db94c511962334b7e8971262e2424b03943902820c0c18386650f1e01ac16182012c120bd469d81d303aa170c90284050a4947e61e08fdea13b172443e925324a9324e40b88409867170c2d34c2d882a48f2528c71314a2146256cc6790b620fac9b04a51900a2f2a523c39510e61f6ca97911910be444c15e8275213a0d346ae489781a6009a389cad90a32225c528855d0e2630c42d684d90baa30b461c887d0b92291a616c7c9186225dc4b88c2d08e64a043c787991866170c8fc4c2d867230b2633c5fb05b11c4e2ae87132bd613645c0471392ee25c4a1c878f2c0e19943e4855d0e262e0433c8b7694a7170c2924a51992615742d6952314a617544b9972f14a247bc3c79255298a31ca529c4d916cd2946649952312e647bca62887314a6294463383992bad324eb72897712e250e43c792550aba1f24b0386650e26047c98b814112e647bca6289070b96324c282879917c624ec1c79553084e0b0c9d38d32992721ccb72897712e250e43c7811f0aba4c5c0a093c70f9225cc483830523de172c444923906fe480c29f92d6912f2b6428c970d112e2d6a523ca4714921c746494cf5871e46ea44bc1190aba16b444b88b32c0e50e4332878f240a2e3c43e87fb0d9e10242eb897512ee251c98b94752b8201ac22b84cb09d61214240851308c233d2459c5ad2a09225e2ae85ad240e1e3c3cc9205170d0fbe28295770a2a258406e83ef00aa194c07788b3112d5c36b8697332e535ca43c7925516e95cceb8697290f1e1e649028b6cae6316542d18182ae5f1f242ae9280ae1b5b944bb897128721e3c902878f12e647bca6292390f32548c92a8be28e270afc38952398aba25dc98b93c728ea1f2408f8973120e0c148f794c50b9622241bf923917b51c4e19c8712a47321cc9574c2da47230b2b81c26d0175319e635947718cd59deae39684acd313acb3b5253902e494aaeed66725ad562e4028b7aaa5f0e54b344ad98a322b64402952e8dcb1b9430a552f90e60e644ff8a032bad4d3e0b4812aa6870e6496b52c38f1e474a1c5c59710e60e2a56cc80515b10e461c883d09c4f0a7ca97829c9c3f072c8434805872a21cc4024e0f90e65612630c39907a92b666308bc90f8616b42ae85d712e647bc5bd8b6110e6387c56c8bbf1c1e2f4270fc38f293d324e40b941710b131865e485ad0aba) (q (ReplayFast.packedGroup 6 0x45b2629c0e303e244b48658c7d0e5616f40d584730fbe324443a95591902314ca7691e50d5a34c28f2c33905720f62865d65718fa16f40d590cb10ea556439587df05661ab45d391898cea3fe2865cc7d0e5616f40d587df10ea55648f2808f0d5a48a2793c047299d34c633993d298fb06ac23987df252634c45ba933910fe15bc8c48f27191a31f415990ca9e4f21fc0d5936c9a634a4c0d584731a624ce443f856f23120acc047936d18362ff47938ba2a6db16f42f48769192534c69498d31185216f40d58885295a17a4047876f24532e9c9148c00a67f1d3c42c50cb98821ab4865529390ea06acac24f2787d601b479352298cf23cae0368f2aa3133bb4200516d835621fc1ec46018bf21804353512dacae44b289ac44f0d5944c60b482d8a25f06d40db835ea25b038c612511783960bda872c5c30a4a4814ac594b29fe3043c9024feb8b86043cb7c41f19f7607c26a0c567262651549b34c97888e4724202417b82f6169a0f8c10f03e130fe20c923c890b1b0c12b41f18b86038c239848526e630940f883cd267d12160718c3f064a0ce45578c971bc635046da447f88fe16042424c3f8b86038c23981f118492676a1c82bfaa0e53120f8c7bd2df1038e0f8899d187e3fac0d585bd01c621d41c796fb0bcd038e2de81ab0f320afc36b872b0fbe34c407188752ab21ab47f88b9e81c734c42de81ab0f320afc395882908e61f7c38180e305ce21d4aac86ad011e2e7c33a904f1e56080c15790e481c70afc39584731052560c0d5878f10ea0f641ea9117072a038a7f5c99d187e3faa69ecd3d0c6e169c41386fca24f1114a21509d83d60c8a4cec1f1187e267484e90e990ea06ac800509d857e1b5c395882908e61f7c82982eb10ea44ba69dc557270134c619c81ab10ea0acc1ec49a7867234c24cec1f102fa07c415f86d7134e3fec2da81f101d20afc61f899d0dae34ec40a909d0e5620a423990c5ad6a1c0a84ed5791bb231b468e938126da40da69dd05f105e322c69d89d512e240da705c16d10460dba4d3c39903e20afc36b899d0fbe11cc4148c3f0e56414ca0f82eb05ca2a6c1e895531c16269c84a4e0b9a3a19d4893499d987e07c415f86d70e5603a42da882908e6382c84e899d067255e415c83d1071e214486291310e6a14a44df8683252a4e0441788151bb1427619c882907b2563c8c64e0b987e0ce40f882bf0e56462269ec6370d821bf2698c2b307a130fe08781f0933b1c0c7fd489b806a18ac1f9893511ba463a15fc0e910520ec40c287df057e06ac2de810f213a0ce4874899d187e1e6469e8325191a36b43e488750bd25564265889b1c1530fe84e810f0762061415f8c3f21d20ce42de81ab08e61f7c17388752ab2415c35694ed231645f40478f2f040e10bc69850e98762061415f81ab110a54bc874489b8cf201b444d50e9821e43a43cc8bb4a1d30ec40c282bf110a06ac61f9000a13b043c61f83b1030a0afc2de81ab10521f7c84e90e910ea55641ec83d505720e5480087991a7a32346d68e0b022a1f24a0350e9910a0af41ec509d821e30fc1d88185057e427443a91350f3235d261fc3b1030a0afc0d582eb187d430e29f8541063942761d88185057e06ac442909c9fff079411b4f8bab0609ac54b4f7180ae021a7a7c6d71ff507c60f881ab0b7a060c2d28875289531860dc82f4987f21d46304a9b8bf218243e0499d8aae159464643778c7a09944ce41f183e2548c2da88290762061423987130dae3d3c54d8f71079a0ce41e48feb231a43a43819583064a09ac8b38f8b20ae0bd40188c3f06920ddc48a91fb0386080c7ff8b6e987f0b6400b800f010e3cbc1018c3f1a221f24ad84f7195360ec40c287130dae548c41484731ee2430c17b912f222f099c38150c385ee44bc41487df0e0618e40e586fd2026180488b4f7195363d3ca9181f10762061438983c7079e11cc7b886d71fd644b27b8c8290e065ad4414870305ee0bcc130863903961bf480986bf10c20c5c14c4a9b9e9e0ec40c287130dae07c4a91882908e61f7c8298a9b079a0f0416f916122da554c7b84a9b8fbe07c441484732a46414c1d881850e261b5c89783b12a4607c40c287131e9e1f7c41483cf08e6414c36b90c3283e2a6a7e1d34f0fb6274c01381eb06412a6e54d8fc322571ca427e50c38762548c0f881850e263d3c3ef8829079e002c23990530dae072ca66826d046a0a1c7e1d0c3224e1cd48954f4f8762061438986d703e2548c23992931f863fac8008feb1f863fec1e183cb1fd63f0c41487030812098c1358f4e9fd71e6460c4f4f9fba3f947cd8f4f1fd63ee47d580310c56584c9144fc390521f7c8298ffd05be0f0caa98fc2a52711cca9183b1030a1c4ca1788291fc64da28c4c4730fbe20a4829942ea267096c52851038c76531a829d58310893fc633a918883e307c47ddc1ab10ea57e254cc5b5090a4a4c41741f18b861444a9183b1030a11cc38986d703e23fc47dd8f8922c22a641a493730792439c192887d20a600c41bb891523f622d40e181c901ee080c3cb8fffa9062f2a54cc3b1030a1c4c36b81f108e6548c7f88fbb22c21f7c7fe83c122da0ce47b8920515321ab48c44f7185be3dc48814fbb9052170cac586fd0d7e1b0430090130a121f7c19c92630b4e05e47f18fba90fb170c174887c9f77) (ReplayFast.packedGroup 6 0x454937483d822a0e0c4ad96c902ba232c46688cf00d6251c341893f262e254cae0883d05462ef461496db157204fc5e8494badb6351241ec56501d216f42398db10bba252c60f85b11fc21e4c2898c01148628fc60b8461081a1334922847b107a10ca7f0c5b10aca14541f58c00929716f46d88671acba159ca6394b2827336d4b6a813912964494338879917b519c633896d525ba1b5c9e993df2daa16d423987df172a3f845df968928722eac0e596c69fc30c9c7f096c12d761c0a9efc2a50cea26ac81b53d389a22f6296ed6d517bd477e4a392952ca54496892856f09d2477a937c7c9070a344449183baa3bf5b542da856517b61e6439494f90b4247045df952900d650328e0c7db27bd44964a596d5157b2f6c5ea969917bd252e2de8db10bba19c2369c7db07564b5a338d6d50b6a04542b28bdb141228145ea8bd90f3222fc1f584cd2ce6103423080eb01da14549b087c70f8a25744ac86711296521423d80bf01821b4ca234949815a274a09cd65d07d20f8cb1d87ab0f7e1e3c2b396d50b6a04542b285bd027236c45038bdf0dae2af45ec846109a211ec4a4894b12e24ffc4eb87e7177e20bc3e183ab101e5b2a55eca072aa2159c28481150b7a11bca8b8bbf2d1247049ff80bd119a063209cd65d07d258ec3c796d50b6a11cc09c8bd5157a2f7a09cd65d2c76515400888b907c61eac3df878f021e159cb6a85650b7a21c42ee92c117aa359c5ec8139099610345ca91df0cca575c15a837f07561dd45df86cf2d8e50e2891c87125ad36d66da8bf29fc3449482991229b6b36d47f08bd30b7a36c408a81650b6a2fac5f785050f32314c36b88cb22fe061c22f8461017a46f45f44fe197a615942de8fe09c3f0ab470f4fe1902a16d45f58fe10a0a1e644ab89591c1a2754230882f17d21b5c2ee8beea1f70ab455c45dd90e21c6c27695630bba178a876c1e3056a43b27f0c5b517d62f943cc9362957b136c55e8e2392922754a544de38dae20ba6dacbd32c7659743df878f133a20541f185670a1216d42b285bd141a2f046da95511b6211bc5f78be90dae1184903852f22fd36d623994b288df1f6c2de9415082a13a409889d30bc6475423785a7109213026d8c871269135f605e91bc91231f6c1d5885e80a7014c0b08163112222dc077490d921a2dba636cc5f253231b26a7c62d0d492d36152867527f92bbe08f927c80ef118403b490d95de5ad4486952f15de20740b68b4d022a038c0c283a506da0b0c6a787c9070a0c0c48592672e4a5702688c971262e2424b0394392b8249c418183070f0203746be4aef97ba243457785c901c654bc5a694431ae60454b64895b0546233498b95c101d2344409f8bca9a231f7c1a393a71b620a946884aefaa5e2d346b9890d15de35cc6ae81150aca05940ae96c912b6353c6bc88cd0f924b741528971121200ac3f59331060e2614026926e95e3229c0384aef902e17242b2886527d6492c3e1878f0fce26f48f7961d15e22bbca914d7387064f4a5a7c5c9282d2d36486952f01c6061496288170756522c3ed88610e5206bc5ee847309fa0e0c7f087e518412d2e421949323452ae60f190fa921b54bc08a856501c6173c3ef94b52d722ae45a88b4f16962d346da87c91ae605b441183a52732554c1b7853f0faa1f6416182550c2a0c0c4858907121a499c943891f137a57049389193031a0eecb0380e90b12058c02594c712c6388c10495b09afb0b2448089849ae752d455c8db52a5e5ae408a80e30fbe56146be8de32d92256c15188cd2b1e0d1c9d34ab9aa5e52d4b5c80e32dd25ad40b681150fbe353c55c8abb0f92208c1d293992aa60dbc29f87d50fb20b0c12a86150606242c4839267137a5704a1c80e90f32531c6b956e9aa5e5b8eb6a8bdcad730e0c1c28d8b2d6a353ab1cc10f298d52d69c5963901c606143ef958507561f6c9c885970b4a52d2b1cd52f01c606141bf83832d7258e40d7959506fe1f7c6fe87db27024e42b5cd38b1bc556561659594ac734e2c1c18d5cac270bdc31a9660ab63109c4455309937a0b0c98455978f3220caac7c1152daa256c6da813f119935f66be96d51ab94c3e1db927d1242163c9875585822a03a408795c1117a47bcb0e8de3117e3762a97c0e317d9548e40b941790ca505c9f555078f76533e3d492d2a98f1efc90154b5835e060a6fec0e9021e22fc6fe5391a722216aa25d6b517594b8e40b93eb10ca1b849715443902e2194acb5431926a0fcaa17c78f240914b623093bb12ce14b492253d3870a362a9c0c5971f2137f66fe83831bb131d663a838318d94db64e98c3ea6d347bc0c44ffb8f323fea99cc6d72ca548a633081f2998317f430286a683e317f430286a481c7038c2398cc103e145b62ff86070d4d44b62ff8607037606e43528234865f155ca5a41f183e2038c0d384730fbe040c19d832f2679432e264875909850cbeb7a832f26d200dc8658c910442099469881d918ce0bca865c037002e007409080bb02ae0ae42bb808a9a6308841bb4c91acc2319c1774c7d824e0c82629c5cf02ca2054b7e451b84ba1c0a0f8c0e3034e0414aef85c3296215b4525847303e211cca7e80e283e35544b4392a306764e1cb8b969f0372146a071c0e303e244b463e90cb18a621fc0d593390ade1cac3ef8c81187a4ef2640c3390566))))) (q (q (q (ReplayFast.packedGroup 6 0x537c5de43ef88de25f40d485bd020615cc2f284cb12f65ba4b65855707de2af436b89ab17320cfca7b81531786285c509807f23aa5a6a55ec3ef08de25f40d485bd0ae61794265897b2dd2411c4338c0087df11bc4be81a90b7a24ac2b985e5099625ecb7496cb208e21c443385b10aae141409a85cf2d6659d4b4596890f92047c3f389bd137e272448389470d064a544948303060e4ce41f78be32db611841a983b492f711bc4be81a90b7a24acb65904710e2219c2d88c2927be155c2888bfd12f62af29efc1a90b7a24acb598bcd2d122f7c5d1811f27bd26ae152867513555ba62d883eb0ce62572b69c33f222d5b2e4be937708dd5b1e68b86751b955aee1d296baad8b155c2d88514ad83205c5a756bb823e1f2418182c32aa55ae6a639354935726ac3f65681a38259cea4982f7108618e496945dd8bba169a905c25f14a14786040807b2e59476633a8518887f040c21f8a4aa39347bc08f8165070e38340c7845f2e5530fe2e1856d2d5a47240ac43a18fb60e84a7d497d88de038c5f68a2b145e482c4be8817187e30642ab91d917960e145a78c212ce62e84152867523c24f72b39c1030b9228bc5158085067e475c2a38121024a027401380b3176d47664be881708de482c5178a2b01c62fb40818b4f275a0ccc6108bdd169a2e8261fc97d25c211ba4bec0e317da30942da897d18321e6461f8ba123b22f2c1c2811f27be594e5ee96b5176d47660718bed184a25f460c87990b6a11bc9d68d7d17b930fe612897d18321e642ab85050b6a11bc90585770842038c5f681350b9e11cc042920f17961f241c2811f0fce4c444de89bf07d2241c4b08683060e0c0c205845508b21a8427e849f07dd25f661285b508de482c2bb8a2f1456038c5f684730a12292c2e181052d02554431d878f12fa2e8421f8bcb070a047c9ef8bdd02da208cb55809d2922009c092807b187e475c3ec901d05be47629efc7c906ea4b244e789d513b6241c4b88929060e14a40ff83b4887f049c3ed8329247a10fc8eb497d88de482caa88a2f145602144be8121024a009c0568bb6a41728bc515846f08e61f7c5fd93df0b92205c9058ba10cf24b8460c83eb15b21e3c5a788431842140435684db22de575e31b8400a4174f7c40b8bfb145e28ac237847325c230641f5833f169e3084280867309b64484905911a92bb15844ae53df97f611bc61293df1742575c60c879915b14f7e6128bfb0ac211bcb298c19241e4f7c5e5565388de575e23994fcab631f0c9cc514787d6451a199c127010a0ccc8eb55958b6a4b22a8bc7bb0f521852486d5e3175911be071890d08de01f4a67c9e713c6578c5af542d902e492c4208635299d11be03e846f16e94fc607482f6a74b15bc27485e2a48b22e49f88404a42f1f6c1d5912292bb14544ae86831a0a26fca16517f8cea14a2711d1e10fcd35f61ba8383259225369d283b68bbb208c8f4836f09a31b2c238446f9c46253403e846f16da155c3cc85dd16d6545c5b884d102722d8c9c5921716c1177603e8e2308de2db43cc85570b6a25342de85dd16e21b5c6be8b6327162d843e492070fce163c4de91ef232535f63cc85050b6a05941c18c5322fe232c22f8d7d031511be711894d00fa11bc5b5966f2a2e2dc4aa885090b7a11cc09c8b631046491209cc4d10dae11842da81392591545e2de8db088df388caa8850900fa279c4f1856f129a11bc5b0929929e72d8cb5a8b5ea42f1f2490b4c4bad6a312a9efc7c92ce53b0e4b8949a9c4701f476193df29a216d45b68b6707d61e6433984db29e6388aa88c7e30a6e256a9efc47315713b0e761807d16e13b0e03e8d451d8653445b68b6716d60fac3cc84cd2a213b0e6a285b5129a01f45b584611d8652a45b14ec3acc6273cb3792c89a8b16f42ee494d80fa2d9209cc9d9129a120203ec5bd08e604e4a8b8db12d8a16f4a8b8db10272208c9ef816d069211ccaca938b2c5a5ad41d287032956554c1b782d305a209541298ba9070a3514761968f0b4e27ec03e8470ab2b16f46d8958fad6a2ee2a8bc13908e6545c411816d2c5a2cb45a796c4aa2f04e4a8b96b5177a5ad42398ab9175e5a645da552f8ce6581aa8bc139022a173c9c5847315721594a548c1b18522ff45e694b5a8a254a2a55c6d7177952a643892af874a4abaa2ac567262550ce2b7841509d21152a0bc39d2b2950560e58346a4870f94921540d973e1e645d351d984a247629f8c63704d94f7ea258138a7a7251c94a94aaa48b5ad4a4852178b621b5c3cc87e7240e26fc4a38582a24b072c5d64d41864e078c90b4ab9821e19c2492c5672b8e350241ec87126f104e609c883d1416281caf18baa919f24941de483d907a04e408a85650b7a256cb6488cd119e25c44a99125157215bc4338817107e178c3c784cb09d226743f385290a661cd4922948d178d49be3c7899c95730454b64895b119a25c40ae806b054616f44338817107e1e3c4ce85290ce65b5c5d78ab91785449609c9125276e28c451a95e31771449641e811512b623344b888cb0d0604e42b2948f0b7a219c40b924b10821e3c3dd87a90fce1f0c42c86bd224a306c5fe85b126c54496a21871727e13f8627484150ade50ccb69483d907a2f4a6dac6370c5a114a41ec13910ce205c925878f133a52345e041399b6a04e441e8be29a8b) (ReplayFast.packedGroup 6 0x16e428887992002414c7fe85570b9e0d2457983fb1a32045445f8fd101da03ac1a382e905be07d47ce8fc52206070c3128fed11aa237447f8935058a52d41f84d1980a6316a1fdcaf30fbe0ec41f688870b721e642ab818f2d365ad41fd4af38fbe0ec41f6888726f116e61f685b91a322bcc6b48c6f0aca5b546c38dd11ba6043c3e4969b287e1e3c9028dc498df316c94c8c6895e71f7c1d883ed110e16d457986d71ffa1c0cac18c6f022a15947e88139068e56c426e81f5039625dc8c88f9d262e00b40e195c111b622dc07a80d901ba0b647e24c6fa6c2038c087855d1fbe43941ba878f2d363152579c5cf191a038c087855d2b623d444b9897723de4c5c63781152daa05046c68af30f920e144444d198b721f7c1d883ed110e34d46b492a70aca5b547e88dd3064e16bcad88d1912ee10dc33a89711b8a14a43c78ff11ba135a664396d51ba934d62dc87df07620fb44438d35191a1b5c7fe8fdf06ea1f6c7e89535064e18b48c48d1a991b376cb6a8c8c9a6b16e43ef83b107da221c69a86d71ffa038c087855d2b62137487289750f1e477a69ac5b501c6043c2ae95b112ee25c498b8c6f022a5b549388fd1064e21f468f8f9d086e081c6e5942f0a5131be6378c8386ea3f7a2dcc7df07620fb444393791b5a59ecabc8c831c2638546d281150b5e56c41c291db1ad225dc4e583bb0b7234d27f9cd1112ed36b63ef83b107da221c9bc8dad0dae43147fe4dad81c659ec2ae95b11b5a25cc4bb897f23de241c4b889291b4116e6151813e87f71c0c7fe8d051a950fb67f983ed026a0fec0299377177e1e642d98d7c87f70fb49bb83fb244e4a642dc8bc8a44f3fcc5ed83fb0b730fb42b985b90bca0424574c49126cd0fee1f6857328a60fb49bb85d107f605941c1837525322ba40718da495d315cc2db810926ce4bd431d8c9702aa044c93e43fb9fe6174491385d11fe60fb42db810929624d9ca7e83fb01c62ba4b8b522782723742761c8152592598c4ad835b03160d6441a87910d6a046c04a8ec3058d3fce4ae83ec80a71e642d985570a0a173c3e48385023e5024988955f137a0f7401991ef120e25848c9818d060a014a6a8c61f28c5341636b8d508f5b0ca43d6495d8b7a24aa49cc2c90bde07223f6c0e316d10fb668292271a0a48c4b9d94d124ce521cb6a92dd17b61e642d9811524620fb47f98bd487db22fc07580ed0f3216cc28296d5022a173c26584e72a2219cc4ae87ed140a28245ec83ed137e271c4b8840d252a24e4a4287c70f8a030405f944710261b444175511a4622f52a43d2672e762db491894d10b661e645b8923116c64b244e789d516ce47bc4b886732a214d8662e929918d5499eb9d85b92e6e521a7f9c7df0ce64d843f689c724ce49c42158ff2ae7b18ac0e45487a716521c5b64c4581723112a43c16d0b72060c07480b92abe1f246224ff39fe6521c7f74fc387563f0ab9dc7072e731244b2e57358b7a4dcab97c09d08e14a9e63483832dd134166829735254e5b54b978bd70b7a5cde0b6818301d222fc205572fadaa59ec5eb52a78b7a316cb9787c92cf605b49538c82ae6b4e2c682972f2e675b545eb572f98d205941c1837512f649f44918971240e1e3c3cc963b190523464688188a9cf1334a7355abab56256ab96d2d323815cae0f187db07560c82b94d2d329f55c9600892d2ae1b1574ad857098b6634eab7dc3f714955006a008528a6db49cc057936c9c0f16cc9644d2b9a56381c33c8d389a5719d43398d2aadd30eac7f356cb82da169a9b6d55126da0442b45c7c9023e5a2ab4ec46d04aa1b32b45c30312164b94943968aad3750244de89c723de4b94b45d1932ceb16142eb5671901e4a2aad8c5af0bad55ae48e88dea93716bca27c55d2ad54f7e38e91c0a76b248c4b88528a67308b43565313a76a2722913c8712ab542763ed909ca40f14aca4d4a99953249f286ac72923813b0e9138244938b0ec44e24da18f920e1408f83070fd60eec814818c9a0b174409c4b158e5213ea586c5b5106a162c23d4ae38e3e1dd256bd5b10fcd2b4605e829c957b1f6c1d887df27312a66491852b1d8527161bf939093570e0c1d58fd2919f0a941de4743919e1d0a4bec7c9070a34424bdc38326f91836267944e88df1574aaa443b8e360e82071c46f08764b84237897d087611cc09c80e329fa15cc08281a908e6292c2de85e5262618ec64b8155024a054c3c783e907c6132ca56955112564d6c8ea8ae3161a2c5440a86d7153110ee071818f17d604e6237897d0ae616f40d485e508e6040c9bb892b0876292ca47931329fa52c4aa8969d298e111c3c794ad2cea5a1c089812102a65adc43e935b02be05ac8ea80bb0c1a1bf413682a302720e149b8413995ba2b14568813915ad10ee237897d03524d1c237897d035216f40c7937712562f2460f929917b5102eb5a8bb487df05b4b38418f88de25f40d485bd12564ddc0c7904710e2219c07185b10aae2fcc5f78bc117a61e6436b87c9102a481a0c7c46f12fa06a42b985bd0bca411c43388712d960fbc081897b1b4224ac3cc85570a0a132c2e78c012d1229045228bd117c60fac33987c9023e0594a8687eb081626f44e291ef120e34140c78307087602f40ed806b177a4354a6f497b88de25f40d485bd0ae6411c43383ef02061e64b438a41148a)) (q (ReplayFast.packedGroup 6 0x2e4b6d8e1a827f1bac03e8383009e174402987e7119a47bc48f83bb0546234c071813f138b02e45de413f9b52322409f8d6e91a701f4375805307061f9c8f7891f0776013c1d887df068e26dc4388fd08dd701f41c186eb00fa0e0c0278053138a4ff4b6481150fb60eac7e49123064e234a4e2c7db00fa0e0c027805307563f248918327136f252c4d9c2a51851263e03f897d820e054a4aec49129d924061c2811f26e1234e64c867518851e86b478d8080fb013c3d0807d12ba25f203ec07d11a60e947e4973505ba554a469c053070a5ad46aa407d80a60ec4639807d1bae014c05c8d628f434e2c4be404f809e014c61246eb86522b12027c6eb009e0e0c2ae80530b9e234c3e4811f298a5a2cb4d96c9119a47bc3c08971121225cc3f58307232e176c2eb861b03fe192c3d0873f0afe26dc49d898f084a19f2469c05317a1013e3ef804f076225f49cc83a5020624ac62e96b529de166401b8a50809f157402985cf009e0e0c3f388cd23de234c4b88909123e25cc1dd91970bb6175c2bf85ad12021f2408f968b2d361fac18389630f02186c39f81ff0ca610944bdc7a1136619f2480cd55017236a23f3c38302ca464cb0e8c64809f013c02987e710460e940b6855d00a60dbc1b6824905865a2c6aa47e78aba364463987c9023e344446689772cea500a027c0530aba0ec43ef85cf06fe0e1456f8add15b62b846328d91273259ec0b68115104614fc2a487c31b5e0dbca1385050b56465c12a806b12e625d44bb935512c2251c4b893170c2e5afc3f393c70cca192421387930a2603a46d1937308b6171c2658da9009e11f2375c9010652014c3ef897b06524eb49c38103264215dc5628dcf1bba1f6c4e28af31bae53b43754901957a2404029897d16ea0e0cb0e91ef12e6465cb728d770172385a4bec05317c52406087890092f70e0c562490187621f7c2e181830b4a17ba1f6c5b3031f1e64964413995320eda029c97d1202063c09a83ed0272312c029897b01c631747094c4b81c631746d3497b87da063c480897d2cf604e609a813912f616cc3cc80531afa362a4bdcdab2532376209ccd73027205941ba897b24fa248cb7589710f1e481a09cc1391ba602e46ae4ac587563f22480c18f12fa0584081890082c331142ae95b112fe24a44bb897112e6241c8f787c902c124064808ac50aba56c44bb897107da0ec46254c5d8b8e24aa625c7df27320e943e194ef29d61f9c3f5833f0f32343c33c892b1b3a171c2cc80812d092406b3d8ac482c30e1408f968b2d36464c18387eb077606343c8816100a2192c0ff82c91202077a562cac5188b4a646224ac582062b142ae95b112fe24a44bb897112e6241c09a8bbf0f920e1408f80532d165a6c18387eb07760b0c3c781ff05e60cfc68d4ac58aba2b14b76969a958b2b1c5628d49016602e4b8b4ad78cd6511a4bec18f02060fb41d887df270217be3ed83ab2721063e0c783ed12fa17bc56b8c5f00a659ec6454ad7822a038c56b8385189603a4ae088bd120e5aea625c0e326e6171c6034ad7acf636ac6d388bf0b8e4dd22f7c5ef0aba56c44bb897112fa063cb3d8ad700a6312a56bd67b07da0ec43ef8c5d0f322b5a2f7c97d031e1574ad889772cf625c41a483ed07621f7c9cc96b50bde31563e187e70f3235324bec18f07da25f463683ed2dc525f64be8c6b188a3152635c55d2b6225cc8f7805323264d840af8c478b8659e24bed6d50aba56c44bb8bbf0bdf04544be418f831e17bc63585652b6225dc98b8c47278d31ae16296d507da0ec409c8dd318d62bcc9ef4c6b9bfa5612579c5a52b6517be17c818f07da17bc5b7855d0b5e56c4622897515e61a0c69d8c4781d24e049ef4c458aba56c44ba929512e6243c8f785af02ca0e0c1ba8ec295e731ac444c5c3021e3e449ef45ef831e0b1641193de831f0fb41d887df0b9e221c0c78473058a2bcc62381150aca5b547e8834703ea22242d98799117e400407680eb05be0ba47e28f9d0386235446e88ff126a17bc4c9488987da3114b6a8565022a173c5ee95b112e625dc8f78907262e570493880e90b8e31bc3e48385060a2222637cd8924e616e46c24c45adaa159408a8d8d18de377a579c7df07620fb444382f918ea14443cc900115e65b5445f8fd101da0c9c16f82e9283e3f147ce8ff91aa2264a579cc750f3216cc2ab82c5031e1f7c1d883ed110e2bccad88975252a4b246224c75858a063c3ef83b107da221c63a81150aca5b547e88327191a171c68c95b112ee4c5cae080e917b61f7c93985b90d5a5b1c7fc4d198fbe376468e810f0cea49cc9de4c8dadaa32346ef8d1f021e49cc2d784371b9531d6162818f0fbe0ec41f68887188f320c622c0b9188d2bce1d88c752dd10b160c784730fbe0ec41f688870b9e0d245798d190aae16cc3cc9001188a045445f8fd101da03ac1a382df05d207d47e28f9d0386235446e88ff126a0b142f7c2c90f9254a42f7931128a20fc2622c18f15e634640298c449a3359ec05c8bb498df1f241c28ff32b6116e626f930a87f703a4ab3418f8fbe0ec41f688870b7214442ab87992002414c7fe83fb1a32063c63796d51ba65a6c6c3418f8f32155c72d86d7031e56c4a35969b2dfe363268ccd192e664a9a68cc7990aae396c36b818f2b6251acb7f8bde87f71f7c1d883ed110e) (q (ReplayFast.packedGroup 6 0x2fe0f48131018204540d3855d0ba2173c3ed8395271a2f8c60681650b5a1374af5897312ea25dc8f793bb12e2500c0c380bd2e2613f460b80bf206e2e9c19682b303c60c6414f8709299214b4299834f0fc6199411a82e322a102fe3c7938d181a16b41928feb017e307a098cbdf18524e3492a926f179903062dc80c12cae1574409951f17a103062dc8165022a069c2ae938d102625cc4ba89770cda47bc9dd8971262e1e3c0c380bd064a23f460f80c10b5602fc60b40c1a71a0e548e3907518024fb45d340bf8a0a1e3c9c68a45147e290c52083950fb615742e784d7017e259440788610e1212a429980c127ca2e9a060c325072a078c0988318817f030405f87930f36141498b81150b9e1294233893b0f8e25ac9e380eb01da224a47ed2f3021e300497d93ed0a825cac5d34813a32e36a460f8dfd180119b69c68a4514820e540b2811512e625dc8f78971030e40dc05e8f91174d16e6b2b8be283d3069c1d885d1030a07a42dc8713181116e60f4855d2b6225d494a897323de25dc2d7866d102a53144098bc518a61b5c5e4882f0b86043c3c792050b722f0a409c55d2b6225cc8f7811502ca061c05e961d06fe16bc4ba9295102a25dc4b889470ba21f6c409878f0f323d4460284dd25f25c4c6074813a06e20bc36b8a1d14322e6c7f98bb08cdb1574ad8897712e22f5c3368bbf288250e4b03936b17b61e3c33980e9240a2f52336cbd7140a2824336878f0f323d445ed466d872a1f6c36b84dd0aba56c44bc89ad12ee25c44ba92950b5e0ec481b882f101e204c40888610e121d043a286670cda23f20f4c1e90d3702e45dc41e98aba56c44b991ef022a1a6c0b28187017a58741bf94c503d2129c3ed85c70e52218442f859d0b4a0f3c14e80b9213507a62ae95b10d3625cc8f794c503d2129e05c8ba883d31574ad8897323de045434d8165030e02f4b0e837f034e07a43c787991c2e1e5c3c887990f1e1574ad8897323de04540b281870b5e20544bc89ad12ee4c5c4b8890f10521f7c1928ec30cea4fb49e387eb01d214bc3e382f31c1a0b0c1f080971f3a303c51184d708ce129c4c3874111ea20b4a9f4f9d8ba24bccaea8bf70d5a135c8904ec38f1e171c2ae8b9d281a135c979810f26162e6270bc32d0566078cb958319053e15040df81312cbe28a20f4c55d2b6225cc8f7811502ca061c05e961d06fe25dc4b8903703d202e45c841e993a21f6c0d383b1065a07a415981e32e560c6414f8541037e0b3c0988f9d25a60b94a63800a93a302e44fd469b8aba56c44bb9317127e25c40d38bdf13a202f434d8bd9238e2f5433993ed2c0e2e547f88bbe8d3702f42ae84d71c2e40dc34d9439177d1a6e5ca82b30732281c505832d03c60c6414f8ec30f0e0b8c34d92d29d870e6419681e30632281c50581309c2f171c3c7879917b64bcc0878bd5272e14924e8c55d2b6225dc08a89d117b24c5c4b8872909ca2f5433993ed2c0e2e547618bbe93a31574ad8897323de061c2c7858d12ee25c44ba9295277616bc26b89d1166212b42998bd51c2e1e3c3cc92f317b54006417878f1ea13ff607e934e9fe70cb43ed81e91f393fc61ca90749f3b05f405680b3269e009a7c8c2b303c60cb418c829f059e04c4969863d0d3718bc8434131865a5cac09881e305660b3c96981d105ee421c119869b29113d461928fea9d870acc1cc87db03c60a7c14c80b90149385e9b787e289cb11ac27294f89c2b13c43bc4e138e52544a6fec17d24e5263e19f898e9bbf151c09293289bbb076c384829a9bb30ca408181529baf19d49ee40fb824203ec0aa41898f8614dc29987c9031236541bf88610e121ca4a648d969bab1e3c7804afb902e2bf457d8b4e9ba30e7494e4dcf902e21949544dcba6aa5ca2582c817160e2c145a74dc58a3237d26ddc16d2c5936de0168daf8c4a463a6d6c3eb166536ae31281c49a9f4a346a791a9107536a626f85da9b4b219c9254da38ed63f7a6c9d57b278e1614b6f4d8da43648326c5c91d11d525a64b4929e9a17103468589732776532269bc0e31a6d36264b9897723de25c49eb81889b03540c4934d7d81ba18946bbc0ef249e07226b9d1a71085014e07d80529adf53bc4304d69823e0e140c64d63a566465a6a8c8d7231d35360fe93509a770a9433a94009a6b04c484e4d1fa3de256a68ec11124091d1e33a82a50e8d34660df81bd06d1344e3d3972c9a1f1ef49ce4c8d8b2e216a645c6310d4d31d620684cd086931ce03081f298df18dc31a92e698db15943e4950c98d7072caec4c5f870e2b7a621cc43138d312e2d7855d030a1c4c36b84dd0baa4f4c4ba4c43a5ca5c321b5c11506d6061a579c5412e552b7e2d7931a95bb1db44434391864a0e4256dc5af2dc12b166c994c51b752b0eb82847e957b503c1ad4a99864e5caa480c057004d234e2ab93648fcf0dd45d547a18aae16cc3cc940906364b22375c103067e054c4c7807923aa039ca3c41758aae5c8209fc115023e319203ecc1f18020fac606405382ea5aaa027c07d009e04fc3d080530ae65b24089967e80a71e84375807d02ca013c02993fd1202344c33a86791b6e52b46d147a1854604fc375807d0692013c02987df0f420cfc7e88871067e263c2b981032d6653dc95c912d23aa5a5405c8ac28f43013c09f80530ba2038c82388710f42) (ReplayFast.packedGroup 6 0x46c55f8ad708c62c1433c8d8888c713642d6855d07d6474c57d87930b160f842318465225e145a582d2e1241e2e7a56bc1030652281440b8a17169e2ff49078b4d17312afe2ae843f0b5a175c4b991ef0f36256c29b8425102e27fc5018bc3169e50fc5e6479b8aba10fc2d685d712ee24fc4ba8683128e10949708103102e17243cd8bbf065228145ed8a0b17aa2d3c26c83eb17be2bec339858d157d1e6e2ae85ad0bae25cc9dd881706fe5a243ed88610e122f54a73872917b110fe9708103102e15743cd843f065228145eb8165180a28745fa9197169e30243398d888f370e0c5eb45178b5615744098517086a10cc3cd802b15ad2beeb62946d08f52b960c4938b084a5ad45d4496b89ba160a21fc4251789062605f81610b92129c2ae8dcb12d6040c970843f03123ff43ed812706520c7c5728afb0aee475cb2391e095f717446e284dd0a022bec1f18afd2c6e446a57dc8170b925a0440b950723812b9619487db024e0c7c970881715f62d3c562c5772c8d1f8e19f808505ee475c0e792aa831302fc6e5855d094e05842e4896b020610fc2d685d712e647bc572897712e24eec97088170ba205e4a378ac5185e37143f181890fd615dc33286752982021458247e389ba15742d685d712ee25c44ba89470b1a05942408d830d9e1f248ed8843175a34543c781cb055a0cfc042923f0fc530be40b85c910ca2d3c420801f002255c2562c5ad0bae25cc8f78c5512ea251c40b85c90ba22bec5628c5b0a0230ba62acdbf298a366221fd2e1102e2c0457f8df1232e25cc8f7843f2382541c194967295cb2b94a628ac8960b3454a628d0c95f716b440b8865160a2bec961924a988b1a4c6aa4c3f8082482a617c3eb08fa3b149c9416182fa0582336d4cd047914c63cc882e887f36f4a628d9486bf14fcb2f96b882c306142e880bf035e129c3ef8161087e0e0c1af8887185e14c419483ab223114c62ae85ad0bae25cc8f794c5069219b21afc43f188a0e0c0b283490aba173c38e8c2f0b5a175c4b991ef121e53144ad818b0a6202f433693df0da60eac40785a124f2259c161846106be08fc14e8771056251a46b84c2f988a303221fc55d185e25cc8f7897517e6531462a8c53175a2f04194843f140a2c1c61f4d558d0e185262acd9516022bfc1948bad187f02b40598fc2947f4e2c5f14161830a174405f81af094e28fc0b087db024e0ca41d5832103d60c7c9c58ffd1756282caf8443f8652049c21f8c3e82c331545f181610cd931563ef85d127325ad41d2853f2aa636841618c551aaa15741c2968a98ab05842ae95b112ee25c462a4dc3870a0eea51fc0bf147e4e2c5e94a3f817e129c0c285d1035e1574617897712e2372c6e18a3f2812360a6e5c0bf289536862e1816d10460e94b3b836e985f56c42eb85ad1bf11bb626b8c0e894f1bb425380bf0ba206140d7881702f20ca43ed8127063e040c2e380af016a3f0c568c50b185d271608a96c88ddb1bb45688c4513892b46253938b0dda02fc3ef85d112d62b445f18bdb0f3217bc407928b01721f9a67ac5af10692b4609387db06520c7c0818ffd0b8e14242b68a4b29622b4255acab505dd316e62d8be48e8319cc3a04c618eca4cfa62dc4df17dd13c637884f109392b460ac83ff236651e251fc78f0f325bac6df4a05837e5bc24c3cbf325c22faa4bdc07b23ad13160df8c6088d711ac26249158df6210a2bfc78f2502176a253c4a70dda1096212855d023e0e144e583bb08de05843e482a50afe175c2ed85850e7e4f3c8c9457f8f92047c4b9897723de241c4b894c5031a0c1c3f5837b00a2192c8508914884b1574b4d83852d161e0408f89cb077605843e485cf130e175c8cb85db0b0a15fc8c988cd12e2242449d87eb060e109430d864903fe25ea4c3c97312ee47bc48389711b4125ae05f85d1030a06ba499d1972c5123f640a85af2b62474441a4897916e24ca409c5ab0a291c4e287850d05b11bb605c80bf175919b65e88c45177d16e6b1697288a5b02148eb41e98d42114a05fd6570a5a17440d383b1030a02fc39587130aba07a464488732b6225cc8f7880518b6531438e8cf518d107a629681a7017e15745ba95b112e625dc8f78971100a2d84a628b63104607a4a04452dacae14b405f85d1034e0ec40c2872b0e2621cc2ae871d07320adc96b8cf507a614fc19c85b9177e2f8c5058a0718922b6cb338bdb01d2531a2dcc1650b722f1462f8c0c8b731c7442e85a50b2e4b5c3ec87c30a8a04542ae85b92b6225cc8f780b9030e426c56845b9948229145d392ff280e1bb470a8c008a5b201405f43fb8aba19cc6d484df12ee0fec98544a58f1e149424c8491069f454c4169184819b033444b432d83da0a7a098c92f131502fe05f816d10460e3c1b78131065a14242e191e92e1504c61c7955305a605b4411962d0b8e0cb428480c10b4e1efc1f38130865b069c1d896b5001507a63c7879901822db2098c46d1b9503062e3816d0a12043c9238524817f069c2ae80bf16c62dc40608b750b5e56c440a897312ea47bc94a94c516c204c45b48c530dae40045b6413181722d7a060d38d16c253148f78aaf12e6465c5b640bf83d204c406080bf065a2f8c5eb8bbf24aa1f246ea432d8aba0d3c92a80050f1e0dfc4ce961d065a2f121a7cbd1181a5314196c4dd20d9)))) (q (q (ReplayFast.packedGroup 6 0x1e241cc844b068e0c2c3c4844f25f60a6c04f81bd006e08c442985fd2502036423687889e671cc49d840f39f3603ca798cf311f251e2601b83110fe6195c11886ab0bf618cc31783a505ea022c00b82d888db053409a92fb061608c4210844f10a6185c319862f109e11b43c486cd1e6300cc7a446cd9e623d5c7a186cc9e6303bc45d893707e6144c82b4789806a072446d88b701de3d840fb8f6c88db18cc3c48f93006211b2429c7f30cae1a9c42787788f13185c3198f930392236c45b80ef08db3da40fb8f5e86170c4497d87f30cae08c41df830b068e04d40a5814d08da099415887890d5a1a9c210844f0896185c31783a5109e0bd416c80d910a63ccc84f8f470392235446d88ed116e03bc7988f5988f23e0a798cf311ec6495c7bf4f47a0963d0e23c8f949e6704d47cc8f590392235446d88ed116e03bc7b28f8724ae3cca429d0391e8e214c82490511eae144c01980f290a7214c7a18f59806200d47be4f438392235446e88ed126a0fc47a1925722ed214e7b290af10a642ca7a3d09f1eb2072446a88dd11be23b449a889907e242c435b82450dba02544168f469eb3427c82586cd87e224d44cd86cd22824132366d0550d9a3d628a0c72f2761427e820904b00663d6a820c031006a3e0281cd2a920823dce81c8031006a3dca81ccf55006640e2820d09f039241047aa86cd2071427e46a88dd12da24d41f89145213e41e48a0872f0d724942954cf75207a450c8af885380621b3628980f288db00dc32b961b2c220b043b68789074a214c23686cd01161aac00b862f152d1b363c486932bfa0b6417a86cd188a475caa496fb0f811b368dd96fb25521f02236c5450d9a165423694908f131e0c3c482f4a5f70c54aa652f99ee2015ca1d80d686171fcc01b809f04b609d452885c704e20c2c12b91f72d4e113cb13430b8b8e05b4185814b029a060a185c7f3011e113c225849d0b420db418583470796217296ec15108a2023a961d5db11b54af63148031231d4626017918900e14ace04a9257018a22bc47948eb91d623d4955c1df000e0912953c12f1f864a7e2d28198a53b0ebc39480d52ba1063608f818ca50f18c435552818aee490c013807b08a949e61cd8004a4e304bc06a926f82ce0662933c87b2ac5493e7fe80b329c548fe0ab94ff02a5489ea7e95512e2d163e2c2858ea4330ea4a1d520d8ba25a3c5d280e301722e6a079c0f3112e0fd2903c817097a21628f4c0dd01dd419e0fc820320cd4786791842f2291477e20b8458a3af008400980baa377007c00880baa36718eca5951b18aea15c428051a991ae06c2655c73f08622ff2651ccab194e1b5c6514d1b8cea346a8c4d615036146162ae9602a2a316d423084cf0dae55d42ec415b874e05cca4f91bb0a9a56b2070c15b02ae015c01c80e0a25f16d441a5121902e2194935511982fa5572862c6190c9610c439c867ca14318744c283f1213b24bc471509b8456421e0a68086a0eb0e9c0b985dd90461772836c4bd2a6140ce0b9882323624bf280cc55d0bb540062d281691bbd3fce2b885bd0bc5201e2bc88069fe3406481981ff201106560b381949f373e6c7a485131f25369640b8da49363172440e88408b030ac496087748a4f26a44d893bb25ca17642ed85810a4e12a27f5c5cd0b5a53c27e1c7db10c13e762de81ab0bcd3e460cf91949d8b208c42c4ec3885e0fc2712c9291c2f0e049be4e158ae221b42f34dfda98a4af4b864ab5956a0bca0c5c1650706062a6e5c1270fa6372a48ac5c71229375643787cf2a71372e19b831e9b8b4bfcb964dbf8d2e1a2c97f4da18b5e17626ccd3c12c393626433967c9b0705b4b4f47e98ac21fa2409c553102522ce2ae88b29ae315dcb434d558ea64862125c1bb0495122e2e1848a9a2b1584985437987ca0de2686c5c92939315608c9450969f1724a4b4b4b8aae54a2582c5b52cb12b963e7886f26850fdea5b885e82770fdcaa892730ad202bc07480ff2486562409d47e388da1b3212ac2550fc62b9257dc84d0dee4d523f1c3a52755095612a96dc8ddb17648cb86ec84ab4e2c5a580bf04aa2bec58287cf169e1f3c41183a510c2563c38485af0f9e171c0b6882315a25ad439387230fc617648cb84d70a42303a3f1c57912e647bc9dd8ba9232616345d989f72cca2ebc029810306864b44057880905ee1f8c9044c2f8f9e2d3e3948ad6969709540d3944a960b02e45dd4afb91862b9605f96b517752b5e1d294fa957f49f41db858f8b1e5514490479b8d3e202a11ec68d04791e4e345880a84ab09540c285d1076206ba2dcd2e52b61162e2af95548a2f22f498b91ef12ee145a12ac1850ba206bcb5a825500150d7e2d785ab1c4909560b68823071e0dbc12a955305a658b42e38ad1021e0d7c06087bf0b7114b697292870a2f56ec2c29402887f157c56d433380da50a2196c55f2b610b5e1ce832d05ad047640b91c12a0e1c9c5a540bf82c2205c5728189017e172425385d1030a06bc081811d0aee10fc7fe812706520cccb238a0523ae2d3c03d8081004e02b404e82c12d9e3a1a21fc11d25c2040c40b843f084a2f244ff8a03232e2d3c4b98bcd23de256c0898463169a2e4a231c33f0a5910fe2128bbe823b205c2e4855d087e16b42eb897312ea25dc8f7890f128e1a0c49f879b02ca0e0c4ad8535023a) (q (ReplayFast.packedGroup 6 0x28a45128817014e3074431852729a5029e05386e11836174c40b8fa917923e244a78c190aba175c4ba8977128e25c42129409170e1e3c1d788610e52303c25385c909ae301442184610d9e1202053c5d3102e3ea45e48f89129e306429f854d0a8a15243e78c1d0aba175c4bb897128121e3c2128b87075e1fec42684a70b92059c42191cb1f32029c36080d508e11fee7d48bc90f9e30743708c1b129e30647c4855d0bae25dc4b894090f1e1f0ca1f8bf90a9214fc2e98817145228941d7885d08261ca439187fb15f613f46da505182e642ba370c5d3102e3ea45e48f89129e30645148a2510ca41443e786e1183a15742eb897712e251fca045051a7d6174a7d4c5d3145228945da85c902393e262e9894f183216b485845d39f52306c4a78c19183e16bc2058bdb213e0dd45da85d312ea25fc94a8929160a30143768b87145228947c48327077a0a945cf4f89825e0eac3ed831d06420b340f58f888ddb0e0c95a45d38bb2174c37684dd17f21ca42728c049f533ea45c38167129e307c5148a2508162f6c84f812f075a06649278bb49f53253c60c8fa90e3a45e24a7d051183e219c40b894f170e17442538c0501c630743d8924aa0a348dc1ba894f170e414493d8b6ca0a320a44a78b8720a230740d4804ea40f13b4a3850b3a82e2ed228ec7cf10da147243cc8790b764ee2858c4a7180942be1d191c4929f42cc60e92a117921f248588c1b215e2fe4998894f240d42be858819f0b7a4a84918856f215e4cd460f50af9836059c8578bdb260e0e9c41185470a9a065425e8860a40f42c460d819f02ce16f49509207094e307c8578bdb260e0e9c41185410a8e15340ca88612736169c2f280bd0e12303c22f84cb0959481e8598c1d25422f240cf90b118361f2499889bf252a059c2de8c0524a2307c99a8867240d4946582923788162f6a858d237183e21c42f3853f0a8252847c88bdb06fe0dd48585237833e059c2de84a727ce21ec903c53b0a7e15049038190a43b087404552118ae2179e2de819f0bcd42ce95087cf10da52845ed917b2166307a8bdc86d0f9e4a228bcc86b1efa0eac43587cf25aa307c76290b317b545de348881f2c6942c643883af227d42be8588c05160a42bc4ed50b1979242cc60e87c9213e45dc9988bf924624a648585177939242be49490aea1670dd484f904b0b7a2db470a927b2163067c5c350af9c2e2f2284fcbc9183242bc70b85af1452289448f892723de4b94a6295b12e1a2e1c2a88c1d29b2427c60d4d818b5e157c6c08e16a15f30645e48e17124e4b94ad8970d0abe30741a18b6c906f0eac41b509f8bb21bb4265929ca0a341c48288beaa0e328a45128bb5034e3ec405980ad255941468258c190af228a4512810329ba4f2c1a1928f1836307c5c385af20e22f2409393ad17b605941c1837513860ee41529050a0e30d0c2bc8103251e2e1c9e58c1f14522894a6e8c1b209630641c2840b17b6415ea62881506ea47bc977505584aa3172828d72b173d41361d593aaa09721b48235049875e50ea820c57328a540e60918fb182060d0c95f4fa9983a3e9e0b0804e9f3704bc7c8457f903a05b42bf4d8990f24b7a373c3a924e115fe24689b0894f129cb2b8bea894f15fc40b8a29144a129c60e88630a4f1e8c92544a78afe1ca4607871d18361c242538b870b12306426b85270e8e2e7c3738bc90def04bc54c46e7894e2e1c1d7943b16da162460c85650afe1c7460d8729181e135c2ed897712e2205ca04878f122a2ed22c4c19f1b11129e2bf871d18361ca460785cd094e306443391b9208e52345fc8b6d179210343398119070a581c63689bd0b124da2253c57f0e3a306c3948c0f0e12157426b84a70bb6149c212897312ee1d1c5e491ef262e2e7c9078b6d278e0454074895b26ae2f6a2bfc817145228943738beb23822f2437b886710c6306460e857f084a2e1a2bfca251452205c8e08bc90dee219c60c8863183a1f242ae8865183617240b383af10c23e643ea87d901aa469c607884309ae15fa37bc817144a28a42e492d50faa1f648d388408dcf205c2e488690dee1b9c42046f7902e21a437b935525a93e66a9888609f2b1b4c5e44f93912623ca43bc57110ed3e2605880b7004d3e1e26795eb1fd625ca7c1c3dd20e13e067d88fc69eff48dc4d24f7d8f9e217a2f9c5ed0be649940e44f6dab16149497a84990ad252ca7b4c50b0a1a166c2ce962a9ecb2db45cf806d17f13d8e31884069ec31adc9084f5f88f210ac1f848538856214a7adc44508013d66476898290a71894018885313013d5e2899241243a1e7a4dcc78101ba26e27a4c5410626019249ccf431fa60d2c1ab8fa6920723c48fd890312713d1e09a91e89e870d2c1a88fa89e631144a05406580ce07cc032854e90a72374289943081e709f413f80f28f13112c94346cd8c9e07dc8134657899213ea00ac015001a022a079d2fb0fe6195c11880f324c61d8c14d83a524b511b67d981f71f410c2e00a800d010d03ce18892fb0fe608c401b830b053606f404f8399068e04d40a5814d0f1211b4210844f0896214c2fe86170c6618bc940884f01b203cc36681c52082236c45b80ef1f123d647c046cd9e621b3482540f39e863cc47ad80f320953d0e0e288dd11be24d444c904107e245c48bd914122f111b618887f30462) (ReplayFast.packedGroup 6 0xa4495937702065accb3f898f00f62894a7b8121096a139cb4a8182896b292c19f912d020613ec057802707ff183c16c8ab485f737c40718cd681f72dfc0718be680f7040ca80402980f606a4081857302aa048c08985bd208e21d4438904b0ba20bec1bf884b005206e402081830f2e19b40af85fd2c92076405c80fb16264dc454740fb912a27b2014c1a900f6040cb5485bd208e0bec425809d26ee24ac2b9815510a204949df80fb10e24cd4825904100520a240c183ff0b46132425a865f09f602d405c96208cbf06a42b98155024a50f4b2480432d6d12d60de8cc1283e537c17a82570c120b62014c1a900f6040cb5485bd208e0bec425809d26ee15cc0aa812310a2049407d88712096410432f80290d5a57fc27484b48cbf02d427396a5096b035c14d4029835241049bb807b0ae603ec0818155024a411c17d88750b7a24ac09196a9109602740898871266a412c09a802909f6035ca1e964900861b02014c5bd0ba213a44928029144e1c0a014c7ab096a267c0f996a50c0600a416c865f15f61aba25ac4b5112b2bec7db47ab912a1eac6544895933e07ccb528603005202cc16c8d090cbd1eae69396c91a41197e7b5902121c635f485c44b58d5e328c871437d9092027425a85a685f706a403d857302064efca7780fb26ee16f4495904710e24cd482590410306169443082fb2b8e010c02080b506fa116458a437da83e195417a8c670d4d0bee0d4807b020653bc2de81830b4a21840b5857302aa04949bb904710e2412c8208d830f2e0bec3c782f50372530c2fe964903b202e458a42fba6ee06a42b9810302aa04942de81831b06054c09a8faf1e963edc7dc8ee301ba0ba401580ef1f1a22dc10380a391b6513203dca2301d216f40d4818302d605a451180e9035241043d5808101464ddc2de892b088e49d4918807b0842412c8238871226a21d42b99335026a17440c1859f1b0602ec32f8a271f6e0bec5da837d1f663ebc1a58bd286fb432486c90b721ba187401991e91176225449b891907e20df407186d7184d2ed6b448fb485f7360c0b3859f2d1a2e7c7c08faf1f6a051c17d92291f3d2e7e0b38a7914ee47525c3c67717fd2db60928ef495f7038c69547ab8352411c2b980372d42022c092805d00b6394c3d5854e95b75cbc2d340a380ae16f404584e90306028c0b380d6945306a48208057020616f4059966b015a022c27480d6944706a40818f4a8cbf06a48208103144a292c2de818302d216940569377208e15cc99a904b10a2288c32f96b704be051c2fe9660944f414c7c54a258922111c201d4fd0805288e428829b2bf65a924a7ca9b28e5197e2b990470352410432f884f0a9e1104996465f90c20a7c32f95428f57213c426829e8d83411c360866d10a2199a3cbccc122da19b21ffc1030ae606a48238a4b2cbe1e5c42886670f56055433683ff244d1eae2de85732c72292c0d4894f20811e5e2de934d0f5615cc0d4965f2c72292c08190410f2e253e2488c968f2f06a42b994ef02aa2184b9286c18242049433696b703760a5a336c5bd0b71199e0dd81bd053516e60908dde8b532124b8044b58d8a12d42384599809e2de2253c6a90d4e1f4c92c440b881646648a5872d2299102e8a791570e7245721e7c12706764c8499e853f2e3d0e36a8e83f0849f009c0bb824e85731d548bb41cf843657fa0c9c14f028a153a01cc14b007208ac7b841618816001203fc07f020e073c336412d800a029c5f596f5014e2fac0968875183104b600280a717d60f3c60f8161057230745b685651452289456d8b87071a05cc0ce91a1032604b43fd81830b32027c01380b317690f3e0b082b9183a0f3c5e48b6d000a029c5f58a29144a21fc60c84a7180a4dac5c3838d0ff656a20b0c005014e2fac0b08b87071a06740ca931d20650586074800502c24d5c2d48c1e82c30ae460e80a717d602fc0b045a9800a029c5f580e9057230741e78bc916da04642b28a23144e4dcc2d485bd0b8e306460295bb189625d44bb87970f22251c4b8931710e6581c0a08c1b0cce19cc01584dd0dae56f21ebc10315690f3e8598004872313742ec42b9814e2fac9488004834316e44ec4189864a55b20b0c1ab183100160028c19014e2fac43a8bb507320abc0d583d681c32214aad4005976a029c5f586c1034221bc60e8005183e5c340538beb02c22e1c36081a110de30742ae80e1183625dc4b88189079e0f2c15c8b9f1bae2f243ed812f064209e40cb418992ee25c40b08b87014e2fac36081a110de30742ae80e1033a307460d80a717d60f441c883391792375c5cf4161814e2fac0c48b6d06761b040d0886f183a00140b083d1055e2ed20c4cbdb02ca029c5f586c1034221bc60e8005183e2b7c1c38bc9176a0abc0c483908d83029c1cc8bea8343029c5f58a29144a001460f85af129e2e1c0d08b6d2b762f6c0538beb12e647bc5da94c517920c94b8341a18676069c1ea40e197b603845b686c10342307a4a7c39b033a059ca5781830ff7042c88c41a1814e2fac0d08b870dc30e6c43992d70a9a4c020d0c0a717d621cc0b28adf070e3e52070c0a717d621cc5148a25067603843708b8681c30e6c0d081232a12065c981853f01c11b860538beb20e230743608c1f17b621cc6fe8f948d8328a451296c08a4f21bca9640a78ba6))) (q (ReplayFast.packedGroup 6 0x380e22785008d0b1f44342880a9bff18bc6f64a29805e28a26fec01b004a04ccb584df98f9e15d46df880a9bef41cc10290609be3040c5024ded8f9e3df4a99885a8a4f1f3c2934deb80da4fd26efc4eb29f136d631787c10c07180c3554d8f87d63c926bec06b02b90dae0b2836a9a87170440b95e09a4f4c64ab74d258c5a1d2c37f4d118d7a1d443804d09888a2492675c491224d1286250896699c3205c2d34cdb8c6252ca66bc54f062a48a2669c64b19a53356325820119a719f483491f09973010c9239490995325b43864ca3806e026cb5082811922139405d4c9f8066490264bc059028e021a648c27d25f13236194922898cf111c20180889897085c9954c438c6210160218405240a488a60fc76324b9307601d900c912f00f4a8a481b912e03da04ec7030e02172440d809c9373144c01989b898371f246884c19ada244fa53ec16714f91176a71845c981f20a47d34c058f92310c4694bf981d22fae2de819f2b452f6e08c93fe979306a48204bb5aa3606c25cfc569011d2c56a2e854e95ff1724a214afb8f9e21ac8bb8802956b2064a494a918f3251923dbc56b0f6e0cf488e43f7ab260fda546c57906860562540c5610f325592293c399068a15e429347a38f46535253ec19b268929d60cd903894e7043c9014a7182ca2b7a537c631100529b63e78c8d1c2929a60df81bb063128a630e8ec2944f05cc41183a706dd288e32786b92555267e90d88ed23e217c44d249378a7a152c2a18e21045e110c3544925845a1aa244ac19b03211eae05f80e28f2f18b437e46eba2ee1dca2b9c3af01aa21842d085a50992152c0cc43ffa9c60a24ad24257a7ee175a054d1f70d8602a412b43cf8682546202ec1a7079d00a61bf9122801b00a4825904710e221d4006805d0ae606a482086eb02064ddc2de967f02aa0b041ff80b3145213ec0c18d71088244cc2cf92290a9e213c42682a08053412c02e81a92092040c2de812500522a3454794df196900a6825904710e221d4006802900ba15cc0d490410dd64ddc2de93350a9624ac51c8be1185628f46138c0b179e225458285b509f653f44e78729239214140b046eb820606a42b980b9058259fc4c794f7024228e451e94788d830dd46b0466d870a0e0c6c7437d837e06f41b9405d86fa00a4006904710ea21c42b981a9266a412c824804f26ee06a42de892b054619b402e8cf329fa1b043cc8cea80bb040c0d4857301720b04b3f898f29ee048402e8a6d28f11b066648cf319de32ec670838106ea19cca00466d8b7a06a49188a7d14fe22521bec029001a411c43a88710ae606a499a85bd2082174423980e306fa292cb2f81052dd61e3c31d8c9702aa048c49594fd244e5acc3368a89152229d4534838106ea34ea1bec1a906fa00342b993350b7a412c495937702060ffcb3f807b04420cfc0908c9087ff040c006904710ea21c40d482c10e524ae42d185a507fe53bc9df886104fa13221ffc1032572168c0d480b3208213a4514923901150df682385d101c611cc014800d10ea21c42b981a9266a16f4825904109f60ffc1be81032cfe35c4160904915262a44a6f437d8352411c820904b0b7a15cc99a887110ea003401485d101c61bac1be87c909961b040d490472082412c2de8573266a21c443a800d0052174407183ff08e613ec081967f1ae20b048248a831502537a1bec47309f641241be46eba09206a4823887110ea0034239904109f61744071866d8b7a06a49bb866c87ff11cc0d4904109f6174407185bd0246049c1ff866d94e229cc44a43ff824611cc0d4904109f6174407184cb0b7a0df433687c902460ffc360c5b10dae234c3cc93d3137d0df61be8a89112919b65418a8111290ffe5498a9111290bee23d872d086500a600681a92082132c823887510e215cc99a85bd209617444959377020619b41ff80b301724ae4b3580ad0d8205a4b4a80290dd61eac5808df91b7a365466a8895004e5c5c3e484fb0f2e0bec9988729083a14142d991c913791eae37586c10cea0a8c0718a7919be32e444a86d70f921e5c2b096cc8dd729dc0718afe87ff0ffc823466da6ee06a42de892b001a411c43a88710ae64cd48258b1116261eac05c82c12cfe263c37581210cda246640f82d88f57040c5888b13112a1eac5d68df71bda53f46ff83eb1c06381436b8b131622040c49594df29da005ca7b8a271a4e19dc8b9489582065acc6b894df05811eae356822d045e054a3cbcdeb01c6334a360cdf501c6336a32fc04f16f50df6545804f16a50176560804f14dd00a61be8c9e801b040c014904710ea21c42b981a9266a412c820800d1ae253dc09281552d4201740c8865f175a02e495c84fb0b3e168c264884d16d9197e0d486c10f2e2dda1ffc875175900362b981a9208e41042de887110ea00a4006810326ee24ac99a904b0cbe0cfcb59967f131e01ec8968121144a009c52583fe8cbf040c2de81a90cbe5b3c05992b92cd605a4360879714d229ac0134797835248340278d428d830a94613804f1715197e08185d1175a02cc05c92b9173e12d65f380e317e10df669380e31a490036056800d2d660076b678bac801b026c057816b0042007c00e800d020613ec32f91cd10920df46ef84b52d51197e081854b277e12d6b3f80148053411c438857303524cd42de904b2082) (q (ReplayFast.packedGroup 6 0x16bc4ba9295160a20d459b86cf0b7e13fc24e4c6d8b8631b425781f129623c3c5338f9186ea456a636c511095e07c41f185c31f2220541ba810f0a4a1e3c7d38c6d22513e9e9458d649f232d441fd8b2a98db31b41f191750c1e17f4a2f82df05d23e14880904f0066037496181c898db0f8c8ba86270c56462c174904e8b230464636412d902a17342308590814f285c50889d11442103400684af0b9a029c0cf93271bfa0ebc7c885410226179c4f38a3d146a04b450186731f4d029e00685bd095e288480383e70a16205c2d3815f13ce10341f1856313da0e0c96d88cd12e224fc51e8a352af619cc26a80e9086614a49b38513014d274650889d11f16412c838c82915fe068a825c00d200f279c52296d513d93e2e4388d8893a3285c51789d1144211cc50884af09f2156ca828975252a16b47c58a45102a0dd44198a3d0f1e29141f1879914a605827c5cf8b14793fee097926e9f17134cb2288651f1627b24e8c9d11439294e0878a529f83021c22a4f438ad2597a761c3ad254d37f62b3965e83d30f8c1f2856f09ea07a26c4d5ef0bcd35662a991d296373f4c7a18fc0895f12bc19e84af13f629664378a4c895f12bc5084a4d87325c1a4dac7ef02c1216e26b8bfc8f3f21bc7be46ed84fe216a257c4af0dda15c43cf89b514b2299c6c48a4e936b1bb44da800d05f215c458d479f8dda15c44da879f14b2293458dc7cf1bf929361c181651ff6044c5264a59801a1bb637684af14be26d43cf964115aa047c0b2838327962d44526c37524f926d637684af14ea1ffc52f4911854a0ed23cfc6ed150e12bc0068a488ddb288452686ed0f3e24449e58a9292231bb4b2d811312b647bc4b9919707c6292c0b0479facb6044c3ef89ed0b5e0dd440a838302ca256c46591ef12224a544b992ef06b20d6c41a92c9232e17643c086b70c42133c3cf89b50db51bb652684af1442292452c83750b5e1bb46ac90710bb129662578a4d149205941c183e314ce2c6c8038a5b2a964eac08f83ab149d29362578a211d862934a2d8a66949b16bc76187cf0a42296c8398975252a29348258a62949b2c1452680b914b141ce6ac88c120e3295c26584d72a8e298a58dca2109ae2c6c5314ec38246596a58dca2109a6132c58d954716550cd619a8ec2895f41c41ba927b095e27b2838c4af0f9e04d4012801b20e204cc6fe8faf0ad641cc1c093af15262d445a1909f82ca1fba839d3af15c141c68268a44895f12bc834d64514892aee1d693aa895f1ffc5178375144212bc2d98815232e25d494a88350d9e2aec3ff87cf2072280c72d857509fe4104830ca35160a2872820c3e307ce171c24e50398f9e412a55dca21095e1ffc81c8d8106ea156470b892112464a5498b8e072ade144c8208abaa09721ac96c504187c602e48a48b3310d655fc5a35039870204643ff8a21095e14142e6964516a2509c2d59197256e01ac4b9897f120e24a45de83bb054602e459c846106a60bfc0ed81fd15520d0485547ff8ae221b42f344af8ffe48443ff9039095e59145a144af967a59543e78d812b622b4c4b9812f1cb649ac1d693bb0aea1694a898b1f03321c2426984ae8fff40e43e7886310d621b45a18b3f167a59541ba8d812b622b4c4bf8e5b12521ffc76188cf154140e62b5965ea043208c806c5bd02da2b427fdc7d31f5d3fd6416847a9f73234c3cc89bf1f6b4a547034a918aba2a421ebc3e30c1e0cec52583d6821315b40844faf8ae25ac2769c3e31495396e09796b09a9f16742a747118d62189436c91fd20891c3e38785f10e211b9637786e4969f247447a48958c3610bc64f487b8ae221b4401425984b2307243bc491080513ce08c95c1263257ca273c69f0ee9116e77981fd2015068e5de8867177a116c27981a322f616ec5af8bbb033e179c08c87c90aca1664afc85e90a8205840c88505017a21dc5dc867310f6139c5d985cd081a31b243dc5e70a82067c0c885bb0bd2556406a84fa90ef57e40b085050b7617a4265859924ce556c5d98bb10b9a103423095c489e7353c5d4445b9cb606ac5bc8e5b1a9e2ef42e881a908b62ee49db887b10ee13cc44a487793ee27ec43b44f3a63e13cc2b38b4e88b73ebc22d8ba88b0b219c8dc445b8ba21f7c3958bad0b9e16ec08f87c910ce205c44a8b5f2372159422d8baf0ce64cc49348ed3137a26fc63691ef0d06523c9258423232605843c785850a29306e60d89229f5f4ebc5dd4e5b977a4d1c5de8d4f250616ec2e88b7916be22545d4937b022a173c9418bbb0b3213cc2738bb9176619cc2068c6d10ce396a6a7d48d1779116e40b8d4e87f3116c22b83f924852ad63d48ab49f5304643e49607288a51d27d3c50518d93e7e2e18523820a5bac2b6819b02ce4d6c94741098212148a7c5c0bf1fe93e26295895a910321ac369479b8ae222043cd4f6b9f164d4202ec39500b93c965bc88959e4a2ec22c8c5912afd174e09188948b332ebc7c4856f1ed64cd42de95590e5648c43818bb1295627dc4fd8bbd0b7a2eb42cc81671f9a21b41d78bbb264a4d6c7fd85d28b3316f42cc8e1517753e5624d89849f17126c8224f89a95a2ee27b5cbaf1e9715bc43a8f9c9e4b038c5dd4ec3825e1f4ca4a4e53875a544a00fc019003e035c33340459ace5154b268631008a449c22284f30d5138165d884d9175d) (ReplayFast.packedGroup 6 0x6ac6fe888501c217a43e084cb23ae4794355837902c2285c33c8a450f323fda1bcca9d15422a7c5408aa8860b0c141bc40a7860a0624053800501c60f6c6e78b3287b706ac0708a1c860b029c05f8189060a0d24012860f05b200144398fc507b60d2c7ef43dba6ba0012182c189100a00120c4c189146906b640a8de2831328840d684d7014e02fc0c78005203225cc8f7830513ce135c80c897323de58741bf818913f506b60d68379814e038cb2841ad800a12bc6fe818f0c1e17f41bc87c1035a21d41ed44f1967e1e645ab43db9bfa06ac2de83e30026006c7f6955903e23f447fc8339011a3bac7b2842f07af1e645954379acae00120d6d0e90009063e00284af034e0d2430780250bfa017416c8103267a0f5c2e48869102e5bcc99d8c1d06765a4a053c9ed014e1b8400240a7800a063c0d284af000a063c6fe860f0bfa2a2c54181ad15261f043cc80a714f607c433988752315029e0d59231014d06b654584af000a063c0d585bd10fe55640f88c81035616f443f955914f619cc0d68a490026006c535808d1e55063e4f68005033a063c1cd89a7095e17f430286a7000a5914278839b26020f6c1a480250c1e0e4c16c83b107c6004c00d8087287a13fc82091ed06f245ac87f834b22950de669591d906f113c630585fd0dfa104605c86fe87b700140ce9358831f298400240a794fe2a2c305860f0bfa37f454987c10dfa2a0c3cc8f4e800b063c00285f5014e28441ed8a2f254227b21edc3e307ca038cb28856f143a48c427781a908aa35f44f3418f800a17d40538a11031e038cb288a03253228742c28a44831f280c50880a709e200144f6818f12424a54517819f2c8a48c48308a44831f385c5178a450b1227b2002c4f10bea029c5088a210aba001427a818f2092176c4b989ed23de0c16a628a02831f13d42ae85db12e647bc0c792db298a293a0c7c55d0bb610840c78f430af5063e4ba929507b6004c0128021003616ac0c78533060a5a34b228ae0860b16ac282897f125225dc98b897112e6241c2ae85cd0f920e04b03811928ea55bc4b092b707760c141818209082211a61a98469111515ee5698a8314b659146c08b42800b029c56289e70bea15745088a2109e213d42ed897323de4b6c00244f589ae28d2002c9ed20d217d450880a706ea20541a483e3000913c650880a70bea13c427a834907c615ec8908a45102a0dd4002d28b0f1e1e6427b80048af728442fa84f513da303c5228aff13f513d627a80a703d228ba27ac57b014d13c62fa80a7142213d4278857ba00628ba278c1e915aa297c2b283e307ce15ec5a885c909e22ccc2b2857b16a2038cb228a868af71f241f18e17124625c4a0488d30f1e13dc59e44f5814e284427a8a028a672924b228a6689ef15a4af244f59e860d2427a892725ca465c00244f58692001470b810920d227b20f4c3e300260f9400d856f03d213d47e044358aee58fa084c381213d029e50884af144227440538109086a13dc2998b49164e156c7698a651b5225cc8f792db2c8a2a3a299c4351da628444e880a7021210d429986688a6f2a1c0718b328a67288425784f70aba135c2ed8a21095e13dc4b9897723de25c42998a570af614dc997457b92b6591452445338b824b6c1fd86f689ef2c8c5a98b470ac2134c7698a630bb625cc8f792db2c8a2a2a21ac0a713a21b4459d84f70bea22cc25781f1144217341f1853316462d1c59f8b35081a141446085ab28c20fac8e9897312ee45bc3f0893f0cf2258488d8435154604dc19f8a628a67029c4e886d1167613dc50881090bea22cc25781f1102e14cc384857b142d1bdeb228a7a8af70f8c339916f0df61bdc06883eb12ee25c48e0857b15a51bde00980250042006c59788c1238225dc56789710af71f249974533895e1bdc59d84f7116607c451083e300260094010801b0a6619cc8b7918110a221348b5838307021bec4f08a7f165e2b3c4608e5b12f215ec4d6920f0e8e2a7a4f0c0d12996539a37dcdad167914ce25786f7167613dc5108b21163e2c6446085ab08c225cc9dd94c90a6646145908b1f118225e44d68ab30e8e2a744ba89470b560ab4240873b21be214442690db07060e0453d8acd1cb6483c2bd46f7967613dc0f88a21230635943398675163e2c6454e88c10b5611844ba894715660ab4870873b09011b464e880a7021217141f183e709fe127437d89fa8cd3029c51745f5895e28f217dc4d7118225dc49f8975128e16ac2ad840d08c20fac17d8d0a8213029c25789d103e2284451083db110e042437b8c6d16922784593835f16b22d0426b8d2f102a0dd44ba9295259220d43ce87950da22b047c886770cd21cec55285f5039623540e282ad204931b630785fd014e12bc50889d1110e04243e081f118da35945a8964b167931b630785fd014e28842578a1113a2221c08486f70f8207c41f184d718da2cac5a18673118245d48c589770a263e14081956714cd31b651084af14222744053888702121bdc26b88b303e20dd42d785d512ea4a549648799163e19cc8ad46f796462d4c5a38b57167e134c46087991f6a25d2084c4af14420f8c6368b2316a62d1c5ab84d306ea16bc6978975252a4b243c7810914c649ec6c0843715162f3437b8aa298db12bc51083e307ce31b45a48b2716b2135c697881506ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c01681c311ba229c5628e3711be25bc46a921b0c3e43e47408293130a398208bc3cb022e38b2314c47309221b8473c44278bc23a1208bce6f084e045a271c7551ce6086c35687fd1d09138601682030386235c47c88d5243639cc6a68e610436196c2588e7f0e620aaa258c62d0ec21aa208bc02d0406070c46f896f11ba255445385d11c56140c28485930a7639ec2f181171cfa12c4210842b1cf2010c7b144b19ce61ff401682030386235c47c88dd114e2b140388e37009a398410d865b052658147408e7f0e5e0aaa08bc203005a187c39f8431158a19f434084e100e201d427186450c92191c2b28461022e24ec4a884b0879738b401680f51ce618a41e581f5045a084c0e18e7d1cc2237c4b784271cf643141348e7e884f109c7424629805a1cac3788e7f0c4a18a473e82070386237c4b78e850eb61dc47408e7b0c8a4692314c5930a761db43b785e287973a142138e2d005a0f2c0e18e7b0b36150c46a88dd2436229c2f28e370986012c5ce8ba309aa01c22f2c28104f23a049a88e60884f178472843cb9c5a39cc2a1853b040e07e473e8e610ffa1ab432d85e481eb109c3b28e85079607d407a8e2d040e19fc73e45e59916115207ac3cb03ea03d47428765084e39cc2c9853b05821db43b88e7d0bca07ec0a695251cc10f2e2138e73079600b448b8e2c87973a143b284271ce618a44a78e7d0dfe0b0411582131c5a0f2c730476791c6235ca2646ff9d0a109c3b386fe929f08b433f4629966603d2247c50912b903d673984271326084c730822d1cfa253c71680f50c5200b42478f95231d264e2478b90929f123c2138e73122f08ac5c8448f891e3a143b280f50f1e109c2ce859303ea210c3b382c08cff1db4160448f81ea123c33f8e7e91ff426c72846ff9cfe03d433fcbbd105a39d2247ce73084e1d9474288ff1cfa2c7c3b388870e061f7c48b8473091e39e47398427129e03d43148993126a23744c892bd0cfe390c210842f0dfe38b24c9d22d14520fc47218e2d08421bfe115814b011d123e74284270ece245c3818b1f129e03d43148637091e1bfc73d86bd1d021cccb0c494f8c961914730827b1d01245e213859d0a8a07ecb578e6091ff1ff456e47f7885e29b23b2c427058e39ca07ac0f5084e2b3c7418e7301ea142474287f71072253a378c5930a761d9ca9e43cb9f2a5132163c3c91ca103d673f8e83084e0a8c739859f0b3a164c74287f707962eb417582df1cea390c73883710062260446a88db11fe22dc48b80f503460dd4360899323d21594a04935b1392067c4948dc3195d03d62ce859f1ce63a0c16f83711ce20bac7218e751d0a0f2c5d687f70a1203d41ba86c11aba264c6ad8c4923d103d61518e731d0a0f2c5d68e8305d60b7c7388e4301ba39d43fb850901de04d4a9080f506f60d2c1dd8923124e25c497291971af6388ca0487c5058d15860a68e50884f39bc73a8e73165e39f41028b9106722eb41d98e771d0a109c4288e80884f2cbc73e82050c3e39d47398b9106722eb40e288df12de226446d88b711aa23fc7428e2b0e6a191487e867b064e0cfc213878f05d60b7c7218e71006226bc06e8bbd06ea47a407a899318aa520a213ce851cea14247418427177a20b43cc8e7f1aea1d9473d842915c1109e2b08e851c56167428185090b2620a442181a30de2313c6ba8bcd1af204648cb942712e6109c1bc46f18842142437887652bae39ec2148e78935f20a441c89af1cfd2cbe73a8e851ce62cbc73081f7172208c419c8e2d175a00b41d98e7710a23a046a688e311ae070a599c82903452cbe73a8e7304362e441018e2d2a9a0c3473b83b3064a2eb2590c50d0a1618b49424b1f8a1200d4570c4091cf12b562ce85452d5d2b3e3b38e8492bb108421784311cf2257473d4ac5809601c2560c2931d012ace7218aa582fa3942480c0370a16143c04d8900954313ec8f68e7a953f193c85a8d8b0e19215e2848c32862315549b1430f861e0c446a743658a92215c260436386ca0d8a54ec4290dc129be2de955888031004a858a6e95271d8c7f146d583461b545dc4a8f8eba566a540c54d1e9129ee1d3903294db00bc85048858b662212370c0350dc129ae2b2956e9373189c4dc4a678c463d7a532c5ad1ab10fd631583f490f71f3c43d4a638d7a3492530c33b1be1297e4368a6c94b708c496e4a578c4e327a027c829009d293e1d58d3484470994111466784d64052055c0ab09a116fea02800485af199c16b44a58b7e1292524c6671c4d288608c93a693c305e4b4a49d189be34524bcc5652af5222e1ce9714910b155c988487f8abe364a2adc55b1b5121f63ee8dd090d3043c43e43f5806a0fd23a3c235029a08da37dc1ed06411bde2e385c324451b8631595a703611b46021840909325734a8a46778c4e3d5a334c6770cd23fc233bcdf7201119a60fb81fb218117d62678c128bd357dc5b745858a8e169a0aac577010205522bdc5fb283915ce983854d25f914ce1568c6a8a3f1ca42b944f5875e1ca406a83f70ae6211c7cc44af8f3214a21edc79902c10f5e29f92d486f31f2408c8960860b4b9c176851e83d30b841718524831f0f5c58f41898f9e21ac7624005800a282cb5a89fa81c319dc9e840a78f9e21aca5040058bea00142578a210c1e18142fe818f0312029c18285bd03d2) (ReplayFast.packedGroup 6 0x4d42599ce210d552af60b28abd29892cbe2fb9456964318cc3534b1f8e4e1f6456b4b1ba4fe40621ebc3d726652bc60ab81212d252b8617796930306005c6c14add97462e6c36b8ba692732e8c26e8b9a90072c6c49c8803069a3e8a56ac33b0672023a4bdc12512f52b3e2d0885509911e36169878c91cb18844724ac18b5e2c1426e8fca9567205c4318840954b144c417437390460dca510d317144203a4535466d8cda330c1c08cce95434c4c3f54a6d8a8a41b24e4c4bd033126e60b2838313860eda4d7c5750f9e21aca1149a9825e0ea4a724993aa2e4fec92548e18e5a4ec2037c06f11c24d424c8c61f040e463a4aec00526bd25567b095570555254664795790aa6156464a494f903e208496995c29283192c7bf480392723efa1abd13f06ae43d23d9c1bb037a0a621abc35721491d962b587650f66200a49dc8732b19245e0b28c5e92071f2478048ffa3a220ba41ccc6f0eea1d96318862f25cd1bfe2ac8160801f003c04546f3870244fa378c3ab227d192630c86b1297619ea314c7cf0ae2071c317880a8be70a4c84245e587060e146c8456187465392286c2f71072584a1aac50d0a120d52281c14d011d138e3188f5a89c3393476a85131d8d130e72f82051d5d12ee4168ed0893b07fc83e448f8a1a142ca9544458d72467c39a864511ea247438544278be6240c1234131807608948434117926a266c4c890170cf903d6098867c80e72a9473a80731cba167c2ce85091c8603d408b83751ce60b6c17483711d0620b473f826b0812356c2898e78822f045c0398e5d224a03d40398e5d1cea199c73f882d1d060ba473940f59ce6390c21380731cba0b6c738859d05d23a0c2c98843177a01cc07a8e5c884f390c0398e5d0a12102473c8e7305b60ba473889b91d05045e72181171ce50f2e2898160822f01cc72e859d0b260b6c17483391ce23a0c33388431cea01cc72e86671cfe20b45de80f58a1226e473c80b91e4d01ce5598e51022e38dc01880f51cfa0f2c0398e6103f6192c02895af038501ce0398e73029a54921e5ce7300e6053408b8e37006203d473e8e6f040a00dc0e188d5243641f473082192c49045e01880f51cfa187c0398e730a8614ec02b81171ca205341e58e6f040a070c46f896f006e2404a1094a303761084afa8e6121f218a40e08e810e56109cacd43cb8b3a151413e828110c1045e7398073022e3a0c02b80310a1200f4a74842111fe03d473e861f1cde08140e188df091e25bc73090f91581045e01880f51cfa187c0e488d5243601cc73981171cf21114730848f04560f2a247c0f51cfa192c0fd8073007a237c4b788d52436142473790ad1c6e123c2038421088e070439f8e7a891f17fc48043cb81ea39f432581fb079642b471b43cb80e600f41e58e72888b01cc01e8e730432016c2b080868383187c0fd864b0cf9045e01880f51cfa187c0e488dd126a236c45b88d5243601cc739851314ae108408b81f50432398432590ad1c6e0704163c037294507067398073043208ac07a81c10e8e394207acaa501ea390a08bc08f026a03da07ac0731ce608c407a8e7b089e158404740f5822e01cc28490051cf239cc11880f50382166c286854309960b1c737826d088a38dc26181610a263a0c3fc90a90f823a0437987372705111603980371ce608c41e5c5611ee10b1e07a80730a12401473c80350c56072446f889911ba24d40748e73058e015c2cf8593006e426c0c142c7899639e42cd85430b26130c1348e7f093a11e41f8914108423a043ab8aa0822f18bc741862d1cfe01cc28490051cf200d47398231022e113c04781350296390c4c0851311b622dc07b411780e614248028e790c5a18bc2c9859b093a39fc73d84791d0639fc2ce85931cea210c4168c0c80e713840398e7b1c5a0b1c71b804b0a86166c26183cb1cde39cc247822d022e00b40e18b9d174223742698af0858f38b41e58e6f04f239840fc802d097501ce1e58e6f1c5a00b403982791cc207e425d4073879639bc73982c71c5a38dc025848f079639bc3b78e73022e00b407a84e11ca2070c46e88a7088a39e4039842101721402039c02d0b3e166c2a1854700e61b8409a8473035e13f40cc827f099111163b7859b0a8611143188d0909fe195426444e19c5a07e473083cb15aa39ba247c48f1cf912ee0e188d524361792247ce2d005a0f2c73782070386237445388d52436123c038804b0bca38da1e5ce2d005a080c0e188d711f20f2c73d84bb217e3a0225dce2d079639ec01682030386237c4b788dd114e12ec73e861f0e7e10c433e8ac50c9638dc1498e60897738b41e58e7b005a080c0e188dd114e142432a84bb164206ec0088e61009a01c4210842b1ec639e225dce2d079639ec01682030386237449a80f50a12150c29d8e7f14ce39e43188043080e02e4b5143cb9c5a00b410181c311ae23e446e88a711aa486c26583cb0842123c73e84e1097638dc025806f0ac6140c2718e608a070a8c07a81c11c56140c85686530ca20774155811912c226a44a0826c897738b41e5848f1cfa13843aa8421022e12ec27f44e19c5a0f2c2478e7d0842138474043cb9c5a080c01681c311ba229c5628e37022e0f2c73e86290c9219fe3aa959a8c9339f4716802d0406070c46a921b1ce616747408d4d1cc201848e081ce8797)) (q (ReplayFast.packedGroup 6 0x3ee488983b7020633dc0a789211d8a480a349c20520850f0e0968ae51af204b43498ce9100a0f0c6618db28787038c1e14693976a30d43498ce322260ce4652806d15aa3c8a349ca85150e0e642098693127632ca53bcc230fbb038c603412d825a4ebc3ee48d182ca2342486ccf11bb633ea420ccc719951f7609688410fba323c53b8d09121a3f7c588927b17c12c4693d87ab17ad243609688410fba34246478a771fbe36943c7948d1a362c4c588890c9a371eac6de899d1b2934266478a770fdb1fb45b94a779b4a1e3c5ad8a77291a29e65c68b7d16f60e043e48e7c94ef20a453c8a772bc6068a67ecb81171a19cc5c54ce99ba6038c6f04c9584f64212420d047025a4f2c096884119663f7c6bd87ab1ad521064208fdf18462c0e3d58c069083205c2e48841107e18d45438a851b262a14543942c8fbb595c096c12d0fba411c5c447dd825a411c60380e3192a458461185791a4904b67ef812d160606ac5c4412d960604b47ef44758e061f748b0412d835630946108bdd1d76059460380e30b6a1b5cabf812d22c2273c8f78e0d298a11d470e8d091b6511d63e795351df618dc8d8914908ea454a1e1cda7070e0f0a64ccce907d633f262bc7992db12c0e6478b0318ae2e2c5c18c99171e0dfc36b91610e0627b45be89e9160a0e044ed8b7b1252104c467862d1c3e2dda64ccb83171e0edc4909295160a2df262bcc5701c6346c6cb8c9924f6379a6cbcd9707060e1457b8af51bca20dc5e64d9797be44fc94c8d969a37315c68d8e129dd70e0c5f14e1397c649ec5ba4d1b8dae458468d8e1307062f82709cbe1129a2c126cbc3ab1799315e5eb927b16d12c0e5bf8c8f17ce038c5f785bd18ae2fcc1bf8ebb0dae45845818dfb1b2e37041c38e129b2f15c46cb4e139c26366a6fdd1ed09f6454a581c37f0ade4e945818dc11b2f1f3c77d957c960700142da837f02ca0e1c0968d971bf62c0c20987db1df5315e5f9913f0dae458462b8dc11a371f3c2b88d1a98af55fc4e791ef2c3a53141d58c569da73a145b24ec5a52a1e3caca4d7983563f7a64acc25180e1b5c61047dd8fba2ef2647c1af1fbd32166428c3501c632523eecd790dae35aa37dc1fd201d0f1e3ee86fa87870f1c64783c323f10f1e7e39113078e4412742cb9700da2f92647cc8f227d344e54c8ba88f731ee46894e778412559a60dc11918360eda658cbbd11a632c2464c2a5119137466e88b1f0b8a469c8da95071cee545a2b0c71d179905ce0b985608fc71f8ca8b4e838d723a060268e238c9e077c6c5870a92231f24711489d9bae22744884aa18f9219d41528aa0956f0a9474043f9a76a0ef2041cab709de020c1fc4e81a62645fa73fc6651ffd39f61db889d233921de02188768dd721ac3754e7b8c9e1c3233bc0330ced39e65a895d29cef209cb4e48e18c32238273ac73327092a062a38a809c5b080486240a5851202924c8c3e51c590f5e43383d6904b00b44c8478d904a1e321aac62f06a918a6436862894cf00bc5334ceb808633aa6ffc5651f510276056809c80ff0cfc03f423d9bfe08f2375cb510dd5289601e8a2493c305b44f043798aca0de21ffc1bd07fd39ce5ba804f16b539c62518a9e9cdf0ebc209437da8ba0df2716c5fd0c1e38b26a1c8651a85253e1f283e71901104e4a7841291a30e0c468447ba60a11ea730c3ab238229a46ba4e5facda0e8e6ba8ad686fb05cc1d1837c9cbb48846ba4e5b8e3658d21bec37d29c920263e9832b101139462848c6f24290cce26c83329c9b158c6ad4e43837606f414b40b7816e0bc271bc10703a60bba716cb3d07ce5504002445d87ba3e4a03ac6812b3a01d218ec3a9063a0c8416681eb08b933261f5847c998f331c1f58cc89c57026c14d4e27870a4f3205bd3c305dd02c605880b728ba5392354c6310d5137fe0dd81b9046537de2ac8d5a9bb70fac6734dd18f5259b26e7c7db075a58f26e5c3af1b87065cad2800502e1065e1d7851f01aa15340cb4dad9e9a3f542898fdc9b07360c97e4da9902e52924a1c85f128621826c9d2d50dd24d526c8c85f10ba153494f4d83874e15349d04495891212542d34d7d829a3f7a11cd5b70389004600c8011011208e26bac729000a4b4a6b2d2ff29a5347e1528ba08a5714ac68f4cd199a20e046624807a7c2372cb2083ab1bfe201a6aec1e725fd20ee2dd94d510c6205c3d881c710f620ec1a0880c9ab74fccab74837865620da6acc7770bc21dd269ad1c11ca6250e40b888681c3038403688c7918e250a697c7d7063934ae33a8c6a9a4b1f3c68dcefb2a69345668d8dda92770af4377893a9a171954405474189aa1d02684c7db2a71330e1c3925287ab002c1ea43b58aba16bc40a8375076a24844918927252a25c497288350fd61ce42ea4807866e1f4c40347e3849a1f8a64fc8511fb50f4e15e83d2991f0f347e94c8b8c6618f44044c818992001211dc23b279208da639c249144d2ed60d38fde856f0adc49d436381560d8a070c56300da03821facbb507e931b67919043040e456a12bc55f04ad31ae3e491848c0717ec3014c5f809a192cacf4c4f8e960a6a619c2110cb631ca2f6c5eb0bda1c325a8c3e507ce13040024b47844e482240cc2d124690c462d883108b83170440c87a7107d2cf638f8005258101de2e6807682e3538c0b84b3ba436) (q (ReplayFast.packedGroup 6 0x189479185d1087a454c3538db70426235446f8ceb008625b44b7915b2266429440e8421089245945478f41133e325240ed1530ba2140427c872b0eba127c8d691648d4f410c7918c6d03f21dbc84284fd04f209ec13b83f688931cb48774213a292454c2e88f230c4a06c446f896f08921404210821323111126395876f0eba456c8b2842f21dd10f68218f231d7a132c41c9149008620740fa8c6d03f2336c3188449087a421488996a30cb62a0491e87f3062a1a9c91482b12c5d20763128f23005a36dc46e88df114e25bc43c863122b610c439c8e2d0cfa4214322881c90f33c8ca59842100e2084e025804d042520e682186251e4610ac23c8a670dc224d40fc899b210a450440ec27b22c9099e31c82671839201e3a7959a8a3749247a04485951e09ec7a0908503f6267c46a81b084bb097428d8d0d04ea5a4424245f38412263445290f900e22b148b2804d0be63d023f0c28d22c91e6e8cf90a48f2f10a41f846d58e3e4592351c03b00ae579c114808a88eb11d426e96ee8d274b1c6db465385023d02271c2b5173111d660484df17e90da68a991610efa11e41b444718c6e52ca1e1c4310856456c1b4ccdb2291084e7a08279210907363f98064825b10841178215088e456c84291530e72070200fc12d003e0734a54821286c70b847bd43618be64592109c2131af20b0400e90d6842716f40b68ebd06c6435c1b492130426108453793a507861e5c90a836122b618e434943c382da484c40e8ada86c305b475e8d3d242a452431a86390da9084e1b490d7208e023c7918213040607f41049043210a456c31c932a842737ec1b490d7049242942de816d069227cc1e1881d261a55846dd87870cce468c1b08643042623521e1d047011e16f40b68ebd24261e5c69e921522b6452431a91e122ce593469685131ef605f47ef4369a1ae092485290470b7a0d248b089b104da260c05988f1111e0da42b785e315ba11c47918f71010e113c7a0805b0786456a238c24904da435c75e81fd04124214889915b0cb618cc35387f3282e01921b4d047011e3c8c56e81fd041242148ad865b11890d8e124834904d242948239161130623c48fd836314de0994821817d13023dea1b1c08f1e4609948218625005a07221b0d043036246cc8a442139d7a169c24f88ed12da09047a084bd096e45948a986b90e6e1c320e6c12d003e52a40e641cf81363d020e6c12d003e3f7c10985bd1d7a0d8488981cf0842194c0b683490492471427181cd22c1073e10983612226411c2de8ebd0ca637ec24f816d06923af412491c52386138c1b4882722c2073c69e81cd0f2e034c8ad80b3011247821b0c21321ae07d42de83491d7a11d421093a506c642941b087df0d46456c3cd8d0d0e0611c48b0479b8fbe429486b81f50b7a0d24238916110f207360fa816d1d7a34f490a9149039a18d436ad04322ce226c0be85131ef511c64c1873b11e2263434043619d7a16f423a93a50ade194c0b681cb0a6605f4056921308e2169c40e83611ca2414c17a447584263af423a86539a1a1c0c36a916089c74294367898304da23c41068227044a223c842915b130a3c8a24dd165210a1ac454f447583ea0d2412481cb016649148529043229218ac0e2803511aa23644768f4104860a5435c916484273af41568d0d0e0645840fa9113042608b410f822b210a456c8218f23130a126c6db42398c3e08e202ac65300aa077a1e1c49d210904b600f92af003e5ad409642979842347c5f641cfa14a3d0414e8297012a090418488f111e647ec45783c32c16073c10c820d22b63c8c412904287870124062412d9d7a343423a401f803e0f0c09644b5806e3dc2096c12d0da6007c0b3812d25b240e438e9049075e4f6c27a853f0a9a15246c880052602032449d82b50f66444c73786890eea1dec377863709f240d422c8219053104b600f812d0787067c7ef412d825a04fc00f43b989b6301a09fc16709e904b661084fd22a61f94603401f825a0f0c00f402997aa01b45ca401f803e485c403401f900e16f49a490471fbe1cac6a2871d000a459401485711efa53541bf84b509c60ee400f917715f635643c786cf076e247c49091ef252a20c409f895b17c5138e3e78b6509c60d043cd44b58e3a3df41bf85711a8a2dfc5be80050e3a27a45c194d515f61e3c1db8921252a56545c74029900e411c7ef8029096a1f8441c8be101c6361c1c28c1a907331c40718c688fc349ec3f644e3811e3a14791402996fa351438e904712760ad400f9113208e16f49a48d4516fe24ec15a8029076e248c4b88921252a2684002871d2a461f84967853f0f861f643ea85e314f21e3cb1d84e31ab21b94aeb914919622432271c66509c65afc48691488fc3351400285bd2692203c40f868922b63564367883922ce58ecaeb9149121a1f845428cf31f720582542d12f193120e617586350ce21f02014cd45000a1c741bf80290cda0e049d987b30a7e1f0c66284131f7220e465e49a1a08e2d6a49dc3472225201e49d8b89191e201c54287cf27d630945ee929917950ee61bf82a304fa09c413b83b91e824294842891f00a2025435c864f23de1c2c4d189a1111e23bc0f094c5048d2a166478b091616537253bcd371a7d24ee53b8c8f1fbe340467686d3199a2a145438cd9197e5b041c087c91a06) (ReplayFast.packedGroup 6 0x3c8c8a9843108ea2fd43bd84cf05771c7c5fb412da1ae410c09684210c5a454c10182bb12721a3c18a94bf202602cc1b0914907c6488c2e091a31432137451843618b923af4370918909ba01240258a31146a47547a093fb09790c568a982bb0c5a3af48b28b510e6e28c42fa8bb929f216542d18d9324290aee2108203005a1cac3a586a122ca2e4413190a520560aac003906a825b435c8a9904308ea336c1e1874b229245943158203208a46245d788d5000e098c476879a811b3c8c86b9043040600b42e8808d22b6187c0968421231e187c101802d11ba237c453896f158a43e47a0880722c904b6821861f1e46435c10185010e9e4594238914923c243e48d4898a811b410c86b8ceb229218ac2e887610a0210842658203005a1b3c822889b0dc2235446e85ab1182486c47688a712ea2b144a38f410902201c2329165233e353440e90a48013007c0048037011a04b411082651a6202ec8ff9167002a0c2c8a48421026a040c7bd851314ae00cc40d412d806e458475e9043025a07d415d915b03f6444c8428c972a4a016c0a88c8c8577174482181cf22a607d43128ab1229200d423c82bb08420e3215dcab1229211e401b9133214a1adc23a96a10e561d5c7a086db23e645920e7c1f5006e3af404c915b03f6444c8428c972a4a016c0a8808b24521104098c3150a9d04b68b085d10262454c0e782bb025a2e441588938825b04c48a98421087a4524312812d1316235c0e242bba2b6454c8b080372266429435b8e0508ea0aec3b996a104f60f2c7a041cf9562452421e842106c104c601b9133214a189435b809922b604c42108447229212140d8916511be25bc22441318132456c01b9133214a14043ae91650c8a04c4b50808b1e82016c7bf9084826300dc89990a5042a0aec84280bb1efe073a04cc76f1c0502360049161003e174486b808d013207d41b491530c8e456c0ff81308c8f1cf401b8ab12c36452412f862308f2429435b86db132a266447692011ec23d04b508f710842040c1f880331ef50da60fa80371d7a482c852836922b607fc842911300b6126e64b808b0882113466b43698d6e113c202850109f25a8402d872b0eaa127c7a0908522ca3d845a78e7a8133458486b85d10132454c39e80372416429435b83690842126c8ad877d0c321c4449c820f2109126e8a99161156208a48a4847917350da62e8809922a611d43be836904522e6a04cd0d7006e458481691490c46482c85280990842113c43c915b1e821cec6698131a10a016c7ef8131222502668b0850109f2127c3518f4115c61cac11484050eaa016c24d408da1ae002475e9043013207d410281f72226456c842805b2a9a4bec1898f31006e0ca40464405806e580204cd16121ae410c004801f0132108420291530e7a10f48a48ab10efa2ee48b0904321ae02642109153087a4524558877d22b61cf413686471e8240a42fa9085050e46fa323d0d722a610f48a48ab122b61cf460484cf0fc2189435886452c2e43e221ec4790dc1101621086250996111c227914922b606c444d873b11be230444c896f12ee19f434089710be2191c46986d881334584821809922a60d843be847486c318945589149036211e446f86e11132134c8a084750daa300a04cd161208600dc2e8850109f2127c571872b15621d548a4916503621ac446a896d1cf6421402d921c80133c8c04c836104ca088c8ad840503ea08041bb91ff210a444c8b3914904de0b6c17383dd005e09e485290f51ef63d040da809501ba22540258008880b4584111915b04ca010489980bb214a026c35b8f411722082c1e5c94121090d8604c8f23003e435c1b0820922b6444c31982e705d221a47bd9167080a0f2c8a44361a1ae3c8c8b085d106c2456c39d867f22a61df421e84571e4e15a494b85f58bea302233fd16122b6186486b873b0cfe108443c8f412052255484290a5050e459487c923b055521e68b0915b0c32435c39d8041013602ec12f90a50d6e1c44842829322ca1dd487c864509fa262424f8ca88e23192c33e896f11d519fe86b91610e2257a42804361a1ae3c8c8b0836122a61cf421e867f1e822554852825f0e632d1c889467f8136454c02080bb0cfe072c49c467fa2a61de43508b9b099e1c7c5ce443d91720f0c8a4847917e90d8686b80411e4617446759149005e0d84210867f1e822b1445088ed1ec210f233fc5d11e460d84020809b0cfe02ec8b2825f0e6242944579085042221e41f3800513762a8a457c7311d0521e60dc8061186620e67fe802686c30d84388cf41008214043958955087b482c85243618c66140427c867f0e56127c8b286b10426421432d821118661aac1959112842735346c58e7a81333c8c8b0801f208600b4312821321ae080c6db88dd11be229c4b7843d08422b147a0809922b61cec87c81c106c102661018db711ae23e404c8477a2a61cf41554099805a080c6db88dd114e10845628f4111aa23b42e88ebb1d7e132c67591490dc2226c2d68477118225cc33f91650e621c4441c90a5233e0264a878982907300b41018db711ba229c2108ac51e82235490d8d4d103b0a14842443d9e46007c109904321ae080c8b08db711ba24d421e90d7040636dc46b88f9003e17448b48500887b435c8b0915314ce452466d915b0efa32aa109d1612086)))) (q (q (ReplayFast.packedGroup 6 0x458402a801f0efa435c8ad873b01b5045e0ff82aa80ab007c02a802f001245848ad847304ba186486b873b08e60a4484281ff0c96045c852825f222608945c8429180763af402d820f2c16022c0438441086909768b0915b21ae459432286b10e762384a5c899483bb015c045401f805e015400f961a822f1adcaa788ea80ab458486b805522a61cf400490430c4a11cc08b908503ee05ac8b281cf1e820a3485286b70db626544cc88ed23f6535c0018dae839f1cf481382ab132e405a0b5c1f70c4a45044ca8999243647ec84b80011b5d045e8b090d700aa454c39e90430c4a0024239811705260a1c7a090a50d6e47d47b04117a2c2435c02a91530e7a1de406dc69b001101568b090d720861894017800908e63aec75f80370922452401a805522b61cec1028daf0dc20fd446a88db11be108490d88b7113225bc47090170dbe1b6c8b2867b0b661adc35986b5214a565c14689cf13b23d044b3895f093a5c2484280db01de016c09a808880ab410c01a916121ae1894332808d210a07dc6d786e107ea235446f855524362264799916500aa09b4088cb91013308c48894055899601ac75d8ebf051a3d0402890ad00aa07743288439127a258417e828b227d023602d821d080900be04c802f0119031e0fe81de8143471c148895c805f3c8c04e9153001211cc24c826b0cce4524215802f08ae2eba017c02f03ea0844842804d00e22284451921b125e0fc42f581de813b125c0044099a2c2435c04c91530e7a007c5dc877d0e62023204cd161011a3c8c86b800908e612448a48623003e1cc48ad873b0412478408b8a28811b3c8c004808d21ae410c101809788e6125c24c9153229210ac370408da1ae45848218f23005a080c6d788d711f211dc004847321ae458482186251e4600b41018daf11be2264799916511ae23e446e893511aa22a4476921b1d763afc265849122920fc42168423003e02347a0804b1ec242941439085051642b40ee82a7227e194417e83850a72030c0638953012e12a2046d04321ae3c8c1018b91005a36bc46a88ed24360a3414990a5210a08cc35b804d0672090c0ee8bad052a1bca00fc0b90013007c004808d02220264133904281333af40888269011a00dc05d809d22b6028404d816b2266429404c81cf0ea23f8c2e48ce0839f187c8a98f4122ca1ccc25186b9235a268c4c681cf03ea0c2c6be9112839f191454f867d210a108410a8014813b1d8c316809c81330444134808d006e02ec04d8f41014244cc85285d11d7a1da404c81cf04ba3f8c27e915b1dda5c448a4827b006a4214325876723e1044604681110cce04b61129112822302340969153006e044405d809b014238145d884cf09ba2ecca3e8bb88223023409691532086435c01b85d104c602b4852836122b61cfc102861f071a1af41e1842106d245241f184090c6e1bdc15490850376016c32e81111a3a18543d386fc855308141e541118376016c32e91d5004e1b940888d1d0f0e3dec0c180e702de00c40d783b105510f2e30f864b038226244c5921b11ae077c000918e86d30da486b43c3840a1cfc44b836922910e368ad861f21ae08148a991650ef611d421090f91312262c47688d7233e000c8c7436184c6429401b8ebd156245241b091650e9611d42218451078607d485491130fe60e321e1c47508422ac48a486e109ba0da21b0c0371d7a1cdc1b0844308a20da40fa81f72226421497d838d992e153a1b4d2c72ae50d8601b824503ea07dc045805b21090916ab988d5243623b45119257210a3d0410e96a0825b410c86b80370d9e1744265812d22b608141b48a5101764294049836122ca1d3ca5f85010e063bb4210824486d31744096915b040a132c3678263214a0d848b2874f2b3614047a08421088e0254122d1492ae6226c37088d50b5623044768975048a251c35d848086c304b48ad861f040a0d84210844721f245244c588d72ae50d86096915b0e6a081427c8897093e45248d6956b2ae504b63b08e02811b3af40468269025a010433382230c7207d4105915b1a22459412e91530e6645948428041241602ec852809b0d7239c47a0425d84d21da404e80ba825b04b48ad8c6d04ba454c791808d04d23af48eb91bb06c2115c02186370da21bdca4884170d7e4fec38243618862138c23a412d811a09a475e8a93183e1724096425d9e46410c046826905461b3c2e88ebd09961da4353850109fa3f8c210841504ba1724852836122b6187c1b48709151e34447a08eed229211642a8827b210a33543fb8745155603421b4cf231fc617241b0915b04d20da431a8eed22ce20fc8a485a12e22026c05d803f1ef64af4a8d889486d33f8c2e482691d7a04b4380436184d23af460f812da42605e47ef408d8ba2023433381f50c72010413581b921ae3af490591d7017642940b5809b013a3d0409683610ef61af4382871913250d86020920b04d602ec04d86670422313a096cf230e5618e475e874f0ec245948ad812d08420c548a48f270dee51ec9174315805e1874562959d21f104b679188b909f245248f0849f005e18742f989a32359023679190d72086080c0168ebd011a454c096915b0e7e10c430f8c5f210a06ec18a845707c6010c20486370da2170c20b84150832475490986150b821c1405692431a3a1e14ac34315a2b6) (q (ReplayFast.packedGroup 6 0xf0e1448f7c871b36b40b0436589820d9420d952686d33f5c7ed8f8f21fa3eca1b3c0af0202538214ac46d1f1d036e14a80db20c503d607a901b1e16081c86743638422113c01d971a86c31ac47114357902e568202cc0591de90d1652d8c971c410c563f98801192e502c10f429581b60a5480d430b8f9e1bb4a69427784f609dc7be42fd8c66487a04cc60f07ce35d404c42d7a0de3c540fc902e85531e9459e42a78c3e081cadb882481df03bc7aa429583f23c2a148c0dd1119011e31f804684df08840b04269a8ba0662133c17f2e5e0152131d20114ad0986afc817d0ce109761b3891884b300ecb1242478172482210bc0d7042e4892122c5450b3a2162023c0470a42101a112c54500a9088e29e853f0cc6549a110d08320f2144c7ae421f8116023c2bc8b6c842f017c06b420b96ee2e84100c0bf1749077e75c8ea90a26391a0ecc8ed144507360f588388383196c40081cc825b016c01b849a81eb03d47798209207503d610282031e39036e22d820303ee3bfa04ec14d1fb102661f28c80812710bc18a405582fe5a5a017c1bd0d8e40d200fc6b10425002600f80550012199c10f9112801300bc00f80550ea23af4821800903ea444c0498f2304f642140fd915b0c5a24dc40690a908a21fcc2a78097806e325a049d04303f23252004c055005e007c00480931e46036c852827b210a410c13482811e82025c8ad864b013242748f84097845e5834b2b8a628127410c02a809700110156017801f00124584049915b0c3211cc13a90a5036a1adc04e904304ca03d40fa837723fe459c8a483dd04f64214325805481eb02748218275214a1adc23980f51e4609ec842864b04ca08848ff91491a62459c13d908504ea4294651827f1e8202548f888e311de24bc123922d06c60d5a07ac09d20860994239827b210a03d48a98e2d1316444c497821f145247fc8a440f588e612443fb9148813b09ec84281fb04f642143258275214a1adc7bf8652812700bc00f8093013a421206dc01f04ea00ba04ec6550eae4584111904304ea429435b80f503ea07e479182811e822694478809d01b6452204ec0350139028652d80a081eb088c8218275214a19543ab82811e82267c46a8db703623c8c8a4822f01b7112c3544093805e09ec00f402f803e00248b2802f0126099c79180db22b604b484282010c8a3c8c23984970932454c8a491e10e66187407a8a28825b007c01780930416199a06dc01f0446024a04cc61f08e6125c24c9153229200d43cb4093a08600bc004809322b6026484281fb08e6125c24c80db22a5026601780991e46007c004911300b606ec24b80372a4a2d4484d814b29c102660048473104a237449a8a2909324522049d043012600bc00f80090ec60264852812d03ea0704842911303f23c8c1608ca3077e0a820e0c02f0c5a007c3b19165001211cc13c8c4b1e82108492b88f1240212648a480350c560fc2096d165172208bc10b8f23210a4d44471849911ae06c48a44099803e00bc3b1809300123af4361809925d902768fd973c813315fc92d4093805e09a400f4055a2260b9c16d80991ef500be8b291610d62007c004847300aa456c322872d11c226544cc88ed12da4804017809d1e46088401d812d214a495c8cf870d1e82024c24f8c90825b096431e863f22ce4524916911305ce3dea04ec02f22ca002423988e1133248044ca921b1452452404e89852109027600f820b04ca47fa017d165001211cc470899511da486c00f9043005e429492b8f4104f242140fd8a22805f002423988e1133247ec82188251e4626344ca921b0e5a06f4017908503f607046d790b5036210840188f412292027c7bd805707c60404a534055803e088c02a4099a1ea48b43c0892c80ab45848b2801f00120154791822f2086189435884731d7a0264852809d1e82495c47a91131132296c8a086db22a61cac050c44f080a44d404787f316d9027631280572d421014210844b22a645248a0803512620fc204cd0430c4a1ac4239825b04e609bc7a090852226193c04c91530e5e45042518ca913290266117876f089e44d4b078345011d0156821862522ca007c04c90a500aa00b431282790a350266312802f00ab42140fc8f6a805f09bc00fc05522a602748ad8099003e00bc00490d70e7e11cc24c8667229207d4107861d08524214325867d1312262c90d892f03be00041f8409d848a026682190d70132456c102805522a6007c0048473044902668218009005e007c04e90d7014242140fb847309324524370842101322032050c6550c5a06ec10e880d0526028204ec05522a6435c8b28737003e00bc004809d048a456c09690a50d721264333914903ea083c214861d0e224212096c09d003e18e4017803b04c204b40ec4245803e00bc135961a813b01548a9801f21ae00242399043013a456c10282258932036e54e9148813b410c02a915321ae459439b809d1e82036c366908481b7410c04e801f0c5a00bcaa680db053a0c3488940db805e016c0dd805516a2036c00f411192da1c3a06dc03724b605dc16b409da1ae459400f802f001211cc04e908503ee126406d9149214a1b84210824481b7098c088409d80aa2d4400f802f00123af410e954d0cb606ec316803701365a844e9844308a2129c2a786e30fae311202ac09d003f) (ReplayFast.packedGroup 6 0x1e4a33fc17114b117e643a8a4c8a3305c41cc956c895f05c4abb44238b5a513a1e0c5ab02c10ce628c8cee857b308c100c7dd171105c6b2b8201033a05c415e95c884030cf41e08171057a4a4c19c8b770672080405c86da84030ce410084ae87830cf41e08c2b0cfe0f045c781ab079b02fc61243c18cfe05c436a8b8d02e219fc36a80b907820f340d581a716e6302c51c8a3d184616d4aee86a90bf217ec37786bf08451b5605c83c1079a06ac0d386d516b62e0c4f489ed171216d4aee84370bf217ec37786bf17011b5605f8b028cff05c4257c2bd1c1d10f608295510dc106966f084af199905c619e843d033a02cc0d28a39147a05c20d2c43d034a1b5421e819d0cfe0ce40598aa7155205c233fc6d501720ec433f843d01721b5433a8b4507262f440b08c25181a1f242d584dd23091b5621e81a5087a0ce45a280b90dc60e4c1d886d517262e845cd940d12051b8e21e81a501720ec437186ed8a323022371c43d01725ad45a284e301661b8c40a80b909c605843cc917f137e4a5441786d7143a2864056945d26011b8e33a8393177e2f745eb86c789ba31aa21ec325087919fe28c8e1a895f038c6e9443d895e2f3c21e8fbb095e2e342578c2b2d6a0cec2578b7317c2245c61144af887a3eec2578bd106720cec2578b61087a2f2c0878bcd0b860fecb86897712e22e4c5e1942f206d12be21e8fbb095e2e2425785e981721f72257c4af087a17a419c8b8b021e19fc4bb970d171d19fe2b285c312e22744a1c8dd7285e32822f4d6b507620ce42b285c3017217a436a893907f6176c4b9897723de2f6ca6285691a2d17a62f48c2923b616b460645e98f9216bc48b93e50a322f5a257c339087a0cec08783b1017232142f487c90aba2dd42d7949b0d8e46143c78c41240a30f221ec43d184e0ce421e8ba5067610f42578c230172058419c8f4b15aa108c35694ed18162ffc33f8d8e8d3335d4430443d86725ad421e8bcd0d32331464e8cb7197a205433a87990b6614a44df80b9252a378c65d4699887a12bc34c46b5917e058234cc0e301722f1221ec4af06761a6421e80b9171e0ce435a8cf919fe329c677879915b23d2c67246b589c6058440a87c90f32234c4df9295105e1b5c5c1443d8d3210f405c80e302c230343cc899c887b1a643e480b9087a058415f88d28d335ad45be96b501c602e45eb44af86765ad4257835f0ba225442eb897323de2f845e7853da98a2e32257c33b06725ad42e889510dc62f345df8b7b17a2059440a95b112ea25dc4b88161252a16bc2e58799095e234c45f946b2dfa1a6429e917f105e50643e287c701da1ad454a8f828dc71f2437186ed171e05941c389b48ddb1bb43798cf9189230da379c1610f921e6478080b917051bb648b81610b5e1f242e88799289e02e42f446e397c656c44bb897111a634543f546e19ae2475235dc7c90d751afe62282b6840f081c35f8ee104123e5a20dc6e30dc2419c37d4417882e106c27d46e38dc23be40fb8f028dc33c4483390248dbf340c70c80e31c511b6e53b8ca48dab146469c46d198920582363c5af2ad2375c28c8c868d872e0c36b8b8a8d7f081c10282031dd11aee2d593e48d672dec0718bc4849f346412746a98abe0454a1295ba8d4f0c94991400f802e003a351c2f713ba09b22e2c5c51ae502662fe8098895f30ec6328675095d02de0df81b9016d1a6eb0d86468c7f033431f46998f3a5202347c7b505ed1a063ec87d52346205cad08915109a1f8a1cbc1bf03720bc20b8c39702e119feb6b8b868cf7137c33991848cbb26ec5f442f385ea5054179465395ae09d45134651a3565a4a167c2cf1a5d07a68ff81e88ae71e3c17b44818f1e4fc21e5c5730902289a096c2190259086e0fd83ca8383086c0e0464b807a319a31bc6450c6d0f0e43583c2812708240494259841e096204bc22b012d19263098990863f4dcc570431d863e0c72070c56301c1191e3d68af08c7f253c52446378e5a1922316c0d5000a538a312c8270e9117d62b48bda810315dc040435b89b22f921acd5c1126651d208dc38302ca20542d78553232e1fbc0d0897312ea1e548f7890f252a256c0c5835b06b220d408d95b91ec117ce33c8ba28bd70d043da8698844721ac3e783410aaa1a7c11144a78f1e4b2425381a084474b3c3da94db2bba2154111406d980201b45d345c1877a358c0b043a38f9e0e8c3d28e5e8aff0e1c55e41a18b5e0684adf455590d60f3a2a8c381076d14f628285b312c914e61d68ffa87ef0ebc39480d507ed041e394889081030ca409381070102056224dc49b02c114ae0368563118e31d228dc5e7033e059c2a093d884473574111431b8f3216cc469831b2b7d0ea609783a889c716cc0b044bd821e058221ec43d1935129e29589ce8937159c23b44998cea1d0a242cc570855081e7718fb7040e3e3207dc0fb17e1120614692ca82e356940b8447797b6248c70b44718f92506a236c38515dd115e22b8baa88cb59bc0b0445bae762ae222bd6d516f11146657804f1ac111267398b7286e70e941b9443d9912038c61c43a98752526221cc11511a110b63a68b50885716ccacb442397fe01b45b944198fda2d6a203c4dd17cd0cce2d68332862702b48ea817d2b9504c6189813087eb17d46104111822223da1f2c53d0a923bea054d6cb0151))) (q (ReplayFast.packedGroup 6 0x2584183840f018d074648288e90f961f3416480c705fd06760df81bd06e62ab2094cba902520b4c0e880830abe06740b085c3155e2ef4ad88917087e25dc074897117b650e4b0385690f1e19946ab8f6d07f60adc6af419d8106465c62489772a762ef2094c2d30106157c0e8819d02522de4041855f260249e42a08bbd2b6231244bb81610b862f6a094c083195a3524980839b24f215340948195177a0294ad88815100625d416c8b45252a1e1c0b0879908563eac1a68fe485a706741d88135177621bc19e83d507b20efc7e8419d83a20674169833b175204d41d8800b01062eec5d58917177a1ebc92a433b833a04d41d8800b05a61edc65a42d3810602fc5bc41d185a642f419d8c4d03a22ef219dc2d325220e3c1e58cb485a70ec409a808305a6002c12a85c30a1205b41c7953685a7020c2af8c4d177a56c44ba9295128e16bc0e882d301d2577c9b981610b8e4a441c58d6d1afe137436b847f0b062a92169cc4d177a10fc04141d1810607440748a912cf605820e8c0830abe56c44ba89472bbe4dcc0b085c718921e646a5838b179a34144b5810482af043c2e1856d14960cec0d38a612b8e0f8c0ab9001188d06aead88bbc8347074434741058aa616ac3704083976e00345af808327162edc0d181ab175a114c436847508ad020e5db81a3092604140d58bad08a621c443684751772020c1698cad0f4232ba169d6d51755020e5db81ab175a114c436847516f22edc411816d2c5a40340d18493020a06ac5d6845108a6177c43684750b9e0e7cb478ba91e4a2d2c05783a518aa18941b68819175e0b4c041439f976e06ac2498bad073e0e145d4439f873e2ea2249cbb708a621b45dd4451976e06ac5d6845310da11d40d184930a3632d49c584510d8226aa28dc1a3009e2de2249c1a3177604140278cad0f9256047dc80e92e6a32ba23ac00d0b7a068c23a8167033e4c9c2cc818301d2124c6b08d530d820e047268c508927068c08297092b0225646a4848793aa0fb2229cbb70a362de422981ab175a2edc0d196d50926121c22985cf176e068c5d48bbb1e4a04143cc9483237231545d74493976e14745d54487a6f22eac0d58bad176e068c1ba83830de1114e5db800d16bd06ae5db888317762edc43a81ab0d4e2ea45db81a31f76058443a8f9d0a7e06ac2de958101d2060c2d2911e87fb327c7ef437d82c2170c2fa4367866e15e409381030a422a340b083670f1e1ec47038bbc86cf0bdcb0d880883af02d41b340a98f9e4bf436483a7104620642ba8b1f07460df4968869703ae0ff432084530e06124c24380a8855321ac1e781890bd60aa221cc37508710c06948833d06010f565d6852110de0f5228cd2e1177913164e593cc895f16bc1ba89b8847b0d043e783a315ae1c8c2fd81d10479065e94e81970bc20fda1cfc1a30aca04143cc8910805f059c0878ffd005e1e3c1cf402f821e059c7fe802f073f294c26282cb87c6010c4d4402f975a1ef43df8bbd005e2edc2d7970d12ea4a549648baa805f04bc0b393a3073e0b2c966809b06da21f43738005005d0df6129837c820b0584082819f0a3104160b085b703461424082851903562de45af8bad2daa2eac0b6965d104632e2082c1a9020a166425784210ce114662cc842108b512be574870688eb067c1dcc3a707950c1648f892727764b9483b43018af20c040d381030d364cf20f4c30503d2430a182d1ff06090abe23a8bfb07723082127c7d11a1506b6265813a82e3595c0b881ad049e06acabb41ad8cfe06b41278393055e2e32240ca69016602b421e81cd064110f60598948855f0abc0d6867f18450abe0d682af0cfe30aa1e9c52102c10d7eb9890ca855f19fc127938b0b5e0d7cadd897302e20e5453483d30fb606b451e8c2717c220540b282af087a305426b848101723d4460584fd2e1e1b5c7658fea8903093c1ca817114d228f42d795bb27162f84157843d182a059440a897502c201dc05c8c0a86bf06b41af443d9ffa1ca4059863e86bf093c0b88b73034e55da0d6c1ad184a06b4127839306be02fc5c7433981d2043c5488160835b02e412783930402093c1e980b906be0e4c1d8855d0b5e02fcad88975252a5ad419c843d1ea21e3c5c181ad16f910f61d8824f072602e41e9835f017e16bc2ae95b112ea4a54b5a86ed17062df40b086d7102a14c21e9c171148d0d7e257824f8bf2093a076c0ed01d62232168c43d25450946188848128c1093e33f85d707a6308c1e98c2b07a609441af8bcf0abe56c44b991ef049e1c0429e8cce84a31b8c1e98b72849f043c0b88a050b8614240b6938910460e3c70580b901660b4c1688ad104a25be42ee824f0f7e4074b7b43d38bae0f4c5c485e907a70f4c28c8b7a87a715741af81710de614645c786af10e60f4c1bf86d52b611abe2ae85c32b6225dc4b8931717b6581ca3a85690cca01acb0486ae8a3302fc28c435f86be308c2eb835f0bd22e221afc35f0baf067428c435f8dc6254437b835f0bae25cc8f786fb1b72341ca6296b51bd11bee37b8b8d0dee2f3c37186f712a20d7c2eb897323de1bec380c9172d6a2f8237dcc63298a5ad463846f78a3202fc5c78519017e1bcc3688b7a8de7146437180bf16b51bbe2e194b12e2d1b8e0d385188dc31b5c47f80d08dab28844bb45f982e217e235fc7d10aea) (q (ReplayFast.packedGroup 6 0x2b9c1d08acc83d31e6454141d7813216ac2d78b4283a3009451e41ab813200942788b5283173fa42f091748177001405cc4ed20c9026640b850b07ce17242d3815f2c8a2cb405d96570016026405c81aa813327b400286130e5202645a891c1017a132c0e8897323de061c0c5811f1591062e0c59193158d0746012901911822d020d9caff001506ae0128537169102ee40b800507ce142c394805507ad009605d8025000a06ac51740bb8366009405d8171000a183c30985fd10d6396c59e88231efa0dfc5088a0b1b0229c45018e5313d902ee05d89e6835716f4903402581760014012801b035616f43e78e1510da3ebc0cf8107026506ae0058a2f017228741e981711422465c4ba9295146a06ac5058b0503674ebc52241ab985e00120d3c6e7035d05c60b8800a833b5ad400540bb8176055e05c800a81770014b208013004202ec0ab8b51033a16f40d484e90af20d0c081831f039648fa0cec021002602ecb5a819d02ae253c05e8b510996008400980bb07c6292cb2080250c0a006c1a181032d2609940e5825f03e60a641bf965b022627b4a338973028628ba0cec013004a184c31685d282af1ca4002414387821762041c497236d01761c28abe8017002c5af805d177a050c2e4892b0b92020c0cd8b79017e09549e28bbb10c6535455993532619050e02e8bbd0b92002c04189fb13ee2d7c40b8a7d16f2050c05f81571775050e5d5800b16be01745de8a7d16f20594041814317520e1c3f792e102c1050e0058b5f00ba2ef453e8b79175641349c68bbb175a06744ad91ef12e6050a0cec00b16be040c29a808313f6002c5af805d177a41345dd855d13ee050cb609321065225dc5dc857702a624fc5d7806b09be4e7a0abc8630f4620fa02ec05d02c2170c0ce852316f201740b0808302ae2eb460785211775055e02e816102ae06760058b5e80bb002c5af8083232e25d494a89f7020601740cd81a716f22eb405f8bbb0f9e15e41a180a9033a2ea408483a3175506769d68367175501764fb89fb0106465c4ba894712e647bc2d7819d175e01745dd92bb297a29d418094dd1f622ea401b8b79175a2ee4092919309be53842c68cc9176101760ce8baf0106465c4b991ef28ee2ec4ada8c5d16f22eac60794c5175a01745d4419d8106465c4bf892912ee25c42a985772d064c845c88ba9033a5c845dd419d93ee27ec53a830129ba2de45d68e271771056e2ae97272e19050e04191972e1a14640b04129874602a63da8c8b05ed00be6b881d6803b0e74966400b80164e2c054400b815200745d68395026a002c5dd833107a9002e04180a9003a2eb49c68bbd026a00bc0058395134e2e440b088050abe56c44bb89710f3240dc5dc402f803a2eb405488050106157c9c68bbd2b6225dc4b883950b8600bc09480bf02860f445dc82b3021e2e440f48573206d050e00e8bad064a02a2094c0a9003a2eb42e18bbb0fb60e54437856b06621e7c6ea8765049e29a44ae402f815200745d6839316f100765d5802f0152020c00e8129177a29c40a14129803a2eac054812902871f6c1d48b78825302a4041811512b647bc4b9919702c20c9c579937e814b4ac4ad8401d815200bc5d580a507622de43738bb3025225fc49483bb076e00741ba9121177904a64fb89fb0106157c8cb95b10bb605845de84d71a862ee2052c1152daa5b245de968f29162ee2017c02f07062eaa017cbab16f20ec405480830abe1744052912111022ef45dd837503421e6401740a5876202a404185d10dce2ecc1bf812f24de1f6c05280c913ee27ec05e81671772135c18281291722007416088cf06ea0d345de908f00e63ff42e48abb135206ac4a14129825e0be468940eb895a172422f8ce0805f00bc0b040a982522ea40548143175a2de4041858b084a2eec3f380ea828705b41a4819d1046020c2e88129026a02a40d78ba9175a0e9458f95530586050c29f87c30f9e1f540ad8bbd26ae0fbc1728b2d0b89056e08c80830abe56c44b98977120e4c5c181956f070a03a465a848b0da1050e411816d074a0dbcaa980830ba204a409a80a9035e2eb45d481190abe527ca7d828704ea3e040a18bbd273256c43fe8977262e55bc0a080e900d6060c2e38c3f040e08dc5c8414385ba4d5a054c16709ea0ebc0028143144e34640ad8253015217240d98a7b25fa49bc1348547035506ce2e483af1a32059c27a80050a8a374483a40a98286289c0ad83af1a32059c312882309ea00140948ba90232020c2af85d1177a56c44bb9317028201ac054888727321c749aa8d83050a06cc9f781d1177506ce34a82b5047502a65d481190106157c5de95b112ee4c5c0a08143144e0ebc68c816709ea00143e780a714f6194c93785470a9602a4035823d27dd06ae05a85a88287059c041855f0286249c0d992e50355050e0948bad1752020c0a18bbd1b022eaa0e8c0830abe56c44bb8c4906f9050e0b384f527d2516c5d581190106157c2e58381076e0eec0a189f513f22ee45dd8bb30f92135ca1f9019175e25cc4bb947b120e4c5c0b08471060655bc0a085050b56013423441b3902e17245d480830abe248c493931725ca55bc8cb80e902c2142465c87bd0a4903b601f8dca81d74ebc5de40c7836606dc17f40c5809603ac0158505023203b444988ad11d2012c48380c503a2) (ReplayFast.packedGroup 6 0xc7640b83d4862304bc18e41d187d625144ab8ff50621004634f85eb079e0d043d2801103a20db22b5d38b17c1152e1ba8c188a7b058429bc167033e311a29ac3272d7914ce3c785318f3258ec0b0406980d2009a293cd171a660dd4691401d803a0d1a28cce6b1cda20b473344bb8b3a166c28c84bb1d5d148e7918f2f105a3cb2085c2530f1903f608580fd004d0e761ce81f10d2a1dda28dc09b00c2009a28ccecf0b4d0fe628c88310e721cf41fc451993aa276c4b889290a521cfc1de451785860bca285d1fb1b5d13c636294d2861b05340d7429d861a0a72276c7db06450d6e1ad8bec89b713a426d81e889d32fb426e8bee89b7136c25684e5080e37d2256c4ad17dd136e6108df309ca12b2262c24915ad12b65f684d717d10c36186829a894f26ec2d08e5a8927157c6cc448b894e5baa240d6ed02c111d626b830488e3188c36e419185ca1dd20bdc10f0f7a055c8728d0e821b044c16195aa80c7067c5f5812f032203fc086809b23ba018c013400b82f6002a0e8c1d100150fee1fd800a87ef0fdc00544698d46002a1f7c3ef00150bce179800a86270c4c005435786ae002a22fce37001502c6058800a88af31cc0054453a22e002a1cec39d00150db61b6800a823b04740054451a1f6002a169c2d300150b06160800a8497092c005443da3d6002a217c6e9001509ae135800a83a7074c005425f84be002a132c265001502ce059800a84b7096c005424d849a002a0e5c1cb00150ac6158800a885b1bd400544138df2002a0eac1d50015104648a800a881f06fc0dc810306860bba16cc71305b218243c5826687eb414400542cf820602a416783f487ff5b4c00543a990e20ea20ecc65b1641060690d81d882f7072c19382ee805f06040bd4005800a00ba168c00505a10fee002843c87ef001424040cd800a0332065c00501950fd60028dc487df00143404223800a088a1f3c00526d90c4e002831286cb00141b241cd800a07321f1c0052bd90f660028b1484d3001413443d7800a35921eac0050f7102c600280b0863b001418e43d1800a20da1e5c00513510efe00294e482e700140b943a9800a57721cfc00508250e7600286e4873700146fc4395800a37b21c9c0052a2d0e3e002945c871700141ff437d800a34721b9c0050a4d0dbe00285b88573001415c436d800a16021b3c00518890d660028dbe867b0014b96433b800a541a08ec00502390cc600296c0864b00149714301800a1fea172c0050d110b4e00295e285830014a6f42b7800a274a15ac0050d190ace0029324855b00143d1426d800a537212ac005286d094e00292d082030014080424f800a1a42124c00526a908f600292fe840f00148ea41f1800a1852013c005004d05de124800a80bf00142a3805f02ee478c01341e998b62fb20ebce8b253639120e8c0050d0a1b920d5c3f50fca06ac26b8c0683571f94601416f82de18b20c7c9732b61062e3ed81bb037e0eb4097832281db208c6dd40bb84da002a056c0ad001502e60cf80ed17d502668e1800a804b03146b44021823e0e142a984c48037157c08a83850a2e0502009c11906b100160108a45002619240b88a1102e200141f18a4b1bfa07440d7804f13d9004e00283e3149600146fe815702e2001401288872cbe001401283e3002618142fe801b0ad2022415786a50a02460c8b880b91e51008600283e30f7a294a002c005013207a45224005800a075c01090470026006c2de93a5011217f430280bb004a1a9430780990f820f8c8c58f2f22fa02e62178a168043075c0028021017213b421640b9804217f404c860b040e1bf2010c1d7004a16fc05d80b9004207c205cc0b90132009405d81d70b7e183c2fe87c1000a3f8411e818b16462c9c59586d7031e40848af837515cd062e0eb85bf01760264012823d07c640840d58b5916862d5c33983eb09b6062c8b741ab817200941f1824f06ea06ac36b933722860fac5a041ab8c1e00942fe80990f820f8c59f81ab228d093e0128af715f25a64576423d8bfa075c0028fe10172183c01280990f822ce41298b37166a2c64339915906ea408457541e9804a0f6c51e40b9813202e40b88b168173075c00280b903d2081c0b88b00840f075c04c860b0bfa10442df41e988e602ec010817103d100862fe80990c161bf40eb8025000a0f8c00983e7004250cc27491bd1fc22d44140828d198208a4b8141e9804a2c4c5838afd2d322c3a05dc0bb03af0264012800507ce05c4517815703ae2c5c5898b0716021e645328afd137602640b881d7162e00945898b070f32055c580860f0bfa1f0430586fd110e4c5458741d7945e081c11e864903ae074460781e883af28bc0ab8207047a19241278025000a1c7c1f389bb03ad093e0128b37181e29fa0ebc1d716822994593423d840e28bc012809902e20014443823d16a6303c1fb8a8a847b00940b88099110e17f40ab860b0dfa081c30787c1047a463436b8a1c847b08f4005802502e2026444385fd02ae182c37e820704a61b5c1274253804a0f6c59b424fa1ce4584152837513e614cc505423d8016081c0ab85fd0132182c37e860f004a1f041568cc113e628f450e81610cea1b5c3cc918684770ab40054207813229120ebca2f03ae15745a884cb0baa25dc4b88975252a5654a04820714ca2bb41d08ad2840f))))) (q (q (q (ReplayFast.packedGroup 6 0xebc5b092f116b5054e02b80268277055c5eb40ff86ea2df2031c13b01fe018c4ef8173141e063c51d8425017e303c5008a43035a2824081934506620ca40a98a330b1a2d34103807913e106b607f806302e6283c0c78a3b084a28049d6813a831f018c07f813b13be0f741f0818f141206b452185af20aa09b450d8a3307221b5c26e847a835b277c1f2418f81fe05cc507806313be141c1f0818f07ca290a0c7c1650b9616bc706881512e62594ad888cb1f1105ce09d89df06e605cc504965700c628ec2ae80ff0a0e0f8452185af1c1a063a0b9d6f5027704ec0b88a0e827705cc521813b140203fc03189df084a0f9451d41738276280403180ff13ca157c0c285d10b960f7428383df07c216bcad8891712e625d45048379128e1a0c51d9291141e06bc2c581572cf6286c0b08483105a204a09dc1ad141e279407f806313be4e2c50492db0706124c8f78a710276290c1988172835b018c07f89e50abe141c1f0938d148616bcad889731c1a09aa0b9ca1509be28ca09dc0ff022a018c2af89df117a25ccb7291970bb6286c0d6816081ff27ac07f904913c903fe0eb8a4302e2283c0ea8a1f13d6018c1ef83e1065a25cc9dd80ff1466135c25484ab0e1202f46c18ec31412360450040ff82e2283c0eb8a4300c60cb44bb931712ea4a5434189732776157c2d781d5143e27ac4ef83dd07be0f840ef80bd0c1a12ac5988a1b09962854170878f10264b240b08a09027649ccaa8811301fe05ca170c06307ba26bc9798a3b28d605820efc171141e075c5218063065a25cc4f581df1412360429c8a0083bf018c2e5850707be029c9d18a3b06f228020ebc81703aa287c4f5806302ce0f7c1f081df1466135c0eb89e50abe176c4b993bb095612a405e8709075e3e620efd3e913d5075e53e89ea83ab04fc4f54063945a16f40318a3b03aa27ac0cf8e1483ab018c51d81d5275e290a0eac171141e018c51d8a2d001a21b44f294112daa2822031ca2d00c628cc0ab88711b12286c07189ea80c7075c4f2856502e2283c0ea8a4307ba077c3e48a0100c605842d987990a2a25644ea8e0704d5018e0ef87c914021f0c0eb89e502e2283c0ea8a43145a277c03189eb2daa09ae9c58a0883bf07545218a2d07ba22140b081df0a6e27aa0efc1df02e2283c0ea8a4303ae27941ee888502c2159451689df0a0e0f7c2e7804f022a038c2f089632a1a286c44f8673027628520efca2d03aa290c0eb89e507ba22140b085670aca141c1ef8d670bce27ac2e7811501c6543450d867309de28520ebc00d145907560ea8a01145a00346d289e50aca1e3c3e483dd0a0e0f7c3de8161233a26f44df83790d0615f428a41d5a91a28b2034c50900d2055c793406980d20b9c17682e103aa3a6c7528e8f105a075c12f807283af0d441bd8f591225075603482e704d63a8a034c1cb03aa0ba403483771d0d01a60ea82e905c610840dc806904be01cc480826b03ae113c0ef8e471d5238ec7598ead0066188c7b08479078a23c20efc07305d20b8c0ef83511d1d077e2ce859f05c60dc417481571d3a3a7c751847917ad075e13581b91202075c0dc890103be0fc47498e951d2e398c30e86b70e760f3a1f8c5430a8a151c29d8e3906a20904478888f1d42127473241df837200ec28785d683af391c7548eaf1d2238ec75980330e7618647b086b7079e23c473388b51e8e0962034c25f03aa01a41748e9a80d301cc0e981cb0b3a167c0ea82e306e20ba42878069037638bc7328e8f03fa0d445ca406983aa14ec2a1845908aa0ba40dc863d04d614640e981cb015a01a432d8b210fea3a9a0eac26503ae097c746826b1daa16742c9884303aa072c76483dd1c9e00cc02081570372150c29d81df08b21154719851907e20b6c75243f180e6143c74c80dd07e238fc0dd8e6d03fa2b721f8c1b5012a3d840258f9283bf09940eb8ec904be01cc746826b1daa188c7278033084206e44808e3f1ec223c490083f307e211e4766844f1da212ec12c8ea5029a16fa0ebc50903be075c0b041df84be01cc0208157037216742a185930a76077c754817104d6072c0ea88431d8e188441684e1235e26544768f611c7a2404238845489c31cac2ec44718a1e150c29d8901037611647188e690a32177a0efc47103be1712238c62704be01cc0ab81b90b3a164c0b8826b039607542e2884309c2144c41686b70bca240471a8f6111ea226423886d908f21cec724844f1c9517962a1853b08b2115428c85d88bbf07f44a58d288bb32b744d98bf28baf016c2e9c0ad004d171628481608a331d543438f6889773b2476a86231daa1cec71f86b70b3e164c7b088f511321b6428c84bb03fe334a2dfce571c82144c72c45b992722e822dbc1032c2501a62a385430a1e01a22ccc30117d5163601b897c8b07133ca15401382320eec488891f1246249c4838971262e4b9418187eb2b62186c00945818abe349c19645738156573c05d44c190d61f3c2de857128e20ae440543e58b92205c43182ad107d0d9672d85a110d61c6c37584c107ca0d922a5c86d29a5146e1c0854a872316b41c8410b8c22042a278c82109e113562f28cd087c704646f543d5806a5cf20ddc1bb0a35068e1a081a2879f07fc388431381660c4a1a2c23106890c56118831486cb0d941f140e189aa03820e6c1bb0399) (ReplayFast.packedGroup 6 0x21ec6d2886d0f9e15c411681ad1df600441858597001a385404783c901633b4c2918bf2802321ec0e3822d10da06b42b887cf1df604cc6d2830b0b2e208c70a8503001a0044022cb630052148c5f14011826621b418585970b4a0114008810c808b21b42b885e30216008c1d781971efa13ec14091ab0161004643685710046071c43d822d0616165c2f181331c2a140c0d685f7008a1f3c77d82a31b4a055c27d8107031204dc008843925b6233498b806d0dfe0502008cda5171e21b43e780230ae20c2c2cb85e30266055c27d87290022217a09bc119022a04dc2918cc4831321b4011830b0b2e15c42f1813302ae13ec083818903bf046408a8b7a831321b401181c710f608b418585970ae21f3c0d685e30266055c27d872910be17dc0228da5031106b60e3887b0266042c011886d0ae20e54492827d251a19642cb8acf0bc6063e0ab84fa831305842ac813d117a47bc4ad8011171d03860868bdf17aa2e540708bd8826721ec085886d06b20c2c011887b0d2e1a2c085886d072a0f5c14581c70ae236948dc8d2501760b6c72e410b910628342b8886d004604cc08591b9037a06e469280ed208e1ffc05d82a303122dc45448b5508722bd20c4c86d0266042c537817d140a0cac07690470ffe29040ae8a0682671ec46d2410b8ffe220c41d8a0d148203b44369047021a27a4b6a8a06804721b43e785711a8a411c2de85e71fe638546d8810b0032181c011841f03121d743b7963510be536c6a7830f026506260de81b9004600643e780bb02fa31845028d4f065604ca085c5bd1b6221b42b88ff30bce411c6a287cf0fbe0ae411192cf10f6167441082530c86042c0c482b1011e1cac0568217031e3b5c76c82050471063e1538f448313042c2b8886d0bce1f3c96784c11fe60ae443d82e90b3a351405682171e71042e436810b1fe60ae42b887cf259e207c43d87b5167a0ea426082eb0312208412982e90f1e088c2de8db102ae148420084cb208e02f40c781ad0d9e1da405980ad053607bc06c81df1732093c0b041df811e413c0ef8eef1de23bdc04a844483bf012c104902320223d4c80f81b5012a495c015845c835b21b47f982b90f9e4b3c40f887b0f6a0db20c7c86d02163fcc15c85710f9e220c967881f10f61ed459e83a909820bac0c4882104a6190c16f82e90f1e16f46d890470446023c0ab852108024ebc3ef818f06da02f4321808f09961cac3678769016602b414d81ef01b209ac0d682a7040a3b6c78481df1e0906b60f1802d040642e40d6908c84d7023c293823903c63d94127cefd1735078e7898edf1e0e077e01881ad812a0d44213418f8e563dcc1b6876901ea070c46f88d712de23e40c78f191e163c74790862b2465063e15382ab219d0626138925b0ee9042e4118dbb0f9e062438b871504a6042c127887a80230ebc1d5815d10da15c45bd8b8b0b7a35140ab8db1170a2e0c1e98b81021a04641f580110a562dda0aec37510da0434b6a8b7b1c2e444c490892306824a5498b8b77160a0f8c5c191b9170101de0ae818f00ee21b40d68375227e0e0c4f483d0835b29041e84077821a05740c787cf10da3fcc7be93a90b7a132c394880f035a29045c78c17073e4b6c0b287651196058403b81d782ae30320d6c86d06ea146c89f838316f5063e0cf8a5e82bb04340ae818f035a4a6461541ad821a05740c792db119a24240b2811907020be41d887c912f20c0c07482c3133a1e3c179418f831e16f45c78b8d06ea1f2418d849a831f059c0cf8beb01d20c045208a39188e56040b0415d821a05745e889ff2daa16645bd415da54205745c78b8d102a0dd490b8b8b031e1e3c55b83f90a6a2dda0c7d63b02c21e6424291110cea0c9c5bb415d821a485c93d8375185630a40ae89c500d61144b6d412b82ae302a086c17316ea05c45b2818f16e606b45b881d5033a2d8c40a837502562dbc0cf8b5b070605945a6846d16ba2d840f1832707562a64086831883ab05c45b2817316ea063c5b989e308924c9c1d78b61056646543e481610a9a16cc3cc832f1f7203a45b18beb273106b60c78b73035a174438e817102e62dd4b86812b12ee2d8c4b89399074214fc3e18b6102b6234c3c78a7302c106b60c78b6f02ae3e2c20c412b82e22d940b98b7506ea20540c78b7313c6303cb86928b16b625fc3c7879902ce24a40b08e1714a6043c5b0812b0595063e0b88b6502e62dd40c781ad118640e44358b63035e320a0d6c1ad16c22dc40b98b7502e22d940c78b6f0f9e06745b1881506ea0e0497791ef25e22d6c28f8b6b09ae3684712897e835b53cc0b88b65031e05cc5ba8b6f0f9e0dd4290832b02c2154c0d0811b0f1e2d6c21e8310831f14745b1817116ca21b42b885e716b605940b98b75102a278c29083d102c22d848c988cb252a063c5b88d4502ae2dac03b8b68831f05c45b2817316ea2c140ab8b6882e706cc5b894cf16de278c1f28b730aba05cc3c781ad16b6059c0c784f50fb62dac5b084d7163650220c7c1ad16b605c40b981b3299e278c1f2818e835b05c45b289e307ca2dcca678b6f0b92109408e8b60831f278c1d7833b128505ce0b88b6503662dc4a678b6f13c60f945b9855d033a2d8c40b85c910861044367842f08262da4afb82490b5a03444b9897523de251c0b9872925ee2daa0b9c8612382)) (q (ReplayFast.packedGroup 6 0x1cd48ae4107820e38020d1c3ad034507561248860838f08440ec41a3825e13b20cbc76d0ffa4ce2049cfd51fb63b9c7eb8fb301263cd20c7c289051a250a0bac2b70645037e0dc81bd017502a6053882917da2f040ab8be702ea2fc40c7970d12ea25dc4a38971262e02a40b085c301be0434a1c960728ea2f6c41696e70ad22f9206fca0d01be06b2054cbc1189202a406f810c82eb2f9c2d78bc1141a14841368161021a04640cb817517c9065e506826d021a2f0453283330f1e15545cb4175941a09b4086886b17ce26bc2ba869d094e1e943da910317d22cf426783d7232201ac8ef40a98aba2f043e485050f3229945f280a90b2a26ec5f484cf293502a69b9818317a6057c2d188151f0e1972053cbed02ea2fc429081610aa61f3c5e08a0d2b6225cc8f780a7068615e40818a7501522dfca6283a317a5029e5f6817517e214840b085532b6225dc98b8bc1021a04649748bed02ea2fc429081610aa656c44ba9295141a071c5e981a31062065c5f780a70552042a0d1cbf1038e2f4c3e78a0d0f1e07540d18e5e83ab2fc429081610f2a1e3c5e0810d0232154cad88977262e25d45cb8deb027a2f9433b89af17de07544158157252a251c5f38407161907562a995b112ea4a5467a81978dae065a0e3cbc1021a046429081610aa656c44bb931712ea4a540d0878f038e2e5c6f58be5135e2fbcabf8196838f0d04229417597da16bc41485cb1782063c2ae817517a65c340d0897312ea25dc3c78799128e25c498b81610b865bac2929205021a0fa45f2960728ea37fc21885871d5611f42488be682eb05b44118bed17825c344bb897102ea037c08681af287231241d3878f02c229cc28485c3018214fc2a089c925f905d6b86897712e22f04b3d817502c1070606f8bf0835b5bac52582d1236503865f880df01c2067c0d4cbef031206a45e087c9021a046440b85c917da05ec0b085ab0cf62f948cb942712ea25dc035894712e24c5cb03943914d619943c7851310861b3cb8c84cb092e11fc5f341a983121724506811c81bf066c0d48b7f017e2fb202fc05f01be4c1a02fc823074e4c1c02f819483132fbc0c4815d032f055c5f3418f97e60ce45f6418997da1f7c44381890f1e063a0c4c7df110e06245f6818f97e616bc2ae8197031e17520cbc97712e24de4a048bc0831f2fbc5f68157080d06263ef888717e61e640b0810f0b8648147b681e9069e1294280415d97e616d436b84730fbe2f4c40a872b02ba03840cf8bed09d2221c1c88975252a20bc3c7879902c2043c90290e50a020d3a0aecbf30b6a1b5c2398bd3102a1cac506815d001a2fb4274855d0baa25d494a80b3105e1bbc1ed415d97e616d436b8bd3102a1cac0ea856502ba2fb427480d112ea251c94a882f0f1e1e640b085c3021e2b0a0aecbf30dae11cc3ef8bd30ba203ec29e881517f2417a09bc867192504ce5cc84d91741021eafd8086822721ac7be410b835e3f7c43583471f8d041e05f8cde81073ff404140e196fe1eac5f840cd819a39e2041c167079501f61d28e0a808f05fc909848d04cd00a601484cf057901161d2816d0c4a1312014cc17182230546078b848047008c3368cdd070e366a011c66d1b8100464368ff30052004408580230f9e011403e825301061fe413b872702ae011a041c86d1fe6008c35f818e80fb2084185404590da3fcc2b880290022042c01187cf2b221ca442f854b04fa2084567841704a500a62de8011021600a43d287b51ae900a603e8029017621b42b885e30022042c01187cf10be152c41082830512055c02287f904a6011e20b8662808b152c2d0810b004621b43e785710c52202c1cd83d70cb2195a014c86d0ae200443e7802905d2202a014c0110c7a21b408583950ff201142b885e31c2a008c3d2808303e20ad494686550cb21afc2d080290512132412384fa805300443fc886d021618f43d2857111063854022808303e21afc9468823072a19541d78e210cb60ad43e78041043e02c41fd90c700523b4c78b402980fa011c01189b710da3c5c011802906ea0574a098ba2805300a45b140b1824a048471580268107208427885a300a90116008810b004621b41228083091e01140e5806905f9020e008886d0f9e15c440582e910da091403e80bb0b3a0a2c9d4407d8022042c011886d0ae2020c1568d24808f16ec5594011838e0d0400840458d921af405d4011801a0044099887b00fa165c43685710bc6208c2ce8047026621ec6d28023008a349425895911c42044c0704045811e0112023c011026621ec03e800d008d01f6011886d2752152c40682fd051602ea023c88310da15c46d28023008e055c692404790da008c085887b0266165c70a85710bc6041c42a8da50a42011c1eb863102fa055c03e80b081cb077c08640b1811e02c203ec1c710f616741d581c1075e01f2023c86d004621ec09980110692165c2ce85a11c2a15c42f1810710aa0eac32c8e21008e02ec0be828905ea055c26480e505b1011e436857110f600442ce8597004604cc2f1810710aa0ebc0e38521075607046d2804705ce097c0ab829b017a04dc03ec10d10da04cc04780111b4a008c03e8f6500da0dd47b3822103fa05745d1407d8a4630a403e96db1e1904de0478ed30a4637bc66f8c770ac60daa083cf7d0e52063a008c133038e) (q (ReplayFast.packedGroup 6 0x457401680358e5206aa016c02d035e055c8b0800322ba1d4c8aa80350166100cb56914302c210a45fa8bfb2c860aea01ac00322ba45843a991550e5606bc09a84210e3600d45d08201010a01d478f4035884204d482c80851e3e01d405f8b85099e2e0a016c15722c205fc05681670006457475985a880571d64acd4007841200f478f40038056453401c802d04ca097c86890a30e6e000c8498f3c800700b4132825f0056453402080390e12000c78f80070eee072c7b88157179216e2003c02d045200d2001c02d04ca434412f90a30d7200ac8a68737008200e481582ab0006001c47d88f7114a23b40c08071048641fc218828f0376455484a82cd186500ae886803b1e3e012c868802d0e1200ac113820d03b241fc6a6921b11ee01ba015cfd909965b0c01c8171172e3f6401d8f1f00964344265870922c22e8401581af021a06140b3855f0bb625fc49483b706fe013417c943500b641fc6a688e712360e2447e8da9174d016e1848285111642545ca404d972e2e4c1a383810fe24bf45ca402b80723f6401d8f1f009643447598135028a05240a7819b1eea2ddc01580bf009a2e9483f87cf066e4f8a01dc02d0396021c83f806100ae012c868805b21461ae4016803b0e1207742028421088e45540ec91430c3a0f3a043ceb302590186025805b214600b401d90d100723cf404a8ddd20fe083cb8d83630842111c8aa91430c3a43e49ea898880b7097c01640398072012e132802c807300e479e802d221a016c78f804b00c6097c17390a305b63dd40da809524ae43c4015808c80b700b402081f50e12016c12f808680b700b412f910d02a207d40168041192e434401c87091d66428c030915503fe41fc02d829d24510186886814b1eea05440fa802d0082325c174915f00723cf47598633068a0c5492b8789166623c48a1842104c500e6016803900c23c7a046c29111e10186030826521a1018602081f5041207f48aa907f00c257fc7fe81ba807300b40fa826521a2026c0dc81530072455412f8034807307d401d8f710242015c04585771d6607fc886907f051e053491495a50262105482d4035805a099401d8f710372054c0908057011615dc75984430a9e00b43848ffd22c230cc4278298805b40f401a802d0072023478f805703ea3acc202915503f60852046c20303f2028201ec14d221900e601a802d00723f6401e8f1f00ae434481e81570c96450c31581b111be25bc886814d058e108422790f922a900f6046803d20fd023601a8039050a02ea01ec03921a200b481e803d1a9900e681e80391e3e00b401a827920fe4d4401ec08d11c500e601a8057005a00e48aa822f080900e681e861f006a071446a827904e641fc0c090a2805b00d481e8709229a00b478f8057221a025c04e8039045603cc7ba9155081600c430f8645289a237c4b7867d084210a4045803d2285027601a802d1e3e44340808219006a45340168f1f221a434439b8159207a455401b809d2946108410d41598462040604e84b4812f40f404b90d1017607dc0ac409783ea40f4079915503f6025a079d03d00723dd40188eb30472450c31580372d420d1418a842122c21db492f915f2a3a295a050d0d1012f09e483f402d812e434401a903d04f241fc0168273214500b60fc802d030223540e14097854602ec81e8203229a1cdc01a8285043d00d681e8f3d012e434401a8f1f040602848a684a30e6e0aac47d88f723f625b42f69044811b235c04640a19e7a025c01a8f1f207a132c8688203005a023446e88d7114e23e456282ab08421caca7a81570a01023641281b122aa33ac8a14035812e434481e8035011a012402d907f03ee425c47188d70362450c675866f22a9023601a808d006e025c868903d04424554050808901be00dc868903d040a02ec04f802701b204d40808f7500625134018961e806b023404b80bb21a2037c79e903d0e121ddc0ab872b013e2ac401a805b0d9a41fa01ad1430c5600d401b802701b203cc09a81011aee3dd2079c03701121a84a10408d806e025c8688f3d0e1202348a684a30e6e304c8df84c708d60abc20e8bc90111023604b90d1207a132c04681f5032e087402d91550c3e055c32591430362237c4b790f9084203ca0cbc08d03ea3cf481e907f00a2425c47188d7099606c48a18491088e03cea7a8500811b025c8688f3d207a023483f805103ee425c47188d70362450c2238877011d023601b809721a240f4046971b22aa028621084470c3e081487c9143131600d46a840979e7a40f475982451e3e096c851925711e2223c04b914d01e6065c0508215a0fe04b6096910c832f07d410a822c81433acc85a81fb221a02848aa40f38ee2458204bc2451e3e096c8518f3d24ae23d448e8e7522aa23c48fd8037207a458404b971d0896091a04bc7091d660a84886809714b6065c079940a848f0f548a142459e7a012c8b0824504b6055c85192b3093e128c8a6877109f90916025825b21464acc25194f48473112c0cb9160845b42d483f41c7a21a1ff40e3411782fa3dd2037d0d1022e4552026c1fd009a01ba10cc21920fd08863b59160843f41fc6c68d4c82b30a1483f413382662e6a02cc12500b20562108c2b12b19054e01b809b02a507be0b385850331078e158877883bf027c0bc8055092a13420ecd0d122aa) (ReplayFast.packedGroup 6 0xfc01b8283050a09a40818171039a042a01bc03f02e205f46e5810301fa042c3ed83ab056e0c8416e8a4e805f1c748e09635056202ec0bb824d02e2027c06f8023005a000c0d98157016600dc01c877700920144085804b035a0134055802f00aa009c6b88db50c062a5a02ac71d2382042c0d6963502d2039c8f38c430719013638e80cd02d203e40c1859528d253e402b404b82ae02cc0d9871d238258d4158817902fe099c0be836f093e0334073803d0c5e479c1248c2d2d5900f600b95ff02fa05e407381570e565bac17b8c43029a053c16a8e2106ce1aac30b803d207e45147bb8f2122c6214c8a7403d9ee61ac4387804d134600f48fd804b0392406a028d29d04ce372a024c71306aa0bd41788103068d00de15880b30176027c06f871d0e56000c01b85450a1e3af47448eb710c2009c3b582830092130c1b08e66806f0ac405981570176093406f803702ce13d46e5817f15b500de15880b302ae1c748e080bb049a05c404f80df004600b40858075006e015402884eb0aee02ac01782f505ee35c412a8027144a051c220840505aa153c32087d903e1014638e91c1005a05c4011810b056202cc0ab80bb049a037c27c84031b460844320824910c20a24081805106bd015615880df0176055c059871d238200b40b88023021601d401b8177049a1cac00181df00aa05f427584b709660bd417b84030a06064c12483170c821dac20d805a80eb5ab40d684eb03bd00de3c7871d238200b40b880230216132c15880b302ae06ccb1a80bb02ee040c01b81df09d636d403880f5001e140cb4940718db6050c1e08975252a01c405f944f0f923272038cd472b7e348201bc71d2c6a040c15880bb013e037c01b84f900a236d4108835f00af5a841448d6e80a3107404593be806f040c2bb8d710c8e081c01382df01cd008e01182b101760a24142809f01be1c74126807104221ddc11b8051006e240402b80d51b960e3c3a3808903be113422088471a9d01c634a82e503a9014615880bb050a027c38e8777046e08d401b805720b613ac19f808880470ac405d871d03ea00b4395800300460e641d7828300b601448698f3f210201c411b8235061a0ff2038c1f50d421a543b5914f039e11cc23c94b3228901460fa872b0d62014479b8f3b0003193c711870b000201be28589a280a307d4395805120c601bc83d876b046e08d41868fa080df128c08882aa80b745947a0908500a301441b040238562037c38e802303222172011c71d05620a7c0f293b30176027c06f805b005a1cac43980230b2a16842d186cb10c23e64124853f0d2a1ddc24480ab093e59a403780bb013e037c0fa800302fa06bcb1c813510ee3dcc19f807f004e036403889a30e1e443a038d1fb116a36ac077402390e61c74158829f03ca4ecc87680bb013e037c011807110c21524865871d0562037c05d809f053e079c0f280710e3a21843ea82b10176037c016824d02ae0e743b584f908420da2038c5970b4a01be07e81828047027c11f80df00b600b4001817d02f2018440782e51046055c059802704d207d40d7812101ce0b0c23183ff29fa1e3c0378023227a18dc89c406f82c201bc36f810709aa4ada037c8b309c64a2c41981a5139e2754487897106ba0594a048cbe80c30894430405b90d6139a026cf1b229e41ec10990cc8097084c137403d9e423bfc7798f0b1e3211e40b540398e3a078a016c8711f160034818802d007200ee0088871021a2e3461592af2daa2f8201cc02d10e23afc75d85bd1b6200347c58d45021a00e45c28b81081a084436986650b222dea01cc00d021a21c40ab85d101c649ec01ad2af17ad00b67c5801102e2001e0ab85d101f5000e003802d000500762de813680070074001915d10a2458200ec007001a04342de813702e200d400e800322ba1ca401c8bef172e2fc45f98be900761e3c41889d512e250e45e092a116fe3504003800d021a04540b880030b7a04dc5f9803b0f1e20c44eb89ad0e822f944ea897128722f044e791ef22ba45844268a0d1d623ad45e9815d102a2f9c1f3923102c25b0c0b281870b66128201dc0070a62457a01cd161000e00342de813700ee000c8ae8849000e44ec7ec819f003a02645ca8b7d2d120c9c88640358022001a00ec0070022001c0b8800d0076443401a81f5000645741a38039184e0a94868827f04ea0074950913b17c20e0c5c6403982e207d4003800d021a00ec8868347006a000c8ae803927162f7c93d9161171621447cd403b800e05c42de803503ea000c8ae8bef002204dc5f88bf30cea455432a925f0d5a457c2b78a7307b500e61528003093100d6003802d90e24582003c1711fb24584001915d02ae00b401a8185000e00e4868827f050209ec13a913b1e7a41fc8518051012a030c45688ab111e23bc4d282410be242540f081bf05f20e045f380a701c20f945f94039806a066c01681f522c2001c0ab800322ba00e48aa8d5500763c7c0fe820320fe071c81e403ba2be023c558914309ee058428981168073081410481ff0071001e001915d0eb61d4c8689155041207fc102800700733c7c83f8259207900d60169161000645740d780350eb61d4c868800722a900d60ab800322ba00e401a914c8073000c8ae8157225500b60ab916100064574016914d0eb244aa016c1570006)))) (q (q (ReplayFast.packedGroup 6 0x42a07cc171031103d60b88ed281e705c41ad40ef82e213a2075c1710959039e0b884da81c305c40f440df82e20bca06cc17101f5035e0b8829681ab05c44a140d382e234d2066c17124d903160b88986818705c42f740c182e24e6205dc171141902860b881ae813f05c45f8409d82e22f0204dc17117a5025e0b88bec812b05c45f3409382e22dfa046c17117e5022e0b88b96811305c45f7408582e22fa2040c171110d01fe0b8834680f71e3c926801280eb2dec3d08b7c806f040c6f8897b040e020401b845e80e305c47fe818300b606bc194897a804f205c27280270821015676085a6803b369400e88670c6a0e7a028d27300250136483830705fe14bc1a9404987024412011cdcf05b6068a009c013009a008c81c8bfe8047014403a802300910146009804d27d23002026cb810047008c009c01317f9008e0d9804d00a2001c5fd80751802303c011404d80ea001c5fd81b3007e2ffc6078c00807f103c136402380ea0e0c0038bfb06ea29c463f8521023631e2009c19d17aa01c40098bfb17d6067c01f8dcb00e2004c5fd8589033e0044006807516522954592845b0099004e038816700ea01ec1c0872b0ba201fc00982a3054a284c5ff8b99075e412427a8bf709fe015426b8ec11802205c2e481cb0046169c041c0ad0ae5004e03f807500f60e040098c0117fe1f241da401380fe01d4038807b070229f403a817317fe157c3e4801280ff01c4a2d8c0100ea01c403d8d8120922d9a038c071170101ee03f8bc280e301fc5e1807500e210945ff8a1300f60f94600407b80ea01c4028838520ad01c65fd800d16ce06745fd801100ea01c45928dcd25320b4c708407180ea2fec0718bf517aa5b540388c0080f34a9403d898f00f101fe03a808500fe02246078bfb001a020cb6a8b668113021403a804900ff0224045807f1701022e00892a119cd0226044801117fd0226042807517f612bc02840878706124a042cc010b92284c08e407980f2081a041d38b17a901fe0b88539017a4c9c90c816705f201d45fd872b0dce01fc5fb84ff060a2d9ca2c8973277602148a98ead119e020c69a88870e1203aa042c53902ce27045ea818b00ea0dd402f8c00810705c40d78b99066a2f0a03fcbfb10b61b9c5fb407582e22f92038c86706ad01be4b9816323de03140c64067839611a202fc5c90239016e05985d280932e04024805b03363e7ca1d921924ee22cc1bf805f00ce0dd46c28c051b8d019e05292b71b8d017e6e48d9f0f42382202dc04900aa015c5e1400982e2221c0044057831600f202ac05500ae06746e4405782e231ec08c85650f920be43ef83750702385c73e8d5b123e1e3c07489070a2e0c0a02ad70d12fe24a470b8051833a2f52025c823074e059c28485c301821772024c04900962e04026cbeb01d200fc0cf85bd264e01346ce8acb2e12017c4ac84871b0901365f580e9007e067c00694d10b7a560458e859900be0dfc6e383751ab5012e00694d118f230c43cc8beb033e03a4b848683264e26fca048c58809314dc5c0403d8166020a01dc11f0abe588a01cc37f18f900de0b69130806b059c134402f8f9e04a2013c7210e4a0e4a00fcd75003d008e40b84110f521eec1f78698803f09244a1400782e221c401390710b7a4d240068f8b02ae17440088007005e575c95780350046058400885bd26923e2c0ab85d100761e6400f4035908a1e143c192ce803f459c8be8375003e2102017c5bd2692055c130402d96fa11dc5bd400780223e2c00340279f16055c2e8801101f616f49a4802d004d008e6068023171d00b60ab8ab8803f007c5eb4027a0e200340868f8b02ae009c6068b832daa00d2013c1610a0a00b40088d4520e216f49a4800d021a3e2c0ab85d10b62009c5c68b8517022e3c2e68461081a13340e8837506f22df441e86b2804f41c42e88011005a007c011c0e31855007e1ba80e3002f06745f0400f8ada2e7a000c023005a1cac001871d0562037c05d802f006e009c0078001096a036c00b801f207e3bcc3588e80803f1cac01c8db7003e235459d90d280733c8476e86b10c9e00c4037870a803f1cac349401781b61cac831900b0d263bfa007c29f1096435c821908503ee016a000c02d0562037c05d809f02ee00bc0118037004e00e440b881f0b4a16842cb824d0e3a0f0c00082f705de1e3c12e80170306003c0ab966b01ae377ca7e813300e1003e16b866906ce003a000c71d0562000c013872b003e3f6c7c782951f421ac4000401f829e007c0ab871d056202ec144802d013e00bc40f859d049a00f4423943b042d00f606f87790eea0d9c27c401f828a053c0a6871d056202ec1e1800301be00bc01380390b4a16842ce85970e56127c069831304ba0b7c01e84b92396435c8b29085003e3c8a01ec0030562037c05d802f0046009c01c859d049a1c7401e877680731f6c1d5832918f9009e38e82b101760a0c0898285005a008c06f802f006e05dc0b880270072042c1a3865080733b0c0f6939503d606bc11e862f0c7650840494027856202ec14180270fb60ca41fb4027856202ec142802f0b4a1c74016802301be00dc40f85a10b3a165c0bb809f00ce13240ab80b30306009c00b81252d260974125814f05ea472c3178774804f037c01395ff03e604843bb86610aee13e201bc5a5013e) (q (ReplayFast.packedGroup 6 0xe1469d401f8032000c002855d08de2e2c44e8381033a2df200cc00500062e8c0048b9313de1f7c00c8b77025a412409f8ba1021a2e7426b943924fe516200ccb9313de1f7c212838517420034016807f220900261d580092542003400287df291a01dc9c58be3010e2df200ac19d17bd00263ed80030fbe0eac06a8729000a002415180d7002a017c0619671136d00561d580190316422472140098fb6000c3ef83ab01aa1ca40028009021a0ca463e827b217500261de892725ca1f7c004801517422e8c5ce84d728b100561de892312e214a433c8ab700263084a3d85c08007000c00a83290fb60eac1fb40158006001c158871d07564f7c3d985970b4a00f40508fc726b63f72001c1b3000e00143ef8003222201fc824813502060054b758f790f9205842ab9409137e4a5400f82db21e60374018831b110a10ac019881123d248ac1644031971e1094612401f800e007a001c005000e1f7c001807f05d2005400fc01f0062309200ac01517a100c6824801f08de2e3a00fc00720920004367883113aa25c4a04855d085a080200acbcb181e41245bd4003800e0ac4002871d000616542cb85c30b8e058400a837f075e4adc100401580c23e02001c00722261c7415890bb000603ec1d787b3002a0004817875f221608145c98ba702b62e8200ac2e305da02cc056816f0069000e3ef91130e3a443c15890bb0e5600140318df102063dbc00a82e30c7a43ac06e801f15362cbc3e082490efe199c001910f0d620b8c87581b721763a6c0188577002658c488586190c8a19e44b4403183a6040c6f8806500b20b0412f80b10625007e3ef8007209204d4395851101e222c445d896d11324984387849f0cce000c3588f330e161b6423985b5005219143269185040100560818f6f026a000481785b70ebe00c4288910b01ee081445b80a2800b02ec00280070662025c046855d014e0b140d0809a800b02ec3ef8089002a02743e4801f000a040403f8055025a44140ce8093070e026a002c0bb0fbe042c0068103012e00147808094803f027404580890cea1f7c00986ad011e1fa400689c7012e038405392e51182031200ac08b011219d43ef87db0756067404d812b003e0364047810b0652376463e80150b1a0732047c08f01ea3c7206cc7db011219d405d87df025204042e892a1003a024c0718815012a12141f38160803f0eac3ed80bb0af61ab4300862f003e1744950948d283e0f9c06c412b8116022433a80bb0fbe4564356812902020074b1d8815090a0582094c10b2e45049693e858f076d01d600380751716024cb3d809880eb1c1c00b85d101c6013cb9c809480df005c0b0806f17d603a4b84895913aa04b407680bb07da281a037c00d13d200b403a809313d201bc5be4099810e0034094812b024a1b5c04c813a825b00b42cc412b86ea14dc5be41258ace142441485bd000e000c637812516fa059c0ab9214824b0494094c53713d104960068099805a01ba043c017001a0434b6a85d101c604ea00ec02d003a0034046807500de2f8a03ac823013100b600b85d105a60ebc0168b8f01c6075a016c055002e0ebc1d5800d021a17441d280870ba216f4006810d00ea05842b3802c80eb01d4043c0e32daa04ea02ac2d3011a001c044800d021a005c1d783ab074a024c04e809b00aa004c15f952e80ab003408685bd0ade26749a583da802f067400b800d021a027c5f08055171a021cb6a8c2a810f005c51c82d280df007403b4055802e28e405c401780de043402a8b8d002e309c611809f033a2f840d98c2b0b5e0dd408d848b02c101be02a8b8d002e309c61185cb013e28dc03181350abe02840948bcf070a04945f0967b010e05840d98c2b065a2b7c21f86a900de00ea094c56b024b01545c68017184e308c04f92db23de25cc196812480ab005c6138055024b06cc6154087984616b4095405580aa2f3c51c803c80ab06745f08c23013e3604013d0490219005e0138b8d002e01541fa8be080ab1cac0138b8d002e205c2e481671846027c0438bcf070205ec0b0919712fe24a49e683bb174a0a8c0ab813f075e072c05684fd035615cc02a4087804e2e3400b85c91472047200bcc23002e1cac040812526f204a2013c017021a1cac611809f025a2f3c013808118564de409940278286027c51c808709ae137426f8c151816009c009412d802e0614050810d013e308c39582f9070a049443f808101d24d5c0ab8be1181601c626e8086802f1cac611812d12e647bc0388131002e2e32098ca7d0261005e5e7809f25e2005a096c55b232e04b2038c72b24322e3409b813102ae01c40a1d2c517c101c60b2809f0706308c60585ad138601c209bcc27013e0a949078ba480e30eec04f4037820600dc03841319846027c0408c2b02622e340ce8133895e2f82098c09f033649dc7ef837517c104b60b0801307225bec605412997c2027c935881718562b040954125821a027c6118bcf025204940b3812d17c2360461585c92682512440b835714d904b65e7812908ae0492094c3af06fe04346118c27171a055c1d28c0b17c213742494125813e02845c683851fcd03be0778094822f0b0c06f411381d6471c070411182e224ea00fc171003d042e0b881c0820f05c40c7410182e206a207ec171034d02a60b880a8814f05c405340fb82e2) (ReplayFast.packedGroup 6 0xdd4610894d2afe055c6034035833a412408680150012360401a8bdf027e2f648a8813a806b043408c855f065a25dc98b814112e225d44a3858101d2360481c8017189250e4b03816102ae1e3c902801317ae29748728001105a5b9a00ac05713fe02e422b805700122f2c01a8bbf0a42058400a90391799005604e919712ea4a545828014806b015c4ff89fd013a059c0048063002e00d401e8bcb0b5e1574b86897312ea25dc4bf93bb128e4a544b8893f1252010c0cd810d00620edc1de837f008e05842e18049177e23f40d0813f0f1e1e445e392f514a648142a083e9002606644e8840d09a602f421984ab239e19ac23388e48093059c4118a2710ae1b2c060853f2c720922023c09d0f320fb446988310a522efc3e1873b0ac253ea021c009002e015c01e8bcb2e1a25d494a809d02ce311c0b083ed07722efa01ec167030a067c623806e806b015c04e800906ea115c5df403181d2043c35a400980123094018810d0abe00f45c7813f182e00d48cb94592a0a05842698c0d021e014201ac009184a0234018810d006a00f45c7819d17a22f8c1c0813f182e04642af85cb12e625dc4bf8971262e24a40a083bb076e01ac1518157181a16b4230804d03b607f45d381cb046e08cc33283412c0e005a01ec031007a06745f1403d8012309401a8bd1011a0e14023810c806300d45e88009184a02348248b8f0062005c0ce8be302120f4a01ac08d0fb600f45c783ab0092483c01a8043002e0e0c19b8be318fa0e84143807c809300f40468b8f021a01241c18a3e809300f40048b8f184a4e2c5f18047ac3a47bc4b996e503ad00260088008807b290401e4043806a005c0088c25011a0eac4408c29136e011c02183bb014203f429c8c17017a11d2023c035002e2904022c3ab066e049c1e385790fb60b3a021c32b1f9100d63ed8a410fbe0024612803501860eac2cb85a5016600f45c780bf1f92060c05682dd039a05d201ac7df0012290404680cd17c60e0c01e8b8e80531f7c01a93270052002201acc25009e4c9c5c4402980ea010a00ec029021a05b43ef8c4727160ee40b0865f003a00d40048043809e01ba01ac031009e2e2200ec5d1003900a60b687df001a466c9518161254a31749c585950402197c3e48425006222145c1879907d63c042118029002626ec5c5401d989200c2007c0b3001e0ebc0ca819d003a370c1c581bf1005003e0ce85d1001e5a2421289ff0cbe2efc2e481b300662f3400f8079021a124c26e801582ae2f12007c19d16fa2dec1c0855d001e02945c7400f801e072c11d8b7b0f9227a42ae85c9036601e45c5810d01ca50fc009947b02c216aca13919709e601ac4bb80e912e20b0473f93dc801f06742e88003001e007c0028161171e16ac40b81b3002a10440114033884a2d345e6402396f62e2c5c186750d8d00765038bbf1b9610945be4015801e005419888170f1e05843d487bb06760cf4022801d012e027407385ab0f92513a00ec01d003f2ddc5c984251741007600e8b7b17161aec5c4401d803a30845a68bdc803b465c2128977179a25c48bf40158fbe17fc30880bb13de27a407687c10366281c5a68a30801f000c007801d017603b43de80051481003e00187df002a04342e1810f0306480c9028f6d0b4a003c9fc80c300fe3f3c7e68ee5105a01b200ec10f00061f7c00a85c3030616940b4816d003a007c01180412d25008e2e1818302da0c7c17187bd1f7a097c7d28351013600145f1401f863a030a00ec07f0f7a030a00ac01502ae06b200ad6eb145602ec4f487bd270e109432f4005809e03fa001c015000a000c3c787df003a172440b8843107e219400f80a12dd605840818023156a0ca473086390a19008e2ab87df0142042c0118c2117422a845e54023817e4bac5bb82a51715007e00e85c900061e3c40b88430fbe007c01996eb00460582019c07f1f8d008e08184091b59007e00e83ab0b924e3c08e81bf037a200c503401d802a0014001878f0fbe006400e879902c25bac7ef8081111203ea00ec7df011a2e3c0188bd1075603347758fd280331e3c05096eb02c21e641e68b8e802b000c3c787df1b4a14cc004ca4100390016001878f0fbe41241d780052542166403f8396800b0014824810d02ce000c3c780090176025c0808325011a029c2d78799286a10dc0b080c9019e0df40094009875e002400a82b10e3a1ecc01e401580124fa41589049021a00141d780030f1e1f7c03f90bb033a005407482f702ae297479381610a26441a00ac01517962f4419685af12ee39dc12b401580922f8c2c08bdc80131f7c82480050012044404085c900061e3c40b884300fe3a6c09f8167008e3f1a004c16701a650d40c582810526008c7fe815301b500161d79049021a059c3ef808b13de16645d0813f173a00145d184d728b225cc4bf93bb125206745ca85511726034ca1a8709017a56640ab8b9a800b04fc824810d01160ebc4f785991742059c001878f064a2e9ca06832d12fe24a45298a730096010c2a08b95077e15447fe8b928007007c82480190012000c0028033000a00243ef807f003e00640018ab7075e012400a401f8032001400480030fbe007c03f8033156e28c45c58425070a30840169104803f00640048003000a007c019cab71799007e00680190006001400f8c211712))) (q (ReplayFast.packedGroup 6 0xebc0d584fd002a169c0019137222a429c1a890f7037e006404140038002205c00781670b92001400883af001a00244328157027e06ac27e80150b4e001c00b81350202006c001823b0105006e1a6834b07664264848908b037e006611d811d00fd00560398ec1069a3ab2008c157001e059c000800d0012219400388170b9204fc1d780ab03de169c2a28106801f055c0068007002e00241008135000221940808005002202842e4811d001d00464f48a3100e22862006c007002e00042e8858905a627a40ab80e31431002609a8011001a0022008c135001a028400080050b92205c41f8c931fa20b7c7e2835124b63eb2006c00106ae17240b38817075e4a245369448801302847ef4007a75e0002002c001000a4ebc00b4005800a2efc0008a0700bd00160008a0706622f7c04d8005021a0b4c5ee8565102e17243e48425023250fc5be801328f605848cb942712ee01ac4b894092c0e1e3c33288432e3204fc82e4005800a005c0068bdd000e2efc90c8b7d017e00042e481030306057c04d87db0aba281c0d9807926420ca46ec8bdf172a15dc2c6971b00722322003c09b001a2f7400280170002109453e8b7c800b281c1f28001833a001400a800116f6001c0138029001100060038135004e005400480190002004400b80350142013a008c0010032001c013800900c60044b6a8bdd00360f4a000c02700320e1400e83d30012001c00a8135004e00641c2801d002205b41a4800501ca018c00d80010f1e00f4092401d81da001c0138015000a04d40728009002e00743e480a1005a554c1618303120e26f4a1c88d308c900660ce8007004e00540048b7d1b022e2400880348003001c09a80150002311cb1d80a0800f04340038021002d001e003800d000a009c00a8009181e2dec0128b7d003a00640ad4025800a00540138009181e2dec3e4881506ea3ee424089cc8043040c003803f0a420d0c0b0919712ea1a0c017812100a6055c0128bd70042072c2318251002500be01f80070a4205842bc81030686103c0ab8025005e0014b4981cb004100962a98027002a00241ba811b0d860092010c02117bd00961ba88fc804300140138015177e2df40108b94800f00540068b89000a2f2c0038017007e0024013811f020614841a181610b6606745ee881506ea256c468857f11960a8c06b823f252a019a003c015001a055c1004001804e00240008375000a001c0b08001004e00241ba811500c60e1400d80310022594a00dc3850ab2173c3f79197007614b42c0801b02c625cc48591ef018e009201ec02700120dd4b2940318ab204d40028009002e1e6401887c928124c2406f4007833a2efa000c161000a009c0048001000e0674014d6d5177d001e08a80090b66009c1c2858b024a4c3c3cc86d702ae005c0088c068003045409a80090b66001401380150002162c02e8799002e0044610855501f500060028015179a001c07d8bcb014215540004005800a00440028015005202842078044805300a401e80270012010c1ba938b17b9010e002832b1f8d00f600880048053009c00485af000a1f4c7fe85210656593c9c58161021a154c8cb897312ea25dc8f78683262e02dc01492db022a00f45ca8deb1caa004c2ba83fb0122016a01ec027001200142908161232e25cc8f7964f021a00a496d85af0656154c4ba8683016e4e2c1118bdf00860dfc01e4043839614840b0919712ea1a0cb27810d065658cc0ab8bd7020a094403d403d84763e02014c027001200142908161232e25d494a938b002a2df41ba8fdf10d62e2c5828157170500160138017007a00a4000c009004e005c0278015003a2df440a80050aba17447ef928b11fa02043c787990d9e0584000810f02ae297201ec03d021a00340218017002a009c0048b890032011c5ee83750706059409c4047807a043400680cc8087005c00a803d021a003400c8027001202fc2d7855d2b6225d494a92c9019a2df201ec015026a02849c58035800e009c0048015006a2f7cb6a8b8a806b021c04c806e804f055c00a80930176002404a8027099600d404f8011012e03bc2678365010900d604a80e30ba2133c07780f3010a02a420a843b13761c6c04d859b0b423f0c21a837f14e20432013c095002a024c013801701c6005c2ae80092bd625d42e880f90152005404980bf2716026c6298161188e169406140278176009c04e8045002a024c9c5809b02ca14840b0832b0022025c3e7810d022a552c1bf83f6804f004404b852102c223044b991ef002a024ca62803c802b002400a82f9004e02ec05c80a902ae03bc0048027002a0be405d80b90152025c07c809f0a4205844608975128e00d401ec19d013500d60048027002a0be405d80b90152022404a86d701f2027c04b8a75021a046401a852102c216bc0b38815020a144c2c184f5010900d605d80b9012e29d4086855f0152022401a80b5012a03444bb9317027900d63e780bb017202a401e80e701de03ac0708113006a02bc25f85750a1e0f6201ec521017602e453a809702c223044bb9317021a157c09e403581de03ac0658112804f002401380110079009e0048015006a115c0138bdd097a0dd41c080e9020637dc086402797d62f74013837507020be409a81190086005c3e48e171cfa247c3c78907022e0c0a021cbeb2072) (q (ReplayFast.packedGroup 4 0x2fc8cb8b83171625dc0048cfd12e2004c9ee82fb16f643545c24009800e005c002800d02ae0004001810d14fa002c1988201017e4b841e0810300121724231800f00462ad41948036801700140008003021a29f40068007002e28ac05f89e8800b000c0868103000229f40ab8009001a001c00b80050b9206cc100800b002a15dc0089321017627a401989ee8017000c0868103000217240c1815713c201e40df800a802b004c00081b3000e005c35680152dae17ca00ac157001a00040d98501055e3fba008c1831ae20554103400f800604340cd800d000e082a004c157000604340908103024e0024b49833f00024b8400681230a9a4fac0038017000a08041e0800f003e00cc011400f8006043400092e1001a001c00b81230a9a049c9f582010782048408180092d260cfc044809d01de34ac0454009800604340008817037201042e4836e800700440068001001221940078157000604fc0d540038002003c006800910ca055c001813f09f9000e0018015000e04d400d80192211006e00a8003001e001c09a8005003242641a683af222900660e5807e802b000c0ab800f02ce0004006800910ca001440b85c9075a04bc29c94a513920a340158069055e0052001c01102ae003c0b38007026a0034000800910ca001440b85c9027e) (ReplayFast.packedGroup 1 0x33a000440b8007002e0034001810d02ae29f497081610aae001400583310402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38583 : (runProg 6 (evenMask 217) (s38583,get4 s38583 0) p38583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h28 h64 h70 h72 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3098,(R (R Z7397 u16 16) u64 64),(R u1 Z3 1)⟩,⟨Z999,(R (R Z4003 u8 8) u72 72),Z999,Z999⟩,⟨Z1778,(R (R Z4874 u8 8) u72 72),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z5781,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3307,(R Z7536 u94 94),Z182⟩,⟨(R u87 Z1184 87),Z4230,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1967 u6 6),Z5027,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2653,Z6438,Z2653,Z2653⟩⟩,⟨⟨(R u78 Z496 78),Z3555,(R Z7726 u64 64),(R u78 Z496 78)⟩,⟨(R Z1382 u28 28),Z4560,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2101 u72 72),Z5304,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2783,Z6801,Z2783,Z2783⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3765,Z7834,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1573,(R (R Z4775 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R Z5504 u22 22),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2902 49),(R Z7277 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R u109 Z3145 109) 127),Z7429,(R u65 Z30 65)⟩,⟨Z1027,(R (R Z4024 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1837,(R (R Z4894 u8 8) u72 72),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z5854,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3351,(R Z7600 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1200 87),Z4292,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2000,Z5199,Z2000,Z2000⟩,⟨Z2673,(R Z6550 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z542 107),Z3615,(R Z7754 u28 28),(R u107 Z542 107)⟩,⟨Z1411,Z4604,Z1411,Z1411⟩,⟨Z2204,Z5370,Z2204,Z2204⟩,⟨(R u127 Z2827 127),(R Z6853 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z809,Z3820,Z809,Z809⟩,⟨(R u127 Z1611 127),(R (R Z4794 u8 8) u72 72),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2325 109),Z5676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2971 u26 26),(R (R Z7311 u16 16) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3208 u94 94),(R Z7459 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4042 u8 8) u72 72),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1870,Z4948,Z1870,Z1870⟩,⟨Z2574,(R Z6170 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z318,Z3434,(R Z7647 u28 28),Z318⟩,⟨(R Z1253 u72 72),(R Z4360 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2043 u111 111),Z5254,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2713 113),Z6606,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3656,(R Z7776 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R u90 Z1454 90),Z4684,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2230 107),Z5410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2861 u64 64),(R (R Z7144 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z883,Z3860,Z883,Z883⟩,⟨Z1657,(R (R Z4839 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u109 Z2361 109),Z5714,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2993,(R Z7345 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R Z3263 u111 111) 127),(R Z7502 u28 28),(R u65 Z126 65)⟩,⟨Z1128,Z4106,Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z4998,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6350,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3498,(R Z7677 u64 64),(R u65 Z437 65)⟩,⟨(R u90 Z1341 90),Z4508,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2074 u8 8),Z5277,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2762,(R Z6764 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u45 Z631 45),Z3716,(R (R Z7793 u64 64) u94 94),(R u45 Z631 45)⟩,⟨Z1505,(R (R Z4739 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u43 Z2250 43),(R Z5461 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2878,(R Z7214 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z962 u23 23),Z3962,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z4856 u8 8) u72 72),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2481,Z5744,Z2481,Z2481⟩,⟨Z3054,(R Z7371 u16 16),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3102,(R Z7401 u28 28),(R u1 Z18 1)⟩,⟨Z1008,(R (R Z4007 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1782,(R (R Z4879 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z5802,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3317,Z7567,(R Z189 u72 72)⟩,⟨(R u87 Z1188 87),Z4238,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1973 70),Z5034,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2661,(R Z6458 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u90 Z501 90),Z3575,(R (R Z7735 u28 28) u94 94),(R u90 Z501 90)⟩,⟨Z1388,Z4570,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5324 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2787,Z6818,Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3793,(R Z7845 u64 64),(R Z747 u16 16)⟩,⟨(R (R Z1598 u23 23) u63 63),(R (R Z4779 u8 8) u72 72),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u45 Z2308 45),Z5657,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2934 113),(R Z7289 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,Z3158,Z7436,Z35⟩,⟨Z1031,(R (R Z4028 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1849,(R (R Z4899 u8 8) u72 72),Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z5866,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3382,Z7607,(R u65 Z237 65)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4308,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2017,Z5205,Z2017,Z2017⟩,⟨Z2677,(R Z6574 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z551 107),Z3619,(R (R Z7762 u28 28) u64 64),(R u107 Z551 107)⟩,⟨(R u90 Z1442 90),Z4614,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2213 43),Z5380,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z6873 u64 64),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u78 Z816 78),Z3826,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1615 87),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2329,Z5685,Z2329,Z2329⟩,⟨(R u90 Z2979 90),(R Z7324 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3239 127),Z7470,Z88⟩,⟨(R u87 Z1070 87),Z4056,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1877,(R Z4957 u22 22),Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z6210,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3460,(R Z7652 u94 94),(R u87 Z340 87)⟩,⟨(R Z1279 u26 26),Z4476,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2048 u111 111),Z5260,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2720 113),Z6646,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z603,Z3674,(R (R Z7781 u64 64) u94 94),Z603⟩,⟨Z1466,Z4700,Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z5443 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2866 u64 64),(R Z7173 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3864,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1668,(R (R Z4843 u8 8) u72 72),Z1668,Z1668⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5720,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u43 Z3009 43),(R (R Z7354 u16 16) u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3294 127),(R Z7512 u28 28),Z139⟩,⟨(R u70 Z1137 70),Z4190,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1905 45),Z5004,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2634,Z6374,Z2634,Z2634⟩⟩,⟨⟨Z459,Z3505,(R Z7687 u64 64),Z459⟩,⟨(R u90 Z1348 90),Z4522,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2080,Z5283,Z2080,Z2080⟩,⟨Z2769,(R Z6774 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3724,Z7798,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1513 u94 94),(R (R Z4743 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),(R Z5482 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2882,Z7231,Z2882,Z2882⟩⟩,⟨⟨Z970,(R (R Z3982 u8 8) u72 72),Z970,Z970⟩,⟨Z1731,(R (R Z4861 u8 8) u72 72),Z1731,Z1731⟩,⟨(R Z2485 u111 111),Z5750,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R Z3076 u28 28),(R Z7378 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3111 45),Z7411,(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4012 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u43 Z1802 43),(R (R Z4884 u8 8) u72 72),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z5814,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3323,Z7582,(R Z193 u72 72)⟩,⟨(R u87 Z1192 87),Z4246,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1982 70),Z5045,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2665,(R Z6498 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u90 Z505 90),Z3591,(R (R Z7739 u28 28) u94 94),(R u90 Z505 90)⟩,⟨Z1393,Z4578,Z1393,Z1393⟩,⟨Z2155,Z5358,Z2155,Z2155⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6828 u64 64),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R Z772 u111 111),Z3799,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u87 Z1603 87),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2312 45),Z5661,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2947,(R Z7299 u16 16),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3180 u64 64),(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨Z1035,(R (R Z4034 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1856,Z4928,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3412,(R Z7617 u64 64),(R u70 Z283 70)⟩,⟨(R u87 Z1231 87),(R Z4334 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2022,(R Z5216 u22 22),Z2022,Z2022⟩,⟨(R u49 Z2682 49),(R Z6585 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3635,(R Z7766 u28 28),(R u107 Z558 107)⟩,⟨Z1446,Z4628,Z1446,Z1446⟩,⟨(R u43 Z2218 43),Z5386,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2844,Z7046,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3831,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z5698,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2985 90),(R (R Z7333 u16 16) u28 28),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3246 127),Z7484,(R u1 Z100 1)⟩,⟨Z1077,Z4078,Z1077,Z1077⟩,⟨Z1883,(R Z4963 u22 22),Z1883,Z1883⟩,⟨(R u49 Z2590 49),(R Z6242 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z344,Z3465,(R Z7656 u94 94),Z344⟩,⟨(R u90 Z1286 90),Z4486,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2052,Z5266,Z2052,Z2052⟩,⟨Z2736,Z6682,Z2736,Z2736⟩⟩,⟨⟨Z611,Z3683,(R Z7785 u94 94),Z611⟩,⟨Z1471,Z4704,Z1471,Z1471⟩,⟨Z2242,(R Z5450 u22 22),Z2242,Z2242⟩,⟨Z2870,(R (R Z7187 u16 16) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z924 90),Z3874,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1672 u94 94),(R (R Z4847 u8 8) u72 72),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2435,Z5726,Z2435,Z2435⟩,⟨(R u107 Z3033 107),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u127 Z3298 127),(R Z7524 u28 28),(R Z164 u8 8)⟩,⟨(R u87 Z1176 87),Z4206,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,Z5009,Z1939,Z1939⟩,⟨Z2642,Z6406,Z2642,Z2642⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3521,(R Z7701 u94 94),(R (R Z482 u14 14) u26 26)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4536,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2087,Z5289,Z2087,Z2087⟩,⟨Z2774,Z6781,Z2774,Z2774⟩⟩,⟨⟨(R u109 Z659 109),Z3756,(R Z7822 u64 64),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),(R (R Z4747 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2274 107),(R Z5492 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2886,(R Z7253 u28 28),Z2886,Z2886⟩⟩,⟨⟨Z982,(R (R Z3987 u8 8) u72 72),Z982,Z982⟩,⟨Z1754,(R (R Z4865 u8 8) u72 72),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z5762,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3085,(R Z7384 u16 16),Z3085,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3137 109),(R Z7424 u28 28),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4018 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R (R Z4889 u8 8) u72 72),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z5830,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3328,(R Z7591 u28 28),(R u1 Z211 1)⟩,⟨(R u87 Z1196 87),Z4268,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u70 Z1988 70),Z5052,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2669,Z6526,Z2669,Z2669⟩⟩,⟨⟨(R u43 Z522 43),Z3603,(R (R Z7747 u28 28) u64 64),(R u43 Z522 43)⟩,⟨Z1407,Z4592,Z1407,Z1407⟩,⟨Z2178,Z5365,Z2178,Z2178⟩,⟨(R u87 Z2820 87),(R Z6849 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z776 u111 111),Z3813,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R Z4790 u8 8) u72 72),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2317 109),Z5666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2958,(R Z7303 u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3195,(R Z7454 u94 94),(R u65 Z63 65)⟩,⟨Z1039,(R (R Z4038 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1862,Z4935,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z6130 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3418,Z7638,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1238,(R Z4350 u22 22),Z1238,Z1238⟩,⟨Z2029,Z5248,Z2029,Z2029⟩,⟨(R u49 Z2694 49),(R Z6594 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3644,(R Z7771 u94 94),(R (R Z586 u16 16) u28 28)⟩,⟨(R u90 Z1450 90),Z4644,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2225 43),Z5393,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2852,(R Z7081 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3848,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z5705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2989,(R Z7341 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R Z3258 u111 111) 127),(R Z7492 u94 94),(R u65 Z116 65)⟩,⟨Z1122,Z4092,Z1122,Z1122⟩,⟨Z1887,Z4993,Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R Z6286 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3491,Z7660,Z406⟩,⟨Z1306,Z4500,Z1306,Z1306⟩,⟨Z2060,Z5272,Z2060,Z2060⟩,⟨(R Z2756 u22 22),Z6743,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z615,Z3708,(R Z7789 u94 94),Z615⟩,⟨Z1489,Z4724,Z1489,Z1489⟩,⟨(R u43 Z2246 43),(R Z5456 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2874,Z7199,Z2874,Z2874⟩⟩,⟨⟨Z932,Z3878,Z932,Z932⟩,⟨(R Z1677 u94 94),(R (R Z4852 u8 8) u72 72),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5738,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7366 u16 16) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z175,Z3302,(R Z7532 u94 94),Z175⟩,⟨(R u87 Z1180 87),Z4216,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1955,Z5023,Z1955,Z1955⟩,⟨Z2648,Z6422,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),Z3546,Z7707,(R u78 Z486 78)⟩,⟨Z1360,Z4544,Z1360,Z1360⟩,⟨(R Z2097 u72 72),Z5299,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2778,(R Z6792 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3761,(R Z7829 u64 64),(R u78 (R u70 Z699 70) 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R (R Z4769 u8 8) u22 22) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2278 107),(R Z5499 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2890,(R Z7263 u94 94),Z2890,Z2890⟩⟩,⟨⟨Z992,(R (R (R Z3991 u8 8) u22 22) u72 72),Z992,Z992⟩,⟨Z1770,(R (R Z4870 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z5766,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3093,(R (R Z7391 u16 16) u64 64),Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3099,Z7398,(R u1 Z4 1)⟩,⟨Z1001,(R (R Z4004 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1779,(R (R Z4876 u8 8) u72 72),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z5783,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z183,Z3309,(R Z7537 u94 94),Z183⟩,⟨(R u87 Z1185 87),Z4232,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1968 u6 6),Z5030,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2654,Z6442,Z2654,Z2654⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3557,(R Z7729 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1383 u28 28),Z4562,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2102,Z5305,Z2102,Z2102⟩,⟨Z2784,(R Z6805 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3767,(R Z7836 u64 64),(R (R u78 Z720 78) u94 94)⟩,⟨Z1575,(R (R Z4776 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z5653,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2921 113),(R Z7282 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u109 Z3147 109) 127),Z7431,(R u65 Z31 65)⟩,⟨Z1028,(R (R Z4025 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1841,(R (R Z4895 u8 8) u72 72),Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z5855,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3352,(R Z7601 u94 94),(R u65 Z231 65)⟩,⟨Z1201,Z4300,Z1201,Z1201⟩,⟨Z2006,Z5200,Z2006,Z2006⟩,⟨Z2674,(R Z6554 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u107 Z545 107),Z3616,(R Z7755 u28 28),(R u107 Z545 107)⟩,⟨Z1412,Z4608,Z1412,Z1412⟩,⟨Z2205,Z5373,Z2205,Z2205⟩,⟨(R u127 (R u87 Z2828 87) 127),(R (R Z6855 u64 64) u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z810,Z3821,Z810,Z810⟩,⟨(R u87 Z1612 87),(R (R Z4795 u8 8) u72 72),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2326 109),Z5678,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2973,(R Z7321 u16 16),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3209 u94 94),(R (R Z7460 u64 64) u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4043 u8 8) u72 72),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1873,Z4950,Z1873,Z1873⟩,⟨Z2575,Z6182,Z2575,Z2575⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3436,(R Z7648 u28 28),(R (R Z321 u8 8) u23 23)⟩,⟨Z1254,(R Z4364 u22 22),Z1254,Z1254⟩,⟨(R Z2044 u111 111),Z5255,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2714 113),Z6614,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3660,(R Z7778 u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨(R u90 Z1455 90),Z4688,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2232 107),Z5412,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2862 u64 64),Z7154,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3861,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1658,(R (R Z4840 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5715,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2999,(R Z7349 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3291 127),(R Z7503 u94 94),(R u65 Z127 65)⟩,⟨(R u70 Z1131 70),Z4108,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1898 45),Z4999,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,Z6358,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3500,Z7678,(R u65 Z440 65)⟩,⟨(R u90 Z1342 90),Z4514,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2075 u8 8),Z5280,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2763,(R Z6767 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u45 Z633 45),Z3719,(R Z7794 u94 94),(R u45 Z633 45)⟩,⟨Z1506,(R (R Z4740 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u43 Z2251 43),(R Z5462 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2879,Z7220,Z2879,Z2879⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z3974 u8 8) u72 72),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4857 u8 8) u72 72),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u111 111),Z5745,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3073 u64 64),(R Z7373 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3103,(R Z7402 u94 94),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z4008 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1784,(R (R Z4880 u8 8) u72 72),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z5803,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3319,Z7572,(R Z190 u72 72)⟩,⟨(R u87 Z1189 87),Z4240,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1976 70),Z5042,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2662,Z6466,Z2662,Z2662⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3578,(R (R Z7736 u28 28) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1390,Z4572,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5352,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z6820 u94 94),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z748 u16 16),Z3794,(R Z7848 u64 64),(R Z748 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z4780 u8 8) u72 72),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2309 45),Z5658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2937 113),(R Z7292 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3163,Z7438,(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4030 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1850,(R (R Z4901 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z5903,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3384,Z7608,(R u65 Z239 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z4322 u22 22),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2018,Z5206,Z2018,Z2018⟩,⟨Z2678,(R Z6577 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u107 Z554 107),Z3620,(R Z7763 u28 28),(R u107 Z554 107)⟩,⟨(R u90 Z1443 90),Z4616,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2214 43),Z5382,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2840,(R Z6877 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z819 78),Z3828,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 Z2330 45),Z5693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2982 90),(R Z7330 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3241 127),(R Z7473 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z1071 87),(R Z4062 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R Z4960 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6214,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3462,(R Z7653 u94 94),Z341⟩,⟨(R u90 Z1281 90),Z4478,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2049,Z5262,Z2049,Z2049⟩,⟨(R u113 Z2726 113),Z6657,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z605,Z3675,(R Z7782 u94 94),Z605⟩,⟨Z1467,Z4701,Z1467,Z1467⟩,⟨(R u107 Z2239 107),(R Z5446 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2867,(R Z7176 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u90 Z920 90),Z3866,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1669,(R (R Z4844 u8 8) u72 72),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u43 Z3015 43),(R (R Z7355 u16 16) u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3295 127),Z7516,Z141⟩,⟨(R u70 Z1140 70),Z4192,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1918 109),Z5006,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,Z6386,Z2636,Z2636⟩⟩,⟨⟨Z463,Z3506,(R (R Z7688 u28 28) u94 94),Z463⟩,⟨(R u90 Z1349 90),Z4524,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2081,Z5286,Z2081,Z2081⟩,⟨Z2771,(R (R Z6778 u16 16) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3733,Z7803,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1514 u94 94),(R (R Z4744 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),(R Z5483 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2883,Z7233,Z2883,Z2883⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z3983 u8 8) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1742,(R (R Z4862 u8 8) u72 72),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z5753,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7381 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3113 45),Z7412,(R u65 Z23 65)⟩,⟨Z1020,(R (R Z4014 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1807,(R (R Z4885 u8 8) u72 72),Z1807,Z1807⟩,⟨(R u113 Z2520 113),Z5823,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3325,Z7583,Z194⟩,⟨(R u87 Z1193 87),Z4248,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1983,Z5047,Z1983,Z1983⟩,⟨Z2666,Z6506,Z2666,Z2666⟩⟩,⟨⟨Z512,Z3598,(R (R (R Z7740 u28 28) u64 64) u94 94),Z512⟩,⟨Z1394,Z4580,Z1394,Z1394⟩,⟨Z2175,Z5361,Z2175,Z2175⟩,⟨(R (R Z2813 u23 23) u63 63),Z6834,(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R Z773 u111 111),Z3800,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1604,(R (R Z4787 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2949,(R Z7300 u16 16),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3181 u64 64),(R Z7448 u28 28),(R u1 Z44 1)⟩,⟨Z1036,(R (R Z4035 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1858,Z4931,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6022,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3413,Z7628,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1232 87),(R Z4336 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2023,(R Z5217 u22 22),Z2023,Z2023⟩,⟨(R u49 Z2686 49),(R Z6586 u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z559,Z3637,(R (R Z7767 u28 28) u64 64),Z559⟩,⟨Z1447,Z4632,Z1447,Z1447⟩,⟨(R u43 Z2222 43),Z5388,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2846,Z7049,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3843,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1627,Z1627⟩,⟨(R u45 Z2335 45),Z5699,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2986,(R (R Z7334 u16 16) u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3250 127),(R Z7485 u64 64),(R u1 Z101 1)⟩,⟨(R u87 Z1082 87),Z4080,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,(R Z4964 u22 22),Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R Z6246 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3467,(R Z7657 u94 94),(R u87 Z345 87)⟩,⟨(R u90 Z1287 90),Z4492,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2054,Z5268,Z2054,Z2054⟩,⟨Z2742,(R Z6685 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z612,Z3684,(R (R Z7786 u64 64) u94 94),Z612⟩,⟨Z1472,Z4712,Z1472,Z1472⟩,⟨(R u43 Z2243 43),(R Z5451 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2871,Z7190,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z926 90),Z3875,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1673 u94 94),(R (R Z4849 u8 8) u72 72),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2456 u64 64),Z5727,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u107 Z3035 107),(R (R Z7362 u16 16) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z165,(R u127 Z3299 127),(R Z7526 u28 28),Z165⟩,⟨(R u87 Z1177 87),Z4208,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z5010,Z1943,Z1943⟩,⟨Z2645,(R Z6410 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R Z483 u26 26),Z3524,(R Z7703 u94 94),(R Z483 u26 26)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4537,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2089,Z5290,Z2089,Z2089⟩,⟨Z2775,(R Z6784 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u109 Z660 109),Z3758,Z7823,(R u109 Z660 109)⟩,⟨Z1518,(R (R Z4748 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u107 Z2275 107),(R Z5494 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2887,(R Z7258 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z986,(R (R Z3988 u8 8) u72 72),Z986,Z986⟩,⟨Z1755,(R (R Z4866 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z5763,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3087,(R Z7386 u16 16),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3139 109),(R Z7425 u94 94),(R u65 Z27 65)⟩,⟨Z1024,(R (R Z4019 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R (R Z4890 u8 8) u72 72),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z5833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3335,(R Z7593 u28 28),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1197 87),Z4270,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1989 70),Z5054,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2670,(R (R Z6534 u28 28) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z525 43),Z3610,(R Z7748 u28 28),(R u43 Z525 43)⟩,⟨Z1408,Z4596,Z1408,Z1408⟩,⟨Z2201,Z5367,Z2201,Z2201⟩,⟨(R u127 Z2821 127),(R Z6850 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u78 Z804 78),Z3816,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u127 Z1608 127),(R (R Z4791 u8 8) u72 72),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2322 109),Z5669,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2960,(R Z7305 u16 16),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3205,(R Z7456 u94 94),(R u65 Z64 65)⟩,⟨Z1040,(R (R Z4039 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1863,Z4940,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z6134 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3420,(R (R Z7643 u28 28) u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨Z1240,(R Z4352 u22 22),Z1240,Z1240⟩,⟨Z2032,Z5250,Z2032,Z2032⟩,⟨(R u49 Z2700 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3649,(R Z7772 u94 94),(R Z587 u16 16)⟩,⟨(R u90 Z1451 90),Z4656,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2226 107),Z5403,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2853,(R Z7086 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3854,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),Z5708,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u90 Z2990 90),(R (R Z7342 u16 16) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R Z3260 u111 111) 127),Z7493,(R u65 Z117 65)⟩,⟨(R u70 Z1124 70),Z4100,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1888,Z4994,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3493,Z7661,(R u1 Z411 1)⟩,⟨(R u90 Z1335 90),Z4505,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2061,Z5273,Z2061,Z2061⟩,⟨(R Z2757 u22 22),Z6752,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z616,Z3710,(R (R Z7790 u64 64) u94 94),Z616⟩,⟨Z1490,(R (R Z4734 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u43 Z2247 43),(R Z5458 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2875,(R Z7201 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z936,Z3879,Z936,Z936⟩,⟨Z1678,(R (R Z4853 u8 8) u72 72),Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z5739,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7367 u16 16) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨Z176,Z3304,(R Z7533 u94 94),Z176⟩,⟨(R u87 Z1181 87),Z4220,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1964,Z5024,Z1964,Z1964⟩,⟨Z2650,Z6426,Z2650,Z2650⟩⟩,⟨⟨(R u90 Z488 90),Z3547,Z7708,(R u90 Z488 90)⟩,⟨Z1371,Z4554,Z1371,Z1371⟩,⟨(R Z2098 u72 72),Z5300,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2780,Z6794,Z2780,Z2780⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3762,(R Z7831 u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4772 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2294,(R Z5500 u22 22),Z2294,Z2294⟩,⟨Z2891,(R (R Z7264 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨Z993,(R (R (R Z3992 u8 8) u22 22) u72 72),Z993,Z993⟩,⟨Z1772,(R (R Z4871 u8 8) u72 72),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z5771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3095,(R Z7393 u16 16),Z3095,Z3095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3100,Z7399,(R u1 Z5 1)⟩,⟨Z1002,(R (R Z4005 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1780,(R (R Z4877 u8 8) u72 72),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z5786,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3310,(R (R Z7538 u64 64) u94 94),Z187⟩,⟨(R u87 Z1186 87),Z4234,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1969 u6 6),Z5031,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2659,(R Z6446 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z498 78),Z3560,(R (R Z7733 u28 28) u94 94),(R u78 Z498 78)⟩,⟨(R Z1384 u28 28),Z4566,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5307,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2785,Z6806,Z2785,Z2785⟩⟩,⟨⟨Z724,Z3773,(R Z7839 u64 64),Z724⟩,⟨Z1578,(R (R Z4777 u8 8) u72 72),Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5654,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2924 113),(R Z7286 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3150 109),(R Z7433 u64 64),(R u65 Z32 65)⟩,⟨Z1029,(R (R Z4026 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1843,(R (R Z4896 u8 8) u72 72),Z1843,Z1843⟩,⟨(R u49 Z2529 49),Z5860,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,(R (R Z7604 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1219,Z4304,Z1219,Z1219⟩,⟨Z2009,Z5203,Z2009,Z2009⟩,⟨Z2675,(R Z6562 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u107 Z547 107),Z3617,(R Z7757 u28 28),(R u107 Z547 107)⟩,⟨(R u90 Z1440 90),Z4610,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2206,Z5374,Z2206,Z2206⟩,⟨(R u127 Z2830 127),Z6864,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z813,Z3823,Z813,Z813⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (R Z4796 u8 8) u72 72),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u109 Z2327 109),Z5681,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2976 90),(R (R Z7322 u16 16) u28 28),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3210 u94 94),Z7463,(R u65 Z70 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4044 u8 8) u72 72),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1875,(R Z4954 u22 22),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6186,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3437,(R Z7650 u28 28),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1275 u26 26),Z4470,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2046 u111 111),Z5256,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2718 113),Z6630,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z597,Z3671,(R Z7779 u94 94),Z597⟩,⟨Z1458,Z4694,Z1458,Z1458⟩,⟨(R u107 Z2233 107),Z5413,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2864 u64 64),(R Z7166 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3862,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1659,(R (R Z4841 u8 8) u72 72),Z1659,Z1659⟩,⟨(R u109 Z2363 109),Z5717,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u43 Z3002 43),(R (R Z7352 u16 16) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3292 127),Z7507,(R u65 Z128 65)⟩,⟨(R u70 Z1133 70),Z4112,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1899 45),Z5000,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,(R Z6362 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3501,(R Z7681 u64 64),(R u65 Z446 65)⟩,⟨(R u90 Z1343 90),Z4516,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,Z5281,Z2076,Z2076⟩,⟨Z2764,(R (R Z6769 u16 16) u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u45 Z634 45),Z3721,(R (R Z7795 u64 64) u94 94),(R u45 Z634 45)⟩,⟨Z1507,(R (R Z4741 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u43 Z2252 43),(R Z5477 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2880,Z7223,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z3975 u8 8) u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2483 u111 111),Z5747,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7375 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3104,Z7406,(R u65 Z20 65)⟩,⟨Z1017,(R (R Z4010 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u43 Z1789 43),(R (R Z4881 u8 8) u72 72),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z5807,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3321,Z7573,Z191⟩,⟨(R u87 Z1190 87),Z4242,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1979 70),Z5043,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2663,Z6486,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z503 78),Z3579,(R (R Z7737 u28 28) u94 94),(R u78 Z503 78)⟩,⟨Z1391,Z4574,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5353,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2810 u23 23),Z6822,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z749 u16 16),Z3795,(R Z7851 u64 64),(R Z749 u16 16)⟩,⟨Z1601,(R (R Z4781 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u45 Z2310 45),Z5659,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2942,(R Z7295 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3176,Z7439,(R u1 Z38 1)⟩,⟨Z1033,(R (R Z4031 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1852,Z4921,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z5978,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3385,(R Z7611 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1228 87),(R Z4326 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2020,(R Z5210 u22 22),Z2020,Z2020⟩,⟨Z2679,(R Z6578 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u107 Z556 107),Z3632,(R Z7764 u28 28),(R u107 Z556 107)⟩,⟨Z1444,Z4624,Z1444,Z1444⟩,⟨(R u43 Z2216 43),Z5384,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2841,(R Z6880 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z822,Z3829,Z822,Z822⟩,⟨(R u127 Z1617 127),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2983,(R (R Z7331 u16 16) u64 64),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3242 127),(R Z7478 u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1072 87),(R Z4064 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1881,(R Z4961 u22 22),Z1881,Z1881⟩,⟨(R u49 Z2586 49),Z6218,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3463,(R Z7654 u94 94),(R u87 Z342 87)⟩,⟨(R u90 Z1283 90),Z4480,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2050,Z5263,Z2050,Z2050⟩,⟨Z2731,Z6666,Z2731,Z2731⟩⟩,⟨⟨Z608,Z3677,(R Z7783 u94 94),Z608⟩,⟨Z1468,Z4702,Z1468,Z1468⟩,⟨(R u107 Z2240 107),(R Z5448 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2868,(R (R Z7179 u16 16) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z922,Z3868,Z922,Z922⟩,⟨Z1670,(R (R Z4845 u8 8) u72 72),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5722,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u43 Z3019 43),(R (R Z7358 u16 16) u28 28),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨Z161,(R u127 Z3296 127),Z7517,Z161⟩,⟨(R Z1143 u94 94),(R Z4194 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1924 109),Z5007,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,Z6394,Z2639,Z2639⟩⟩,⟨⟨Z474,Z3517,(R Z7693 u28 28),Z474⟩,⟨(R u90 Z1353 90),Z4532,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2083,Z5287,Z2083,Z2083⟩,⟨Z2772,Z6779,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3735,(R Z7814 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1515 u94 94),(R (R Z4745 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),(R Z5485 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2884,(R Z7237 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z3984 u8 8) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1745,(R (R Z4863 u8 8) u72 72),Z1745,Z1745⟩,⟨(R u49 Z2491 49),Z5758,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7382 u16 16) u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3115 45),(R Z7414 u94 94),(R u65 Z24 65)⟩,⟨Z1021,(R (R Z4015 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R (R Z4886 u8 8) u72 72),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z5824,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3326,Z7584,(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),Z4265,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1984 70),Z5048,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩⟩,⟨⟨(R u43 Z519 43),Z3601,(R Z7742 u28 28),(R u43 Z519 43)⟩,⟨Z1395,Z4582,Z1395,Z1395⟩,⟨Z2176,Z5363,Z2176,Z2176⟩,⟨(R u127 Z2815 127),(R (R Z6839 u28 28) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z774 u111 111),Z3810,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u127 Z1605 127),(R (R Z4788 u8 8) u72 72),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2315 109),Z5664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2952,(R Z7301 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3182 u64 64),(R Z7449 u28 28),(R u1 Z45 1)⟩,⟨Z1037,(R (R Z4036 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1859,Z4932,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6102,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3415,(R Z7634 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1234 87),(R Z4346 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2025,(R Z5219 u22 22),Z2025,Z2025⟩,⟨(R u49 Z2687 49),(R Z6587 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z565,Z3639,(R (R Z7768 u28 28) u64 64),Z565⟩,⟨Z1448,Z4636,Z1448,Z1448⟩,⟨(R u43 Z2223 43),Z5391,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2847,(R (R Z7059 u16 16) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3845,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2987 90),(R Z7335 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3252 127),Z7486,(R u1 Z104 1)⟩,⟨(R u87 Z1083 87),Z4086,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,Z4991,Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R (R Z6254 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3488,(R Z7658 u94 94),(R u87 Z346 87)⟩,⟨(R u90 Z1290 90),Z4496,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2055,Z5269,Z2055,Z2055⟩,⟨Z2745,Z6694,Z2745,Z2745⟩⟩,⟨⟨Z613,Z3694,(R Z7787 u94 94),Z613⟩,⟨Z1473,Z4714,Z1473,Z1473⟩,⟨(R u43 Z2244 43),(R Z5452 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2872,(R Z7193 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u90 Z927 90),Z3876,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1674 u94 94),(R (R Z4850 u8 8) u72 72),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2457 u16 16),Z5728,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7363 u16 16) u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u127 Z3300 127),(R (R Z7530 u28 28) u64 64),(R Z166 u8 8)⟩,⟨(R u87 Z1178 87),Z4210,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1944,Z5016,Z1944,Z1944⟩,⟨Z2646,(R Z6414 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3525,(R (R Z7704 u64 64) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4538,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2092,Z5292,Z2092,Z2092⟩,⟨Z2776,Z6788,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z663 109),Z3759,(R Z7826 u64 64),(R u109 Z663 109)⟩,⟨Z1523,(R (R Z4749 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u107 Z2276 107),(R Z5495 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2888,(R Z7261 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z989,(R (R (R Z3989 u8 8) u22 22) u72 72),Z989,Z989⟩,⟨Z1756,(R (R Z4868 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z5764,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3089,(R (R Z7387 u16 16) u64 64),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3141 109),Z7426,(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4020 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R (R Z4891 u8 8) u72 72),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z5844,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3337,(R (R Z7596 u28 28) u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1198 87),Z4280,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1990,Z5196,Z1990,Z1990⟩,⟨Z2671,(R Z6542 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u43 Z530 43),Z3613,(R Z7749 u28 28),(R u43 Z530 43)⟩,⟨Z1409,Z4598,Z1409,Z1409⟩,⟨Z2202,Z5368,Z2202,Z2202⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z6851 u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u78 Z806 78),Z3817,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1609 87),(R (R Z4792 u8 8) u72 72),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),Z5674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2963,(R (R Z7306 u16 16) u64 64),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3206 u94 94),(R Z7457 u94 94),(R u65 Z65 65)⟩,⟨Z1041,(R (R Z4040 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1866,Z4943,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6142,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3432,(R Z7645 u28 28),Z300⟩,⟨Z1242,(R Z4354 u22 22),Z1242,Z1242⟩,⟨Z2038,Z5252,Z2038,Z2038⟩,⟨(R u113 Z2708 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3652,(R Z7773 u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R u90 Z1452 90),Z4676,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2228 107),Z5404,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2856,(R Z7141 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5709,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u90 Z2991 90),(R (R Z7343 u16 16) u28 28),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R Z3261 u111 111) 127),Z7494,(R u65 Z118 65)⟩,⟨Z1125,Z4102,Z1125,Z1125⟩,⟨Z1889,Z4996,Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6298,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3495,Z7663,(R u1 Z414 1)⟩,⟨(R u90 Z1336 90),Z4506,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2063,Z5274,Z2063,Z2063⟩,⟨(R Z2759 u22 22),(R Z6755 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z617,Z3712,(R Z7791 u94 94),Z617⟩,⟨Z1491,(R (R Z4735 u8 8) u72 72),Z1491,Z1491⟩,⟨(R u43 Z2248 43),(R Z5459 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2876,(R Z7206 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z957 u23 23),Z3881,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4854 u8 8) u72 72),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,Z5741,Z2479,Z2479⟩,⟨(R u107 Z3045 107),(R (R Z7368 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z177,Z3305,(R Z7534 u94 94),Z177⟩,⟨(R u87 Z1182 87),Z4222,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1965 u6 6),Z5025,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2651,Z6430,Z2651,Z2651⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3551,(R Z7711 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1377,Z4556,Z1377,Z1377⟩,⟨(R Z2099 u72 72),Z5301,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2781,Z6795,Z2781,Z2781⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3763,(R Z7832 u64 64),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4773 u8 8) u72 72),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2297 45),(R Z5501 u22 22),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2892,Z7274,Z2892,Z2892⟩⟩,⟨⟨Z995,(R (R Z4001 u8 8) u72 72),Z995,Z995⟩,⟨Z1773,(R (R Z4872 u8 8) u72 72),Z1773,Z1773⟩,⟨(R u113 Z2509 113),Z5774,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3096,(R (R Z7394 u16 16) u64 64),Z3096,Z3096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3101,Z7400,(R u1 Z8 1)⟩,⟨Z1005,(R (R Z4006 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1781,(R (R Z4878 u8 8) u72 72),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z5792,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3316,Z7547,(R Z188 u72 72)⟩,⟨(R u87 Z1187 87),Z4236,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1972,Z5032,Z1972,Z1972⟩,⟨Z2660,(R Z6454 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u90 Z499 90),Z3572,(R (R Z7734 u28 28) u94 94),(R u90 Z499 90)⟩,⟨(R Z1385 u28 28),Z4568,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5310,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2786,Z6813,Z2786,Z2786⟩⟩,⟨⟨(R Z746 u16 16),Z3774,Z7844,(R Z746 u16 16)⟩,⟨Z1584,(R (R Z4778 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z5655,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2928 113),Z7287,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3151 109),(R Z7435 u94 94),(R u65 Z34 65)⟩,⟨Z1030,(R (R Z4027 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1847,(R (R Z4898 u8 8) u72 72),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z5864,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3357,Z7606,(R u65 Z233 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4306,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2012,Z5204,Z2012,Z2012⟩,⟨Z2676,(R (R Z6566 u28 28) u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u107 Z548 107),Z3618,(R Z7759 u28 28),(R u107 Z548 107)⟩,⟨(R u90 Z1441 90),Z4612,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2212 43),Z5379,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z6868 u64 64),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u78 Z815 78),Z3825,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u127 Z1614 127),(R (R Z4797 u8 8) u72 72),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5682,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z2978,(R (R Z7323 u16 16) u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3238 127),(R Z7467 u64 64),(R u65 Z71 65)⟩,⟨(R Z1068 u23 23),Z4054,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1876,(R Z4955 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2577 49),(R Z6198 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3439,(R (R Z7651 u28 28) u64 64),(R (R Z325 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),Z4472,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2047 u111 111),Z5259,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2719 113),Z6638,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z599,Z3672,(R Z7780 u94 94),Z599⟩,⟨Z1464,Z4696,Z1464,Z1464⟩,⟨(R u107 Z2234 107),Z5415,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2865 u64 64),(R Z7172 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z3863,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1661,(R (R Z4842 u8 8) u72 72),Z1661,Z1661⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5719,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u43 Z3007 43),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3293 127),(R Z7511 u64 64),(R u65 Z130 65)⟩,⟨Z1134,Z4116,Z1134,Z1134⟩,⟨(R u45 Z1904 45),Z5003,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2633,(R Z6366 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z455,Z3503,(R Z7684 u64 64),Z455⟩,⟨(R u90 Z1347 90),Z4520,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2077,Z5282,Z2077,Z2077⟩,⟨Z2768,(R (R Z6770 u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3722,(R (R Z7796 u64 64) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,(R (R Z4742 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z5478 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2881,(R Z7229 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z3976 u8 8) u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4860 u8 8) u72 72),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u111 111),Z5748,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7376 u16 16) u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3105,(R Z7410 u64 64),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4011 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u43 Z1801 43),(R (R Z4883 u8 8) u72 72),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z5812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3322,(R Z7577 u64 64),(R Z192 u72 72)⟩,⟨(R u87 Z1191 87),Z4244,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1981,Z5044,Z1981,Z1981⟩,⟨Z2664,(R Z6494 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3589,(R (R Z7738 u28 28) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1392,Z4576,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5357,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2811 u23 23) u63 63),Z6824,(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z750,Z3797,Z750,Z750⟩,⟨(R u127 Z1602 127),(R (R Z4782 u8 8) u72 72),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2311 45),Z5660,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2946,(R (R Z7298 u16 16) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3179 u64 64),(R (R Z7444 u28 28) u94 94),(R u1 Z39 1)⟩,⟨Z1034,(R (R Z4032 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1853,(R Z4922 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z5990 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3388,Z7614,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1229 87),(R Z4328 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2021,(R Z5211 u22 22),Z2021,Z2021⟩,⟨Z2680,(R Z6582 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u107 Z557 107),Z3633,(R (R Z7765 u28 28) u64 64),(R u107 Z557 107)⟩,⟨Z1445,Z4626,Z1445,Z1445⟩,⟨(R u43 Z2217 43),Z5385,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2843,(R Z6883 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z828 u72 72),Z3830,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2984,(R Z7332 u16 16),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3244 127),(R Z7482 u64 64),(R u1 Z92 1)⟩,⟨Z1076,Z4076,Z1076,Z1076⟩,⟨Z1882,(R Z4962 u22 22),Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z6226,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3464,(R Z7655 u94 94),(R u87 Z343 87)⟩,⟨(R u90 Z1284 90),Z4484,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2051,Z5265,Z2051,Z2051⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨Z610,Z3680,(R Z7784 u94 94),Z610⟩,⟨Z1470,Z4703,Z1470,Z1470⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5449 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2869,(R Z7186 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z923 90),Z3873,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1671,(R (R Z4846 u8 8) u72 72),Z1671,Z1671⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5723,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7360 u16 16) u28 28),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u127 Z3297 127),(R (R Z7522 u28 28) u94 94),(R Z162 u8 8)⟩,⟨(R u87 Z1175 87),(R Z4196 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z5008,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2641,Z6402,Z2641,Z2641⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3519,(R Z7700 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4534,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2086,Z5288,Z2086,Z2086⟩,⟨Z2773,Z6780,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z657 109),Z3739,Z7818,(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),(R (R Z4746 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),(R Z5486 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2885,(R (R Z7248 u28 28) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z3986 u8 8) u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1749,(R (R Z4864 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z5759,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3083,(R Z7383 u16 16),Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u109 Z3134 109) 127),Z7423,(R u65 Z25 65)⟩,⟨Z1022,(R (R Z4016 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R (R Z4887 u8 8) u72 72),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z5826,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z207 1),Z3327,(R Z7587 u64 64),(R u1 Z207 1)⟩,⟨(R u87 Z1195 87),Z4266,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u70 Z1985 70),Z5049,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2668,Z6518,Z2668,Z2668⟩⟩,⟨⟨(R u43 Z521 43),Z3602,(R Z7744 u28 28),(R u43 Z521 43)⟩,⟨Z1401,Z4584,Z1401,Z1401⟩,⟨Z2177,Z5364,Z2177,Z2177⟩,⟨(R u127 Z2818 127),(R (R Z6847 u28 28) u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z775 u111 111),Z3811,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u87 Z1606 87),(R (R Z4789 u8 8) u72 72),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2316 109),Z5665,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2957,(R Z7302 u16 16),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3184 u64 64),(R (R Z7452 u28 28) u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1038,(R (R Z4037 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1861,Z4933,Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3417,Z7635,(R u70 Z292 70)⟩,⟨(R u87 Z1236 87),(R Z4348 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2026,Z5247,Z2026,Z2026⟩,⟨(R u49 Z2688 49),(R Z6590 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z567,Z3641,(R Z7770 u94 94),Z567⟩,⟨Z1449,Z4640,Z1449,Z1449⟩,⟨(R u43 Z2224 43),Z5392,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2850,(R Z7073 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3847,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z4808 u8 8) u22 22) u72 72),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2356 109),Z5703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u90 Z2988 90),(R Z7338 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3255 127),(R Z7488 u64 64),(R u65 Z115 65)⟩,⟨Z1093,Z4088,Z1093,Z1093⟩,⟨Z1886,Z4992,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z6266 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3489,(R (R Z7659 u64 64) u94 94),(R Z348 u72 72)⟩,⟨Z1293,Z4498,Z1293,Z1293⟩,⟨Z2057,Z5271,Z2057,Z2057⟩,⟨Z2748,Z6736,Z2748,Z2748⟩⟩,⟨⟨Z614,Z3707,(R Z7788 u94 94),Z614⟩,⟨Z1477,Z4716,Z1477,Z1477⟩,⟨(R u43 Z2245 43),(R Z5455 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2873,Z7198,Z2873,Z2873⟩⟩,⟨⟨(R u90 Z929 90),Z3877,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R Z1675 u94 94),(R (R Z4851 u8 8) u72 72),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5730,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u107 Z3041 107),(R (R Z7365 u16 16) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3301,(R Z7531 u94 94),(R Z167 u8 8)⟩,⟨(R u87 Z1179 87),Z4214,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1949,Z5019,Z1949,Z1949⟩,⟨Z2647,Z6418,Z2647,Z2647⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3545,Z7706,(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4540,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2096,Z5298,Z2096,Z2096⟩,⟨Z2777,Z6790,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z664 109),Z3760,Z7827,(R u109 Z664 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4768 u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),(R Z5497 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2889,(R Z7262 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z990,(R (R (R Z3990 u8 8) u22 22) u72 72),Z990,Z990⟩,⟨Z1768,(R (R Z4869 u8 8) u72 72),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z5765,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3091,(R Z7390 u16 16),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R u109 Z3143 109) 127),Z7427,(R u65 Z29 65)⟩,⟨Z1026,(R (R Z4023 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1833,(R (R Z4892 u8 8) u72 72),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z5853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3339,(R Z7598 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1199 87),Z4284,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1996,Z5198,Z1996,Z1996⟩,⟨Z2672,(R Z6546 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u43 Z531 43),Z3614,(R (R Z7753 u28 28) u64 64),(R u43 Z531 43)⟩,⟨Z1410,Z4600,Z1410,Z1410⟩,⟨Z2203,Z5369,Z2203,Z2203⟩,⟨(R u87 Z2823 87),(R Z6852 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z807 78),Z3818,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1610,(R (R Z4793 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z5675,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2970 u26 26),(R Z7308 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3207 u94 94),(R Z7458 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1042,(R (R Z4041 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1867,Z4947,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6162,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z3433,(R Z7646 u28 28),Z315⟩,⟨Z1245,(R Z4358 u22 22),Z1245,Z1245⟩,⟨Z2041,Z5253,Z2041,Z2041⟩,⟨(R u113 Z2712 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3654,(R (R Z7775 u64 64) u94 94),(R Z589 u28 28)⟩,⟨(R u90 Z1453 90),Z4680,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2229 107),Z5409,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2859,(R Z7142 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3859,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1656,(R (R Z4838 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u109 Z2360 109),Z5711,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u90 Z2992 90),(R (R Z7344 u16 16) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R Z3262 u111 111) 127),Z7496,(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z4104,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1890,Z4997,Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z6314 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3496,Z7675,(R u65 Z434 65)⟩,⟨(R u90 Z1337 90),Z4507,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,Z5275,Z2066,Z2066⟩,⟨(R Z2760 u22 22),Z6759,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z618,Z3713,(R Z7792 u94 94),Z618⟩,⟨Z1492,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1492,Z1492⟩,⟨(R u43 Z2249 43),(R Z5460 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2877,Z7208,Z2877,Z2877⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z3895 u8 8) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4855 u8 8) u72 72),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2480,Z5743,Z2480,Z2480⟩,⟨Z3052,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z181,Z3306,(R Z7535 u94 94),Z181⟩,⟨(R u87 Z1183 87),Z4224,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1966 u6 6),Z5026,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2652,Z6434,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z492 78),Z3553,Z7718,(R u78 Z492 78)⟩,⟨(R Z1381 u28 28),Z4558,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2100 u72 72),Z5303,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2782,(R Z6797 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3764,Z7833,(R u78 (R u70 Z712 70) 78)⟩,⟨Z1572,(R (R Z4774 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u45 Z2298 45),(R Z5503 u22 22),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2893,Z7275,Z2893,Z2893⟩⟩,⟨⟨Z996,(R (R Z4002 u8 8) u72 72),Z996,Z996⟩,⟨Z1775,(R (R Z4873 u8 8) u72 72),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z5776,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3097,(R (R Z7396 u16 16) u64 64),Z3097,Z3097⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38583 ok38583)
