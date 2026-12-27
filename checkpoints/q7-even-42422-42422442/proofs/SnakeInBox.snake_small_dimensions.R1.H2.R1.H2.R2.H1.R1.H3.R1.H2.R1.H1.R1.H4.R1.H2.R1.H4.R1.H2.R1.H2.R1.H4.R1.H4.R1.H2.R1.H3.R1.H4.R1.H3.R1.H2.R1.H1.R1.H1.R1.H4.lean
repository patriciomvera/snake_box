import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s17693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927853678659469336) (lf 90117) (lf 90117)) (node (lf 1351829) (lf 792711602964119564) (lf 1351829) (lf 1351829)) (lf 1843423) (lf 3547567)) (node (node (lf 1207006482449645572) (lf 1008893186271871006) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1630403) (lf 8707610890496253411364) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902) (lf 13087408174)) (node (node (lf 12550627467) (lf 113254932676654) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114897932) (lf 936845484885508144) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7047094321) (lf 10939760704)) (node (node (lf 1053936882281627786) (lf 1008918475039309900) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 729159) (lf 70927023841377) (lf 9664692288))) (node (node (node (lf 2483101701) (lf 86869740421150) (lf 2483101701) (lf 2483101701)) (node (lf 105015911276715) (lf 96761050169356) (lf 105015911276715) (lf 105015911276715)) (lf 106994141370981130044981282) (lf 3490127)) (node (node (lf 927820697673220230) (lf 1008908577555300392) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6912794631) (lf 1153011673150750756) (lf 6912794631) (lf 6912794631)) (lf 16846250155) (lf 109962102112280)) (node (node (lf 999903581552427150) (lf 123151745286198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 100949364644900102929465358) (lf 1062953972912341052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023667) (lf 123156242071648)) (node (node (lf 59926672416805) (lf 1153037514090479652) (lf 59926672416805) (lf 59926672416805)) (lf 2023575) (lf 3514795) (lf 86869740339224))) (node (node (node (lf 9597689991) (lf 1144001175226794014) (lf 9597689991) (lf 9597689991)) (node (lf 35738356244527) (lf 1153051255569743884) (lf 35738356244527) (lf 35738356244527)) (lf 1876069) (lf 3228003)) (node (node (lf 10134659219) (lf 94566321930284) (lf 10134659219) (lf 10134659219)) (node (lf 128106595147973) (lf 1044926379994873894) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 94568939257900)) (node (node (lf 10773348923201055662114) (lf 9371864826031473524794) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6510223439) (lf 1153051255569743932) (lf 6510223439) (lf 6510223439)) (lf 8523849851) (lf 139647641436184)) (node (node (lf 129754184655012) (lf 7010501413119470108680) (lf 129754184655012) (lf 129754184655012)) (lf 1007699) (lf 3408153) (lf 954857684640038936))) (node (node (node (lf 900799099506311300) (lf 1008893184392560670) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 69823216672815) (lf 1152999578522845198) (lf 69823216672815) (lf 69823216672815)) (lf 16443547845) (lf 3391869)) (node (node (lf 10671546503) (lf 918828890305691692) (lf 10671546503) (lf 10671546503)) (node (lf 8560262142083443753096) (lf 8560081977201117233194) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976913) (lf 107214866481210)) (node (node (lf 57727649128487) (lf 1008919572671742016) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229187940496) (lf 9003074085033454960744) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 114852675792889672121417788) (lf 927836090902626348)) (node (node (lf 4362477615) (lf 882780298319200264) (lf 4362477615) (lf 4362477615)) (lf 6510321749) (lf 3195179) (lf 1008908577555300376)))) (node (node (node (node (lf 1106053) (lf 1144026463994478616) (lf 1106053) (lf 1106053)) (node (lf 11437260579116744491030) (lf 90163980304396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1843297) (lf 3293511)) (node (node (lf 1171471) (lf 94562295316520) (lf 1171471) (lf 1171471)) (node (lf 46734412128261) (lf 765702100633337892) (lf 46734412128261) (lf 46734412128261)) (lf 15638241481) (lf 9664225344)) (node (node (lf 1802394) (lf 139646432968750) (lf 1802394) (lf 1802394)) (node (lf 121510062301381) (lf 1153018270220517424) (lf 121510062301381) (lf 121510062301381)) (lf 13577380158383141290032) (lf 954873085252239432)) (node (node (lf 26941055131685) (lf 1144037459111149664) (lf 26941055131685) (lf 26941055131685)) (lf 581655) (lf 70927023611969) (lf 1008919575893114958))) (node (node (node (lf 4630683653) (lf 7379472335485979164702) (lf 4630683653) (lf 4630683653)) (node (lf 855786745484361882) (lf 1153018270220419084) (lf 855786745484361882) (lf 855786745484361882)) (lf 1876163) (lf 3473749)) (node (node (lf 97316511015049) (lf 1008916274136809512) (lf 97316511015049) (lf 97316511015049)) (node (lf 13893165191) (lf 9445615761434799013924) (lf 13893165191) (lf 13893165191)) (lf 8389501005) (lf 123158389325848)) (node (node (lf 6510092319) (lf 1008918473160097846) (lf 6510092319) (lf 6510092319)) (node (lf 131405532684431) (lf 1044942872669356092) (lf 131405532684431) (lf 131405532684431)) (lf 17114783975) (lf 86871082516504)) (node (node (lf 33538124849165) (lf 122607358148656) (lf 33538124849165) (lf 33538124849165)) (lf 5973385241) (lf 3293449) (lf 4295295000))) (node (node (node (lf 10134610055) (lf 1144001175226859550) (lf 10134610055) (lf 10134610055)) (node (lf 35738356211743) (lf 8707601871202370748430) (lf 35738356211743) (lf 35738356211743)) (lf 7315693637) (lf 3309933)) (node (node (lf 46730922074131) (lf 900814488306450476) (lf 46730922074131) (lf 46730922074131)) (node (lf 128107132035269) (lf 8707718977986822127654) (lf 128107132035269) (lf 128107132035269)) (lf 61030076637231) (lf 13086670894)) (node (node (lf 1026915284114751620) (lf 918844280247222336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912858317001) (lf 8781695118660283990078) (lf 114912858317001) (lf 114912858317001)) (lf 17114816755) (lf 86871082795038)) (node (node (lf 34637904994343) (lf 9445471630853560107016) (lf 34637904994343) (lf 34637904994343)) (lf 1827037) (lf 3178789) (lf 102258474074136))) (node (node (node (lf 1138699) (lf 7600959365160463040542) (lf 1138699) (lf 1138699)) (node (lf 12819316894) (lf 8707908115977032499214) (lf 12819316894) (lf 12819316894)) (lf 1892455) (lf 3539325)) (node (node (lf 10330573011789929414664) (lf 9371900847131911159852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893214411) (lf 882798990016872490) (lf 13893214411) (lf 13893214411)) (lf 7449944113) (lf 1008913531397734458)) (node (node (lf 57727112224777) (lf 116556554731584) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 9445804952201567518828) (lf 1728707) (lf 1728707)) (lf 115457138711704186097745982) (lf 9664200750)) (node (node (lf 1450156) (lf 1071931485487333384) (lf 1450156) (lf 1450156)) (lf 8389369941) (lf 3178801) (lf 112155286831128)))) (node (node (node (node (lf 1204359) (lf 116556554731544) (lf 1204359) (lf 1204359)) (node (lf 1531963) (lf 1153011673150554124) (lf 1531963) (lf 1531963)) (lf 9445746397716005191888) (lf 3375437)) (node (node (lf 9961593105863866925062) (lf 1008900880973791272) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97926681115943859833552900) (lf 8560081973902582349860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742763) (lf 123158389719136)) (node (node (lf 2080595983) (lf 1008922871206674478) (lf 2080595983) (lf 2080595983)) (node (lf 990906280989769924) (lf 1153019369732145202) (lf 990906280989769924) (lf 990906280989769924)) (lf 68727329415253) (lf 1008918479804039244)) (node (node (lf 33538124898341) (lf 116010288283660) (lf 33538124898341) (lf 33538124898341)) (lf 1777863) (lf 8657838145) (lf 139647641436284))) (node (node (node (lf 13221568645) (lf 8264916051025648255006) (lf 13221568645) (lf 13221568645)) (node (lf 1126002723126591642) (lf 129749620326412) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892547) (lf 3318163)) (node (node (lf 96766755192968) (lf 837764092583591980) (lf 96766755192968) (lf 96766755192968)) (node (lf 57729796874309) (lf 8781695104366632828964) (lf 57729796874309) (lf 57729796874309)) (lf 110016824868412175078228012) (lf 89620801388574)) (node (node (lf 352291) (lf 900822184887844922) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 1062963868517138492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248985321) (lf 102264245534744)) (node (node (lf 97318390292645) (lf 1153037517043269712) (lf 97318390292645) (lf 97318390292645)) (lf 15101272277) (lf 3244301) (lf 8321826840))) (node (node (node (lf 13356032135) (lf 7600896314765679738910) (lf 13356032135) (lf 13356032135)) (node (lf 69823350956063) (lf 9445480641351349747726) (lf 69823350956063) (lf 69823350956063)) (lf 6778560549) (lf 3482023)) (node (node (lf 14295408773) (lf 1008900880973955116) (lf 14295408773) (lf 14295408773)) (node (lf 128107668971721) (lf 9445669805729839185958) (lf 128107668971721) (lf 128107668971721)) (lf 1144045712696983758) (lf 123158389325870)) (node (node (lf 11208507526) (lf 109959484866624) (lf 11208507526) (lf 11208507526)) (node (lf 114912858284177) (lf 9445804926912800079934) (lf 114912858284177) (lf 114912858284177)) (lf 16846250171) (lf 86871083286558)) (node (node (lf 34637770743847) (lf 8707610875103090622472) (lf 34637770743847) (lf 34637770743847)) (lf 1810587) (lf 3326245) (lf 123151745138712))) (node (node (node (lf 5033271307) (lf 7600977379558972555294) (lf 5033271307) (lf 5033271307)) (node (lf 4362592317) (lf 1062930883168141332) (lf 4362592317) (lf 4362592317)) (lf 16040927463) (lf 3441023)) (node (node (lf 1302683) (lf 102258474139694) (lf 1302683) (lf 1302683)) (node (lf 42336231399437) (lf 1071950177185005610) (lf 42336231399437) (lf 42336231399437)) (lf 8657936489) (lf 109962102112320)) (node (node (lf 90068884532267570048622626) (lf 7600977402648716738632) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 64327135043605) (lf 140204578824383) (lf 102264245583930)) (node (node (lf 32439284424723) (lf 9445588724443871952904) (lf 32439284424723) (lf 32439284424723)) (lf 1843421) (lf 3424567) (lf 8322023448)))) (node (node (node (node (lf 1597579) (lf 86864505929758) (lf 1597579) (lf 1597579)) (node (lf 33539064487963) (lf 93462515236876) (lf 33539064487963) (lf 33539064487963)) (lf 1153045214564909264) (lf 3359055)) (node (node (lf 113809185431687) (lf 4295344168) (lf 113809185431687) (lf 113809185431687)) (node (lf 8412634141899923931268) (lf 936838887815741476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 13086605336)) (node (node (lf 105014031999119) (lf 1008908577555300406) (lf 105014031999119) (lf 105014031999119)) (node (lf 1062970472298815684) (lf 9445795913116475555890) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007253) (lf 1008919579315667022)) (node (node (lf 59927477723179) (lf 950356289404665892) (lf 59927477723179) (lf 59927477723179)) (lf 1728663) (lf 3187075) (lf 837756396002066456))) (node (node (node (lf 1006706695) (lf 86865713938462) (lf 1006706695) (lf 1006706695)) (node (lf 68723839311917) (lf 1153029265336860684) (lf 68723839311917) (lf 68723839311917)) (lf 1925283) (lf 3473761)) (node (node (lf 114361021636744) (lf 94566321864748) (lf 114361021636744) (lf 114361021636744)) (node (lf 99135754527527676485877828) (lf 765703200144965670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 130307833233580) (lf 107212987924510)) (node (node (lf 1400995) (lf 1008908577555349562) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 1071984262045827132) (lf 53331750412365) (lf 53331750412365)) (lf 2105561) (lf 113259361976344)) (node (node (lf 96768634470564) (lf 1152996279987568648) (lf 96768634470564) (lf 96768634470564)) (lf 1843417) (lf 3211535) (lf 94562295316504))) (node (node (node (lf 9740205143286557491204) (lf 900806791725056030) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638576082975) (lf 855761998687207438) (lf 34638576082975) (lf 34638576082975)) (lf 15638241445) (lf 3449251)) (node (node (lf 3691192343) (lf 7600959372857044434988) (lf 3691192343) (lf 3691192343)) (node (lf 7969930299079227113608) (lf 8781713119864653971494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139654017630414) (lf 112163272884278)) (node (node (lf 26940786663461) (lf 1008918473160097856) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556881) (lf 8781713142954398154832) (lf 123709085556881) (lf 123709085556881)) (lf 70926889492541) (lf 94567664042028)) (node (node (lf 34637770711055) (lf 7010528434717234380808) (lf 34637770711055) (lf 34637770711055)) (lf 1663131) (lf 3309863) (lf 900822184887795736))) (node (node (node (lf 11476885643) (lf 9371864810638310735902) (lf 11476885643) (lf 11476885643)) (node (lf 11806492703664705601584) (lf 6494001601647080685604) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16040911047) (lf 9664225304)) (node (node (lf 10671579283) (lf 102258876825646) (lf 10671579283) (lf 10671579283)) (node (lf 59928551661581) (lf 9445588743135569625130) (lf 59928551661581) (lf 59928551661581)) (lf 8657936433) (lf 113262784528448)) (node (node (lf 129205167038635) (lf 1008916276016054344) (lf 129205167038635) (lf 129205167038635)) (lf 9003002018649834406084) (lf 9445881518900173848766) (lf 112159850332224)) (node (node (lf 1466533) (lf 9003056017858387312648) (lf 1466533) (lf 1466533)) (lf 794719) (lf 3350935) (lf 954873077803057176))))) (node (node (node (node (node (lf 90119) (lf 954875276826345496) (lf 90119) (lf 90119)) (node (lf 2007205) (lf 1152999578522468364) (lf 2007205) (lf 2007205)) (lf 1827023) (lf 3178821)) (node (node (lf 1207006484530044938) (lf 9371954882630858309662) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1663171) (lf 8781397866791225835556) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 107214867136570)) (node (node (lf 1261716) (lf 116553870213166) (lf 1261716) (lf 1261716)) (node (lf 114912724082885) (lf 1044931877553012784) (lf 114912724082885) (lf 114912724082885)) (lf 13577380159482921549904) (lf 13087244352)) (node (node (lf 8633913990596238000266) (lf 1008919574550937678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 974937) (lf 70927023841345) (lf 139647641436224))) (node (node (node (lf 4630585349) (lf 1144001175226744862) (lf 4630585349) (lf 4630585349)) (node (lf 105015911276699) (lf 1044931877552914444) (lf 105015911276699) (lf 105015911276699)) (lf 1892581) (lf 3375445)) (node (node (lf 927828394321764490) (lf 116553870213160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 98531217785703672605851654) (lf 8560145024297365651492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772246187) (lf 112163272884248)) (node (node (lf 8191210140077751713934) (lf 8322023478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100949364644900102929432590) (lf 1071961172301299772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2089207) (lf 123158389555296)) (node (node (lf 33538393350157) (lf 1004399485335765034) (lf 33538393350157) (lf 33538393350157)) (lf 9076798002143725928598) (lf 3178761) (lf 94560953106456))) (node (node (node (lf 10134560903) (lf 837756396002263070) (lf 10134560903) (lf 10134560903)) (node (lf 35738356244511) (lf 1153052355081388044) (lf 35738356244511) (lf 35738356244511)) (lf 7315726437) (lf 3309923)) (node (node (lf 12013707411) (lf 7379535393577343860780) (lf 12013707411) (lf 12013707411)) (node (lf 128107132035271) (lf 1062940778772791334) (lf 128107132035271) (lf 128107132035271)) (lf 8523735119) (lf 107213926957100)) (node (node (lf 88255274378863047984037892) (lf 8265069188806141919290) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448841) (lf 1153052355081388092) (lf 5436448841) (lf 5436448841)) (lf 8389615731) (lf 774706006990356510)) (node (node (lf 26941189349415) (lf 7231862342004387381256) (lf 26941189349415) (lf 26941189349415)) (lf 1007691) (lf 3424537) (lf 1008900880973791256))) (node (node (node (lf 109960357789828) (lf 86869740617758) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216672799) (lf 8781505941087655018510) (lf 69823216672799) (lf 69823216672799)) (lf 16443547813) (lf 3416479)) (node (node (lf 86871553228934) (lf 7822347323339725979692) (lf 86871553228934) (lf 86871553228934)) (node (lf 1663051) (lf 8707655929791062081578) (lf 1663051) (lf 1663051)) (lf 7449976881) (lf 900827140340645946)) (node (node (lf 57727112241161) (lf 113258019799104) (lf 57727112241161) (lf 57727112241161)) (node (lf 696403) (lf 9003083092232709718120) (lf 696403) (lf 696403)) (lf 2089087) (lf 1008900884195442732)) (node (node (lf 4362477613) (lf 936823494652952584) (lf 4362477613) (lf 4362477613)) (lf 6510321741) (lf 3244331) (lf 102262903357464)))) (node (node (node (node (lf 1138821) (lf 954876376337989656) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578662) (lf 882795691481792524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8657838161) (lf 3375433)) (node (node (lf 43433863667727) (lf 900814488306286632) (lf 43433863667727) (lf 43433863667727)) (node (lf 97926090784102505085681668) (lf 8707628904894762926116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108541542600) (lf 13087408192)) (node (node (lf 14765211796) (lf 1008916274136809518) (lf 14765211796) (lf 14765211796)) (node (lf 130306155323589) (lf 9445588746434104508464) (lf 130306155323589) (lf 130306155323589)) (lf 7852679219) (lf 1008916280780783688)) (node (node (lf 33538393350187) (lf 116009482878988) (lf 33538393350187) (lf 33538393350187)) (lf 974871) (lf 8658067553) (lf 1008922874427998292))) (node (node (node (lf 4630814725) (lf 7527046288075924013086) (lf 4630814725) (lf 4630814725)) (node (lf 1126004372998078634) (lf 107756703416332) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1876131) (lf 3424599)) (node (node (lf 114908697059465) (lf 1008918473160097832) (lf 114908697059465) (lf 114908697059465)) (node (lf 15503777927) (lf 8560226089090658467876) (lf 15503777927) (lf 15503777927)) (lf 8389500973) (lf 13087244312)) (node (node (lf 6510092313) (lf 1008922871206674486) (lf 6510092313) (lf 6510092313)) (node (lf 8781650092566125297862) (lf 1062957271447273532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249001705) (lf 94567664025624)) (node (node (lf 59927477723173) (lf 140746078969916) (lf 59927477723173) (lf 59927477723173)) (lf 6510288969) (lf 3326217) (lf 112155286634520))) (node (node (node (lf 11208351879) (lf 837756396404949022) (lf 11208351879) (lf 11208351879)) (node (lf 69823350956087) (lf 9445471634152094990350) (lf 69823350956087) (lf 69823350956087)) (lf 7315693605) (lf 3375473)) (node (node (lf 46730922074117) (lf 918828887084367916) (lf 46730922074117) (lf 46730922074117)) (node (lf 114912455598217) (lf 9445588740936546369574) (lf 114912455598217) (lf 114912455598217)) (lf 69826438094895) (lf 13086752814)) (node (node (lf 30239724216359) (lf 927851479636181056) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 9445777905315035807806) (lf 123709085573325) (lf 123709085573325)) (lf 17114816747) (lf 900806796556959774)) (node (node (lf 26941189316623) (lf 747672308961034248) (lf 26941189316623) (lf 26941189316623)) (lf 1810643) (lf 3195173) (lf 4295344152))) (node (node (node (lf 1006739467) (lf 8265042151815214858270) (lf 1006739467) (lf 1006739467)) (node (lf 17047216314) (lf 9445777878926756741134) (lf 17047216314) (lf 17047216314)) (lf 7047274535) (lf 3359103)) (node (node (lf 1269787) (lf 1008900882853265452) (lf 1269787) (lf 1269787)) (node (lf 15772262603) (lf 936842186350624810) (lf 15772262603) (lf 15772262603)) (lf 8657952849) (lf 107214866972730)) (node (node (lf 57727649128457) (lf 123153624596544) (lf 57727649128457) (lf 57727649128457)) (node (lf 1990867) (lf 9445831973799331790956) (lf 1990867) (lf 1990867)) (lf 115457138711701987074490430) (lf 123154966773806)) (node (node (lf 11879678096) (lf 1152996279987961864) (lf 11879678096) (lf 11879678096)) (lf 8389369933) (lf 3309873) (lf 113254932676632)))) (node (node (node (node (lf 1335431) (lf 123153624596504) (lf 1335431) (lf 1335431)) (node (lf 34638710399027) (lf 792724797103849484) (lf 34638710399027) (lf 34638710399027)) (lf 1013431976714764496) (lf 3391821)) (node (node (lf 87420906365067) (lf 94566321848360) (lf 87420906365067) (lf 87420906365067)) (node (lf 112713432342661) (lf 8707655926492527198244) (lf 112713432342661) (lf 112713432342661)) (lf 7449960491) (lf 107212987154456)) (node (node (lf 4228112399) (lf 123153624596526) (lf 4228112399) (lf 4228112399)) (node (lf 1062963875027697860) (lf 7231979458684443410482) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 68727329300565) (lf 112163273277516)) (node (node (lf 24741897609229) (lf 122607358050316) (lf 24741897609229) (lf 24741897609229)) (lf 2023641) (lf 17249067233) (lf 86864103194648))) (node (node (node (lf 11074183301) (lf 9371720695450234617886) (lf 11074183301) (lf 11074183301)) (node (lf 35738222026797) (lf 140746078781452) (lf 35738222026797) (lf 35738222026797)) (lf 1892515) (lf 3375457)) (node (node (lf 114358941237384) (lf 94562295332908) (lf 114358941237384) (lf 114358941237384)) (node (lf 44535120437257) (lf 9445777891021384646692) (lf 44535120437257) (lf 44535120437257)) (lf 130307900154029) (lf 107212987432990)) (node (node (lf 417827) (lf 918836583665762362) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1071971067906097212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007273) (lf 9664200728)) (node (node (lf 130304007577771) (lf 1153051255569743955) (lf 130304007577771) (lf 130304007577771)) (lf 14564368585) (lf 3293453) (lf 139646432772120))) (node (node (node (lf 1122313) (lf 7822257243650597011486) (lf 1122313) (lf 1122313)) (node (lf 34638576148527) (lf 765690006005432334) (lf 34638576148527) (lf 34638576148527)) (lf 15906709733) (lf 3506545)) (node (node (lf 1745045) (lf 94566322012204) (lf 1745045) (lf 1745045)) (node (lf 119311039013001) (lf 8781695105466144456742) (lf 119311039013001) (lf 119311039013001)) (lf 139654017663206) (lf 139651063988270)) (node (node (lf 15436406946) (lf 1144024264971190336) (lf 15436406946) (lf 15436406946)) (node (lf 123709085573265) (lf 9445669822222513602628) (lf 123709085573265) (lf 123709085573265)) (lf 1144052310303654074) (lf 1144001176435408926)) (node (node (lf 25841409253391) (lf 8781397851398063046664) (lf 25841409253391) (lf 25841409253391)) (lf 1826971) (lf 3162407) (lf 8321875992))) (node (node (node (lf 2885804043) (lf 7822338308443889827870) (lf 2885804043) (lf 2885804043)) (node (lf 4362592305) (lf 1153002877057728532) (lf 4362592305) (lf 4362592305)) (lf 16577798375) (lf 3473791)) (node (node (lf 1269907) (lf 4295409710) (lf 1269907) (lf 1269907)) (node (lf 59928820162629) (lf 1153014971685634090) (lf 59928820162629) (lf 59928820162629)) (lf 7315726417) (lf 109955995164736)) (node (node (lf 90068884478223274941366282) (lf 8265060189303468556360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762089264516544363790356) (lf 9445881521099734106334) (lf 900822189719748666)) (node (node (lf 11289920815357025861650) (lf 8560226073697495678984) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 14832804045) (lf 3473719) (lf 139646432968728)))) (node (node (node (node (lf 1597587) (lf 86865713889310) (lf 1597587) (lf 1597587)) (node (lf 67624059232307) (lf 1044928579017981964) (lf 67624059232307) (lf 67624059232307)) (lf 843877) (lf 3408207)) (node (node (lf 113810124972175) (lf 113254932529192) (lf 113810124972175) (lf 113810124972175)) (node (lf 8412670170696942895236) (lf 1044925280483246116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726091) (lf 13086670872)) (node (node (lf 999886538786652302) (lf 1144016568389681206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1695823) (lf 882809985133166652) (lf 1695823) (lf 1695823)) (lf 16443547861) (lf 113262784905294)) (node (node (lf 59926403964941) (lf 1004399484933111844) (lf 59926403964941) (lf 59926403964941)) (lf 1827015) (lf 3227907) (lf 86865713807384))) (node (node (node (lf 2617319431) (lf 954849988058660894) (lf 2617319431) (lf 2617319431)) (node (lf 1423172670715281452) (lf 1153035862406725644) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1990851) (lf 3490145)) (node (node (lf 3422724115) (lf 1144008871808188460) (lf 3422724115) (lf 3422724115)) (node (lf 99135164195684672269221896) (lf 792724797909237798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1067481769849749676) (lf 1144021518340046878)) (node (node (lf 1466531) (lf 102262903406650) (lf 1466531) (lf 1466531)) (node (lf 5436465229) (lf 1153049056546455612) (lf 5436465229) (lf 5436465229)) (lf 1908953) (lf 116557896908824)) (node (node (lf 1062946280693907620) (lf 639585917903945736) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1777865) (lf 3244303) (lf 900814488306286616))) (node (node (node (lf 9740205152082650513412) (lf 918821190502973470) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 69823216705583) (lf 1044913185855340558) (lf 69823216705583) (lf 69823216705583)) (lf 16443613413) (lf 3187075)) (node (node (lf 3691175955) (lf 900814491796176940) (lf 3691175955) (lf 3691175955)) (node (lf 8560226109437932765320) (lf 9003074048749571244070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1144045712696983758) (lf 113262784528438)) (node (node (lf 22542605918217) (lf 112158508154944) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085524113) (lf 9445795929609149972560) (lf 123709085524113) (lf 123709085524113)) (lf 70926889361469) (lf 94567664189484)) (node (node (lf 61026049777679) (lf 792708305234821128) (lf 61026049777679) (lf 61026049777679)) (lf 2056347) (lf 3457321) (lf 918836583665713176))) (node (node (node (lf 13624500363) (lf 8265069173412979130398) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 747687702123823140) (lf 565315) (lf 565315)) (lf 16040911015) (lf 13087408152)) (node (node (lf 10671579275) (lf 1008908577555300398) (lf 10671579275) (lf 10671579275)) (node (lf 100344827939109294114947140) (lf 9445669807928862441514) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315529777) (lf 116561319460928)) (node (node (lf 129204227498123) (lf 9371954905720602493000) (lf 129204227498123) (lf 129204227498123)) (lf 8117540287063797563540) (lf 9408965512754617893054) (lf 113259361976384)) (node (node (lf 1466517) (lf 9445777875628221857800) (lf 1466517) (lf 1466517)) (lf 778319) (lf 3375425) (lf 1008916274136809496))))) (node (node (node (node (node (lf 155659) (lf 1008918473160097816) (lf 155659) (lf 155659)) (node (lf 2007189) (lf 765702099425329164) (lf 2007189) (lf 2007189)) (lf 2089183) (lf 3227973)) (node (node (lf 9887797121270128132100) (lf 1144001175227432990) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1613893) (lf 9445480653445977653284) (lf 1613893) (lf 1613893)) (lf 7047028777) (lf 9664200739)) (node (node (lf 14765211796) (lf 123151745286190) (lf 14765211796) (lf 14765211796)) (node (lf 130306155323595) (lf 1062946276330930224) (lf 130306155323595) (lf 130306155323595)) (lf 13577380159482921353264) (lf 139651063988288)) (node (node (lf 1053944578863022218) (lf 9371954909019137376334) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 974931) (lf 8658083937) (lf 918844284810657864))) (node (node (node (lf 2483134469) (lf 774706000413687838) (lf 2483134469) (lf 2483134469)) (node (lf 105015911211163) (lf 1062946276330831884) (lf 105015911211163) (lf 105015911211163)) (lf 1925349) (lf 3391829)) (node (node (lf 927828394321764486) (lf 123151745286184) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 13893181639) (lf 8781505953182282924068) (lf 13893181639) (lf 13893181639)) (lf 1941613) (lf 113262784528408)) (node (node (lf 4362330137) (lf 139646432968758) (lf 4362330137) (lf 4362330137)) (node (lf 131405666967755) (lf 1153025966801928252) (lf 131405666967755) (lf 131405666967755)) (lf 2023655) (lf 1144037463741677664)) (node (node (lf 59927477755949) (lf 122606955495466) (lf 59927477755949) (lf 59927477755949)) (lf 6510288981) (lf 3211529) (lf 3087335448))) (node (node (node (lf 11208302727) (lf 86865714003998) (lf 11208302727) (lf 11208302727)) (node (lf 69823350956091) (lf 6493992582353198022670) (lf 69823350956091) (lf 69823350956091)) (lf 7047258181) (lf 3342691)) (node (node (lf 10403111059) (lf 8264979109117012951084) (lf 10403111059) (lf 10403111059)) (node (lf 114912455614601) (lf 1153012772662378534) (lf 114912455614601) (lf 114912455614601)) (lf 8523735087) (lf 1008900885470511148)) (node (node (lf 10773348921001831055364) (lf 8265096210403906191418) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223437) (lf 1153055653616320572) (lf 6510223437) (lf 6510223437)) (lf 8389615675) (lf 86871082647582)) (node (node (lf 26941189349391) (lf 8707601867903835865096) (lf 26941189349391) (lf 26941189349391)) (lf 1007643) (lf 3490073) (lf 94566321848344))) (node (node (node (lf 109960827576454) (lf 1144001175226941470) (lf 109960827576454) (lf 109960827576454)) (node (lf 69823216607263) (lf 9445588727742406836238) (lf 69823216607263) (lf 69823216607263)) (lf 15369543845) (lf 3441021)) (node (node (lf 1677893641) (lf 927836089560449068) (lf 1677893641) (lf 1677893641)) (node (lf 5302231115) (lf 8707664936990316838954) (lf 5302231115) (lf 5302231115)) (lf 8657952873) (lf 918841538850160698)) (node (node (lf 26940786647049) (lf 1144027563506122816) (lf 26940786647049) (lf 26940786647049)) (node (lf 679955) (lf 9445831971600308535400) (lf 679955) (lf 679955)) (lf 115457138711704186634747998) (lf 94567664681004)) (node (node (lf 4362477609) (lf 1044909887320457224) (lf 4362477609) (lf 4362477609)) (lf 8389402717) (lf 3309867) (lf 1144016568389681176)))) (node (node (node (node (lf 1597573) (lf 1008919572671741976) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 1044925280483049484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 106390194929471084095537232) (lf 3408201)) (node (node (lf 9961448981879698046982) (lf 918828887084204072) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97926681079912863791333380) (lf 792723698397610020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 123154966773795)) (node (node (lf 1802388) (lf 1008918473160097838) (lf 1802388) (lf 1802388)) (node (lf 130306960662733) (lf 9445795912016963928112) (lf 130306960662733) (lf 130306960662733)) (lf 9224480056519836713138) (lf 109964250021960)) (node (node (lf 26941055131661) (lf 122606552645644) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038938879508502) (lf 8658067521) (lf 123154967003232))) (node (node (node (lf 10000343173) (lf 7600833264370896437278) (lf 10000343173) (lf 10000343173)) (node (lf 1126004372998078618) (lf 114354578489356) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1925351) (lf 3359067)) (node (node (lf 114910844559503) (lf 1008922871206674472) (lf 114910844559503) (lf 114910844559503)) (node (lf 8486430125394151096454) (lf 9445669804630327558180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 139651063988248)) (node (node (lf 303139) (lf 123153624596534) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 1153029265336860732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105591) (lf 9664053272)) (node (node (lf 59926403915789) (lf 140751649374268) (lf 59926403915789) (lf 59926403915789)) (lf 6510288921) (lf 3178765) (lf 116553870016536))) (node (node (node (lf 13355835527) (lf 7379535385880762466334) (lf 13355835527) (lf 13355835527)) (node (lf 35738356146207) (lf 747675607495917582) (lf 35738356146207) (lf 35738356146207)) (lf 7852564549) (lf 3408241)) (node (node (lf 1220755) (lf 927836086473326636) (lf 1220755) (lf 1220755)) (node (lf 128107668906181) (lf 8560226090190170095654) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485263) (lf 112163272884270)) (node (node (lf 30239724199943) (lf 954873077803057216) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858316945) (lf 8781713133058793504830) (lf 114912858316945) (lf 114912858316945)) (lf 17114816699) (lf 954849992085504030)) (node (node (lf 61026184060967) (lf 7010510420318724866056) (lf 61026184060967) (lf 61026184060967)) (lf 1810635) (lf 3227941) (lf 112155286683672))) (node (node (node (lf 1812045835) (lf 900806795214782494) (lf 1812045835) (lf 1812045835)) (node (lf 139650796044446) (lf 8781713106670514438158) (lf 139650796044446) (lf 139650796044446)) (lf 7449927719) (lf 3383707)) (node (node (lf 3959676955) (lf 9371954890327439704108) (lf 3959676955) (lf 3959676955)) (node (lf 13893197963) (lf 1044928579018129450) (lf 13893197963) (lf 13893197963)) (lf 8657952817) (lf 1144021520219095098)) (node (node (lf 10920940892388331929608) (lf 1144037459110920256) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728659) (lf 9445831974898843418734) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718) (lf 9664200758)) (node (node (lf 1450128) (lf 8560145008904202862600) (lf 1450128) (lf 1450128)) (lf 15101305045) (lf 3162419) (lf 116553870213144)))) (node (node (node (node (lf 1597575) (lf 139646433460248) (lf 1597575) (lf 1597575)) (node (lf 34638710399019) (lf 1153012772662198284) (lf 34638710399019) (lf 34638710399019)) (lf 1153045214564942040) (lf 3440973)) (node (node (lf 113809185431691) (lf 1144008871808172072) (lf 113809185431691) (lf 113809185431691)) (node (lf 8412670172896167502018) (lf 8781442902787499622436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 109412288176133265261412394) (lf 94568939094040)) (node (node (lf 86441664369572064459407374) (lf 1144037459110920238) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1062970472298815690) (lf 8560145031993947045938) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2007283) (lf 1144026468625399884)) (node (node (lf 59926403964965) (lf 14160461836) (lf 59926403964965) (lf 59926403964965)) (lf 1777815) (lf 17249059040) (lf 774706000279355416))) (node (node (node (lf 13221666949) (lf 86865042849822) (lf 13221666949) (lf 13221666949)) (node (lf 68723839311931) (lf 1071961172301299724) (lf 68723839311931) (lf 68723839311931)) (lf 1990891) (lf 3408225)) (node (node (lf 936845489248256136) (lf 918828887084220460) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 57729259970569) (lf 9445795905419894161444) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845) (lf 918841536971112478)) (node (node (lf 1351843) (lf 927843783054721082) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 1153035862406725692) (lf 1712209) (lf 1712209)) (lf 17248887001) (lf 109960827043864)) (node (node (lf 130303739125925) (lf 74770817318920) (lf 130303739125925) (lf 130303739125925)) (lf 1777877) (lf 3326221) (lf 94561624227864))) (node (node (node (lf 40134926082057) (lf 8264979101420431556638) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576148511) (lf 792711603769704462) (lf 34638576148511) (lf 34638576148511)) (lf 16443580645) (lf 3539313)) (node (node (lf 1237015) (lf 1144008871808335916) (lf 1237015) (lf 1237015)) (node (lf 128107132035209) (lf 9003056034351061729318) (lf 128107132035209) (lf 128107132035209)) (lf 131407344877774) (lf 107214866432054)) (node (node (lf 126455045701766) (lf 927853678659469376) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085556937) (lf 9445795923012080205892) (lf 123709085556937) (lf 123709085556937)) (lf 68727732084797) (lf 94567664025640)) (node (node (lf 61026049810471) (lf 9445480638052814864392) (lf 61026049810471) (lf 61026049810471)) (lf 1728667) (lf 3211559) (lf 109955995058200))) (node (node (node (lf 10403045515) (lf 8265060166213724373022) (lf 10403045515) (lf 10403045515)) (node (lf 4362575921) (lf 9445669795834234535956) (lf 4362575921) (lf 4362575921)) (lf 15638257863) (lf 3506559)) (node (node (lf 1269899) (lf 123151745204270) (lf 1269899) (lf 1269899)) (node (lf 44535388872717) (lf 7231979454286396899370) (lf 44535388872717) (lf 44535388872717)) (lf 7315726385) (lf 109964249595968)) (node (node (lf 90068884532266470469812234) (lf 918844283468480584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 102762974726248130400632852) (lf 9445881521099733975230) (lf 1008908580776837178)) (node (node (lf 16308986035) (lf 9445669789237164769288) (lf 16308986035) (lf 16308986035)) (lf 1810645) (lf 3522871) (lf 918844280247222296)))) (node (node (node (node (lf 7158066364012550996100) (lf 918821190502776862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33539064422427) (lf 1062942977795899404) (lf 33539064422427) (lf 33539064422427)) (lf 876645) (lf 3440975)) (node (node (lf 113810124955787) (lf 123151745138728) (lf 113810124955787) (lf 113810124955787)) (node (lf 8412670172895966150788) (lf 1062939679261163556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 107214866432024)) (node (node (lf 999903581552459926) (lf 109955995140150) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 61028331806735) (lf 936853181466918972) (lf 61028331806735) (lf 61028331806735)) (lf 8523800631) (lf 1144027568137027662)) (node (node (lf 33538393350181) (lf 116009483075620) (lf 33538393350181) (lf 33538393350181)) (lf 2023623) (lf 3252619) (lf 900806791724777496))) (node (node (node (lf 2617368583) (lf 1008893184392413214) (lf 2617368583) (lf 2617368583)) (node (lf 1564735) (lf 1062977062656868364) (lf 1564735) (lf 1564735)) (lf 1597603) (lf 3514795)) (node (node (lf 3422773267) (lf 94562295398444) (lf 3422773267) (lf 3422773267)) (node (lf 99135754527527676485877768) (lf 8781442903887011250214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 130307833036972) (lf 112163272884264)) (node (node (lf 1351717) (lf 1144016568389730362) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 1071986461069115452) (lf 53331750412361) (lf 53331750412361)) (lf 1153056760913527000) (lf 123154966773784)) (node (node (lf 129754184655018) (lf 9445372551661757775880) (lf 129754184655018) (lf 129754184655018)) (lf 761931) (lf 3293455) (lf 918828887084204056))) (node (node (node (lf 110510650499207) (lf 927828389891932190) (lf 110510650499207) (lf 110510650499207)) (node (lf 69823216705567) (lf 1062927584633257998) (lf 69823216705567) (lf 69823216705567)) (lf 15906676933) (lf 3219847)) (node (node (lf 3691175943) (lf 9371846803936382615596) (lf 3691175943) (lf 3691175943)) (node (lf 8560262138234951729288) (lf 9445795906519405789222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976937) (lf 123158389325878)) (node (node (lf 57727112241189) (lf 1144026463994478656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322191048) (lf 9445804936808404729936) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 68727329366077) (lf 900814493138354220)) (node (node (lf 1450033) (lf 7010564463514253410312) (lf 1450033) (lf 1450033)) (lf 9224371956932425629850) (lf 3522857) (lf 927843783054671896))) (node (node (node (lf 909820593553129611) (lf 927828392979054622) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 581699) (lf 7010510435711887654948) (lf 581699) (lf 581699)) (lf 16577781927) (lf 86871082819614)) (node (node (lf 12550660251) (lf 109955995140142) (lf 12550660251) (lf 12550660251)) (node (lf 100344827885064449117683724) (lf 8781713122063677227050) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8657903697) (lf 123156241842240)) (node (node (lf 837764100167843978) (lf 1144024264971616328) (lf 837764100167843978) (lf 837764100167843978)) (lf 9003002018649834406036) (lf 2105473) (lf 116557896908864)) (node (node (lf 2007219) (lf 9445795890026731372552) (lf 2007219) (lf 2007219)) (lf 1040479) (lf 3408193) (lf 109959484866584))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112158508154904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443023509) (lf 792723697592205324) (lf 16443023509) (lf 16443023509)) (lf 1826975) (lf 3342661)) (node (node (lf 1207006484530044932) (lf 94561624227880) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 46734412161093) (lf 6494019616045590200356) (lf 46734412161093) (lf 46734412161093)) (lf 15638257865) (lf 10939924544)) (node (node (lf 14765211796) (lf 8322023470) (lf 14765211796) (lf 14765211796)) (node (lf 130305886871749) (lf 1071953475719888944) (lf 130305886871749) (lf 130305886871749)) (lf 13577380159482652917808) (lf 918844288233209928)) (node (node (lf 1417261) (lf 1008922873085821012) (lf 1417261) (lf 1417261)) (lf 974919) (lf 8658083905) (lf 1008918476381487180))) (node (node (node (lf 4630618117) (lf 774706001621647390) (lf 4630618117) (lf 4630618117)) (node (lf 138001528610987) (lf 1071953475719790604) (lf 138001528610987) (lf 138001528610987)) (lf 1990885) (lf 3424597)) (node (node (lf 927828394254614662) (lf 8322023464) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 15503843527) (lf 9445588739837034741796) (lf 15503843527) (lf 15503843527)) (lf 8389501029) (lf 116561319460888)) (node (node (lf 6509813785) (lf 1008916274136809526) (lf 6509813785) (lf 6509813785)) (node (lf 131405666967695) (lf 936856480001851452) (lf 131405666967695) (lf 131405666967695)) (lf 17114783987) (lf 139651063988348)) (node (node (lf 59926672416781) (lf 116010288382000) (lf 59926672416781) (lf 59926672416781)) (lf 5973385289) (lf 3227913) (lf 102258474024984))) (node (node (node (lf 13355786375) (lf 1008893184392478750) (lf 13355786375) (lf 13355786375)) (node (lf 35738356211759) (lf 738668408241160206) (lf 35738356211759) (lf 35738356211759)) (lf 7047258149) (lf 3359083)) (node (node (lf 1220629) (lf 837764097012875308) (lf 1220629) (lf 1220629)) (node (lf 128106595147913) (lf 8560145025396877279270) (lf 128106595147913) (lf 128106595147913)) (lf 7449731119) (lf 1008913530458210348)) (node (node (lf 10773348923200854310916) (lf 9371954898024021098554) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223433) (lf 8707746012778725933118) (lf 6510223433) (lf 6510223433)) (lf 8523833403) (lf 837756401773658142)) (node (node (lf 61026184060971) (lf 8781388844198808289288) (lf 61026184060971) (lf 61026184060971)) (lf 104576584825608356753915930) (lf 3473695) (lf 1144008871808172056))) (node (node (node (lf 109960827576452) (lf 7527172388865490616350) (lf 109960827576452) (lf 109960827576452)) (node (lf 140200551866527) (lf 9445669792535699652622) (lf 140200551866527) (lf 140200551866527)) (lf 9003074085041038983332) (lf 3473789)) (node (node (lf 5972893705) (lf 8265096202707324796972) (lf 5972893705) (lf 5972893705)) (node (lf 7181279307) (lf 9445534699940041080874) (lf 7181279307) (lf 7181279307)) (lf 7449944145) (lf 927848738104918074)) (node (node (lf 57727649128485) (lf 1008922871206674496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1745107) (lf 9003083094431732973676) (lf 1745107) (lf 1745107)) (lf 115457138711704186634616894) (lf 1144008873016803372)) (node (node (lf 11215908654132681343016) (lf 1062924286098374664) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6241820749) (lf 3326251) (lf 109955995140120)))) (node (node (node (node (lf 1138823) (lf 113258019799064) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503480342) (lf 1062939679260966924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 141302345474257) (lf 3424585)) (node (node (lf 9961593097067773902854) (lf 927836086473162792) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97926681115941660810297348) (lf 7231916400593078714404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939) (lf 123154966773827)) (node (node (lf 1302559) (lf 1008919572671741998) (lf 1302559) (lf 1302559)) (node (lf 130306960629957) (lf 9445831940813982957616) (lf 130306960629957) (lf 130306960629957)) (lf 2007157) (lf 927853686511222860)) (node (node (lf 59926672416811) (lf 122606955347980) (lf 59926672416811) (lf 59926672416811)) (lf 1827033) (lf 70926889394241) (lf 1144037460319125600))) (node (node (node (lf 11074084997) (lf 7822194193255813709854) (lf 11074084997) (lf 11074084997)) (node (lf 1126004372998013082) (lf 127550328635404) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1990887) (lf 3391835)) (node (node (lf 114910844559497) (lf 123153624596520) (lf 114910844559497) (lf 114910844559497)) (node (lf 1646665) (lf 8707908128071660404772) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 878304192522305566)) (node (node (lf 319523) (lf 1144037459110920246) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 1044949469739221052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023657) (lf 9664118808)) (node (node (lf 59927477723149) (lf 140752454680636) (lf 59927477723149) (lf 59927477723149)) (lf 5973286937) (lf 3195149) (lf 123151745089560))) (node (node (node (lf 11208417415) (lf 7527109338470707314718) (lf 11208417415) (lf 11208417415)) (node (lf 69823350956079) (lf 8707610878401625505806) (lf 69823350956079) (lf 69823350956079)) (lf 7852564517) (lf 3457393)) (node (node (lf 1220741) (lf 954857684640202796) (lf 1220741) (lf 1220741)) (node (lf 128106595131529) (lf 8707800042780114944038) (lf 128106595131529) (lf 128106595131529)) (lf 140203773452495) (lf 123156241842222)) (node (node (lf 88859811084653856798556166) (lf 1008916274136809536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573321) (lf 9445795919713545322558) (lf 123709085573321) (lf 123709085573321)) (lf 16846315707) (lf 1008893187614048286)) (node (node (lf 61026184060943) (lf 7231871349203642138632) (lf 61026184060943) (lf 61026184060943)) (lf 2056413) (lf 3309861) (lf 116553870065688))) (node (node (node (lf 2885787659) (lf 9371846796239801221150) (lf 2885787659) (lf 2885787659)) (node (lf 17047216286) (lf 9445804900524521013262) (lf 17047216286) (lf 17047216286)) (lf 6912794663) (lf 3408255)) (node (node (lf 3959644179) (lf 1144008871808827436) (lf 3959644179) (lf 3959644179)) (node (lf 1679437) (lf 1062942977796046890) (lf 1679437) (lf 1679437)) (lf 7449747505) (lf 109955995140131)) (node (node (lf 1400875) (lf 139646433460288) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 141304358887615) (lf 123154966773814)) (node (node (lf 1466419) (lf 8781505937789120135176) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3309875) (lf 123151745286168)))) (node (node (node (node (lf 1335435) (lf 774706000279437342) (lf 1335435) (lf 1335435)) (node (lf 33539064487979) (lf 792726996127137804) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214564942032) (lf 3457357)) (node (node (lf 87420906365063) (lf 102258474074152) (lf 87420906365063) (lf 87420906365063)) (node (lf 7822338331541218279556) (lf 9445525689442251440164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 107213926793240)) (node (node (lf 105014032031887) (lf 102258876825654) (lf 105014032031887) (lf 105014032031887)) (node (lf 1062970472097464516) (lf 9445588747533616136242) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007269) (lf 954876383787122766)) (node (node (lf 33538124898317) (lf 14965768204) (lf 33538124898317) (lf 33538124898317)) (lf 1728711) (lf 3162371) (lf 86864505847832))) (node (node (node (lf 13221798021) (lf 837756396002197534) (lf 13221798021) (lf 13221798021)) (node (lf 68723570860077) (lf 1153025966801928204) (lf 68723570860077) (lf 68723570860077)) (lf 1925315) (lf 3440993)) (node (node (lf 114361021636750) (lf 1008900880973807660) (lf 114361021636750) (lf 114361021636750)) (node (lf 57729796874249) (lf 9445804912619148918820) (lf 57729796874249) (lf 57729796874249)) (lf 130307833233612) (lf 1008913529518686238)) (node (node (lf 1368227) (lf 954865381221597242) (lf 1368227) (lf 1368227)) (node (lf 44535523156041) (lf 1062977062656868412) (lf 44535523156041) (lf 44535523156041)) (lf 2105577) (lf 112159850332184)) (node (node (lf 130304007577765) (lf 882780298318807048) (lf 130304007577765) (lf 130304007577765)) (lf 15101272265) (lf 3162383) (lf 837764092583575576))) (node (node (node (lf 9740061028098481635332) (lf 9371783745845017919518) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 69823216705591) (lf 9445525677347623534606) (lf 69823216705591) (lf 69823216705591)) (lf 15638241477) (lf 3252619)) (node (node (lf 2080579607) (lf 7527172396562072010796) (lf 2080579607) (lf 2080579607)) (node (lf 8560262142083443769540) (lf 9445777892120896274470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139654017663182) (lf 13086752822)) (node (node (lf 126455045701766) (lf 954875276826345536) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724066449) (lf 9445831951809099235396) (lf 114912724066449) (lf 114912724066449)) (lf 70926889558077) (lf 9664200744)) (node (node (lf 61026049810447) (lf 765686707470549000) (lf 61026049810447) (lf 61026049810447)) (lf 2056395) (lf 3227943) (lf 102258876825624))) (node (node (node (lf 11476787339) (lf 918821193724297246) (lf 11476787339) (lf 11476787339)) (node (lf 8657575997) (lf 9445795896623801139220) (lf 8657575997) (lf 8657575997)) (lf 15638257831) (lf 3539327)) (node (node (lf 1532059) (lf 139646432886830) (lf 1532059) (lf 1532059)) (node (lf 59928820162573) (lf 8560145027595900534826) (lf 59928820162573) (lf 59928820162573)) (lf 8657936465) (lf 112163272884288)) (node (node (lf 102815948431499) (lf 8265069196502723313736) (lf 102815948431499) (lf 102815948431499)) (lf 134704470204565) (lf 9445881521099197104318) (lf 109960827043904)) (node (node (lf 1089973376418857106) (lf 8781695088973470040072) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1810637) (lf 3309885) (lf 927851479636181016)))) (node (node (node (node (lf 872488965) (lf 1008893184392364062) (lf 872488965) (lf 872488965)) (node (lf 34638576115755) (lf 1153014971685486604) (lf 34638576115755) (lf 34638576115755)) (lf 876647) (lf 3457359)) (node (node (lf 113810124955783) (lf 8321876008) (lf 113810124955783) (lf 113810124955783)) (node (lf 5302198343) (lf 1071946878650122276) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 13086752792)) (node (node (lf 999903581552459918) (lf 113254932676662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100949364644900102929465414) (lf 1044939574134423612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986798647) (lf 1008922877850550356)) (node (node (lf 26941055082509) (lf 122606552842276) (lf 26941055082509) (lf 26941055082509)) (lf 1630359) (lf 3350935) (lf 918821190502694936))) (node (node (node (lf 4765048839) (lf 86869740470302) (lf 4765048839) (lf 4765048839)) (node (lf 35738356244535) (lf 1153049056546455564) (lf 35738356244535) (lf 35738356244535)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 82814444134824463330082835) (lf 1008900880973873196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99135754527527676485861384) (lf 936839987327369254) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 130307430383788) (lf 13087244328)) (node (node (lf 10773096719422698307588) (lf 8265042167208377647162) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465225) (lf 1099008059235991612) (lf 5436465225) (lf 5436465225)) (lf 2056315) (lf 9664692248)) (node (node (lf 129753983303844) (lf 738665109706276872) (lf 129753983303844) (lf 129753983303844)) (lf 1007709) (lf 3424531) (lf 927836086473162776))) (node (node (node (lf 79174032212100) (lf 954849988058808350) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307647519) (lf 1071934784022216718) (lf 34638307647519) (lf 34638307647519)) (lf 15906676901) (lf 3375485)) (node (node (lf 10671546515) (lf 8265060173910305767468) (lf 10671546515) (lf 10671546515)) (node (lf 8560262142083443769480) (lf 792726996932493354) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8657952877) (lf 139651063988278)) (node (node (lf 26940786663433) (lf 954876376337989696) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229322190992) (lf 9445831958406169002064) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 114852675792889672658419804) (lf 918828891647868972)) (node (node (lf 3288719401) (lf 855758700152324104) (lf 3288719401) (lf 3288719401)) (lf 1810525) (lf 3162411) (lf 954865381221548056))) (node (node (node (lf 1206988890263601156) (lf 8265096195010743402526) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1614019) (lf 7674593222366639472676) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 107212988088350)) (node (node (lf 12550627475) (lf 112155286831150) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939109294114947084) (lf 882802288551755824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8657903665) (lf 123158389325888)) (node (node (lf 1053944578930204834) (lf 8265096220299510841420) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9003002017000365523092) (lf 8658083965) (lf 123154966773824)) (node (node (lf 12013838485) (lf 9445804897225986129928) (lf 12013838485) (lf 12013838485)) (lf 778271) (lf 3522881) (lf 1144024264971190296))))))
set_option maxRecDepth 524288 in
private def p17693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10142ba4579880a15e21aac3b706a9149e2938be08c1704dc5d945c382722d8a1bec1b117250af61be82bc882b10041db8414871315f43d1437d87720fc420087b900ce10542c988d50eb60ff42008413066a1d545c083531196232446683af00aa12143054123880e048a19ec40714150afe1da83f506ce034c1be42bd91a2234c2c588d10f72049c413833d1192019c3dc88d307ca03c45fa88cf00aa0eb41fc8347090a222431b86590c1e170c15f82bd050e0e2446580e9018e1b0a19ec7b911a2049c41380f10eb60cf446983e5075a0fe44e9840d0c6e19642e186c10f7222f406c8bc501d11b0e1fb81048d8323441d683f911a60f943ad8127104e274c20686350cc6184c203855101e21b04361805301ca22cc53a80cd019e007404981e9016129d64698a7506ae232c25e84a914ed22ce46888d307ca22cc2ca4abd868a12a45ad49d386822fac4e948b38a6e2af41cf82df05ba0cd41ab8351050a232c46684a905ca0bea1bec51906f90cf6469858b06790e3e0788104867b1ee41dd88c90a720e541c7806700aa1b0445e8127104e1d6c078811b0aa2026c4598151119a052c19e8ad10156275208fc407023d2fd60788bf387ea0422305c29f05ca130c15e860b063d03ee20380fa86ab10041aa4bf188b2122a312c62505712fbe2548b40812f024c04b801c86ab0fbc1aa84128bf717ec13c4bed8cb2183a335c66d07fa19ac2b34bdb880e0a941a88bda957b101c3608067023a046c2b78097013622f445981e902a223340ef84c702962af25f5c09b1199182e30c860a97d30ba418a437386c60dca5f3c4010829274e1a283470682232c4648b751199271e4fb89c702ba274a30cc66d0c312e4609c8b9097ab09845ea4be59792192a327c6510c9d2f560a5820e97a719842fe4bcf819a033c00e4bc1879e0f4411640a3864e028a1d9c36707652e261f8810896e715045e145298a4e14a421f489587e22f32448c367171117fe30085fe820f031c083488f8ce6187e328861e911b101c1338b7291170ff41328bce91130eac1a3840c910f11dc245481796fe04223d1c40107722f023aac3ef06b2104a2f8c6590be1188631b85d38cb2170a292c5250a4210fa033c88900ce205c09287a280cf22245ea8895080e019c5f28bd311220fc4209888704961d5419a8bd5112a0ff41a98b8106b2223c445888d0ba60a7c17286208bf717ec3354be5880e2f4c5e0889097c7152c2a4843e97c30dac2a4850c97bf075c5834bdd880a1534133857a97b7026c19643f386ce0fcc1be4bd187ee0d3417483108c7b114c25c437986ce0de231dc63d0c75019e1dc8bd111210196032800900cd2f662388bd788a6122a28bc5150a2e10fa5eac40517a622441dc859317812f4e4448bd182561e8a5e7c4c50ad12f3607881088aa303842a840fb81f6024c08d45f58c0217d25e5c633179319b43354bc787fa14741258566978b031c0814bc387fa1474131856697830fc420a46618cc619825dfc2bf0c4b1894331860c8c4f19643134b7b8c4a198c2e0489396f619822fdc66d0bf512fe20084be828700ac0a145d38afa164c4498895098615042b445a380b611fe2e9865b0b4511f623f847d07452ef624f84d282af04dc23f81568b8b18f42e24bbb830e12e20a2c12d02892ee603c83dc976f12740bf4bb5892e06fa039c49303ae01cc0b94bb388ee2e625d8c0490745088e111811704d12ebe23884d2975b01cc0e98172975701dc0c04ba988a612da2d9c6310b6601fa0a3c12d028d2e9e03e8ba5879a04225d1c06f01090506096844f02812e86035807e973f0b042454377825a111c0a3415780a2055a080c03506ed03fe08080ff003916be32e85ae8b2f165c00345e98ba6196c2f481e6973b117c25c429184f611341b882908bdb0c3c18383dc8bbf196c2f645998bbe1664322429d84fe0a725cdc47109152e660258154972f05440a9800f085a0612322c5ad00fd175e32d85d28b3b16742eb459f8842167c3224b958932126c1ee45e18baa19742f04b93826a2e4c0a4842302a52e4e004800b02aa10b40c04b91893a06025c7c3190b592e3613f803708ca0a62324c27f006e119414d43198cb6177a189c319079a0c4a085cb7f021512c625880850c922e2e31885b287670ecc5c4c3f506f92d865b085de970f16c4302c6570c092d862cc8b6096db01bc0cd808496cb04d401b84650291173632b85cc96c7128c03d818296c316b404246418b3a190421044bf87da0ec420944bd897a109425f40a5826200f40e9814e8147028c00780a489cb2d8c2728b6109be2d925b1c4e516c52d9e01d846b029d139627284f109ba2db2272cb6709ca2daa061c13b16fe00740618104970b01ec1ee4b8380ee12740c24b8188020edc1ad84128aa3025c166c0f102350b0616682c10745153e24f84d488c315442a7843e85c303ec00e42db85c20e4416d437784fe0ddc230829c96ff03cc07a801c96fb198c3124b7b8cc618d25bcc4a912592dde17683328c43130c33a831f0b4316843104b7588060a941748349065915de2a6857689b3127c0c244d789b210b426b422b82fa060407b84a109460f72114c22b07b608a25b9c0fd02392dc613d8347068a0a325b7c4e709c22cda505c0f10239270e0968142936f270c0128021136d270e505801f1385) (ReplayFast.packedGroup 6 0x113c63bc02500d631d662c814698af315c4324c7384ba245a638c49102e531be23d815298db012c0a84c6b84a2098c4794c69808a0552633c04502a131960228c6388ee055244dc4c50986226a630c03900ad317e2e6813e84370abc1ae42198432086a62ec3ab1299316e128824b048a210a62ccc0100fd095e13182571095313e01d8c4e98af095449e49898b22161c2c6898898ab124c0b94c53807a076c6274c51892e1342627c46d029d313603b84d88f7311ec3dc413f804a04fa105c3d307920422104c20b07160822625c3bb00c53126013828d170e0202623c02113850146028804b0659311624e81b3104d310e24b847b064e1352620c025138530fe2fc85aa987b01bc0e181729877132c2b44c398742195c2b94971868a0d041a38970986f125c25b4c3581560d8255ec58b157930ce0218a8a98630b3c22b8031053530be229845b0a792fae2a38bea985b0d042618c2b0aca0e0c1c3840d16ce0c7a615c6730cea187c31d831f0702103253ac4c30c86147453a4c2994422a340d68b04984f00c422b82cf0531309624e845f036a12ea60ec64f0c712a4654b81a9145128365068a9b145e067c5814a0d9522288c0ce8a0c952306a40d18a90951700b403141959516307450c8195141130760cd8c1c951728c454e819315dd06460c8819703522a2a0c8ca1d0322283a611c15d02c22a32610c013002a14a260fca3303262bca60ec1ad1511306e24f817e98330d1439b4c1787c6103204fc3e3068a103204ec09f013a007260ac431086e1352609c42509a9302e1fa83788c5303dc084456d879e0f4411742e1873e038419682ed0039043613082e081a30fd4068810c85c3132c14f82e50c5215b204bcc0b012d04865bf8bf2812f025c6058121023e0384170410382060f440864c1186ae02e2607c0fd023d303615480990659302e07c80df0239083628e820c8ba317441464c09864e0d7a603c2e5064119b6070866c8c870d0c172829f0c85105e1a984168eb707043ad81b88b8f15142548560822b171c08a454b8a9615ea600c5cd0b6112be2578560950f2a1c6038c0115be06a450b4c078312067c0ce8a18980306440c98a20950f30045468a07032e2a1a600cc01140a068c5444c05831206840ce8aee980706440ca8b04980306340c58a0897ff03040714475806a0a72168c3e706e90b0e16882c3074511ce23a84730745282e1a18a0a8cd719ac2064bfd850e0dca5fdc3f7021119de0bc843e8beb17d433b466b8cd618ca304c3a70c11180e03b801c884310843014bf9893a2e722e3c5c706452fde14183dc97eb11c45f14beb84b6233a5f0c497087d042e005810a97ab2e1c14645d18bf217425e2c4cf099a10fa5dfc45d05310ab615683a2976f0fc45f34bb38a8a0f1a5d6c54d0af51486152832a8a1b14842864bab87b20c525ccc29f0c8d2e5e04c801c9727148c2b9438f87ee0e3a5c1c51d0acd2dde232829c96cf187c31c4b638672191a53bc2a506bd29d630f86730ad5282e14383e7177e0dca082c0d302090dee069837a93a70c7c447856480c3010403048d584ce234e2a6857491a319c406c838c8b8f187c2e348cf898a15a2466c3c30ac910461d88410894f129c2af48cb854a0cb2464c031052d22f61f88b8091670ee4148410b87ee042a314c88f063d1826143837305f61824314488b8646222644785688d870dcc5be8635081918961f382870c4a0dca2d0c5a10ca519b606f801c8acf15042b34663898e0c8a32ec3b90cb70fc4209465981e20334361465788f6055210dc21b078d194622b82988c8f0b9418f4305860a0f72321c4c3063d18fe2a0888a8c63173c5c58086808f011c1d1441187da1042317c33b09520bec18f86190c2118b624b84ba845704e4115462b8a3a2f520a1c4510285185e09c8b968c2704e45db4601825e2eb20f9c16316cd04ce09981f2829f04bc0a74173826205ca0bac13102e905c60988170851b09ec146428f84f60a3a145c27b05150dd61b18374881b0fe4206456787fa159a08ac3ff022915a61fe85688acb0ff42b2456d87fa15b2191c3fb06450c7e1fd831e86430fec190413f825a04fa2eec6010bb9001e32b80068b4f195c2d345cb8cba172a304c6510c2d176e32885da871b19641c640bf8cb202fa2cdc6630b35181e3318612892b19b424a43c78cda0f1a2fcc5f90c0d0a8e31882a28b7b18c42de45a98c6216a2210c65b0841165e32d85968b6f196c2db44958c8e1252210c63f084116fe3218420878f18b41e3459b8c5e0f1a1c6c62b07190a8e30482a2817f16fc05f40078b36001a3aac3f9111115ae1fe856a852310043aa402980520a42039c13100e5209e09c8baa8f7304dc5cc4551880e1542166c40705991d6e09c8b828d8311ec2a74577880a15da307c40316ed136609c84d8852b09fc14a429b84fe0a6a286c36b0a19052609a814882fb04e40be44178802105a209c40108251046200841082ab04dc0aa4153826e054a0a8c13702a10dfe1b3837e86f70d9c1bd429784fe0a5a14cc27f05310cb6201832c8833100420c42ad85020ab20c2c139030905fe09c817e830704e40c1418182720602197c403065d0cae201832a8663100c198433388060cca2bdc4050af515ce202857283ef04ec0fb4121880e048208dc40702350476203811c8aeb)) (q (ReplayFast.packedGroup 6 0xe2a08ac673022922e61a988b8911f0cec44747438e5604943a14763857a04ac3b14c6b98d61cca666c9eb056a2cb263fc1e50ed120862618320903b2084254881c8aef31fc096412384ce03f446985770742326c0914c3f987e0a32614c07702f92ff601c84a1803e016a1e2c4a107892a4e20380f117ed0c8630c8bc9064110661dc8418919b059c62048bb807a072c0a7466b808a018a2c4c0f1023d12862508589033a067c5184589894228940d48c28894306ac0d681a114410f1625083c5140e06bc61443c5834a0f12250ca93141e068c54e420f8a3a083a0bfc4a102fd0c8e28e85890cd50c861918321070e233245cc09b17fa0f341e8832d073e046a45ac54d0ae522c615a828c904b088426c475987720af445c88bb171203c407b8825116209b412882350eb20a4466688b499c70ee42c98be6999b12f42548b208947128c0c04c0b8772164c5db497d8b16241a491c58b124524f6261893c923725f42c0858f12a5215e48d8856950716345414365860e338a070c3a701c103e607c836485c3128c605410d8a3a0432090c0d10241037e06f82e095070fac5414cab9a360c42116c26f045923de124824d11ed25a62c8896892fb25442c4897c92df121465543c5834e28221c5c5410ac104562b4856b078a0e2c1c381148b0b15042b443f38b0a162c4b742a7854e0cb21dac3b507e516fe28885130b7d245e1a88ccc84b3096448b4bf786d22fda697c3e50ac133661a38776865f0ba41974aab966a15745ad49f385d20d2429049d393e62aac0ad8acc8c3b0f8c66c43c18686190c26182e5053e18744e983c1071934b61a38345129134ae22e829c8fcf049c3f34d2981ee32325c2cb8500f20602478c24911e12d8e30c8b629237094448d4d27983a141a692c15f189d348e09d81390451348609287fa9a3f0d4c32d4d1d853e0cdc15d4d15867e0a7c0458d149a37117425c4d19824e1fa268bc42d09710f661ec81089a2b096426381148cc70a7c3314bb1809a2ec2689cbab17f50516010814491e309344784d1185d20d3418a4d0f88a2051a67ec2fb19fa157a5ccc337173134360f0872c9a1704944094d0999ee09e2683c34b0825341607b8bfa9a070fac2b083c305f531ce1318c7292570a1c495429588ba0a525e9cbd304f132fe1528351197d340659382f9145933fe25484ad0ec930361a98c0c99fb0a14287837899f700d45df4b85970a08aa67cc2e5197512be1f584ae8b4707cc01d85a283c707840f188b699ef07840f2889c8a37034c28d889091eb093412488f4980f0cec0458c0699eb136460580f507b933ce09287e099e302e419380b099df0554153847b0665337e2118cde996710ec21b8283196533b60d984bc96ef00dc5bb4ceb8402040a674c0f303ed11f60a88153009e11f2605c07b03090ef624e8182860304d409c81b885fb0bf41de83008ccf302c333465185921942673c3f10c51339607b854d045d338e22e849b096d338624e84b699bf10b425b4cdd893a061266dc05501d12ece0db84bc86ff0fd4101837e884f109c21a84b687ff0ffc5d94cd985ca0ce42658cd7985615aa5cbc339182d025604a8b9687670ecc12e826511f50ece4a3825912290dfe1d9837e99ab0fd41ee44af8a8a08dc2574cd381360b3253bc2dd14ee0b6a668c5410cd5333e22e8474999b0a941764ccb986e152c25b437f971a0dfa664c3350171327665c837298b7331c14b491b8492090c48d485798b6327442b45a1898e301c2d08504980f131c6034cc7819e040a662c0f50211330e1408369074533061f18754993b090c64e4cbf85be0b6465ec45705391e261a2833b0f1132ee1b183e70b35223e261856b111e301a5d9c0ed17652f965f285049973031c081410587ea03dc08248cb86a2232a65bc3b7069e104a651c4c3067614125fec35308260e441ca832d07b2046a070c3e717f9030607080c10039327611f8245109131ae39481290e7930b62c28c2c8b8f0fac2e34a0b874e282a312c3a70c4930f624e8ca284af092c12b4c0384ca31aa31fc18d18790d9606f811a8313062460142a38afe18fa05fc365017d09f613e82a2882f0fc420b4c3987c232725e3c541178d2ffe0278c388287010c5ff412d825a050a65ac1f50a4d32ae3aa83470c72302e32785088c5f0b941f5862e950708d42e343ed876a302a1d8c3f7062d0de61d883ed06f127de1418437050210c41a98caa86f70ec41f6837a938f27dc4e3816302d22a0a659c55307b932c62a385410dd532be3278502995b09fc14183169957134c1954ad386ae0c42558c4c709861b4a4fbc9f715a6056c5584ca9827a06540d58190844b08941ee4ca1887e3284653c58b0b221c0a652c3db0211328e0d984ba994310fc37f858d0e450bb604a82ed0659327e61b84b7093215ca64ec3a508192f1e2c18bc6993701dc24f818099330c2c5c64c97824e1faa64ac96b1927218c09387f09923206c4528c8f824e1ea2646c13b027208c20f9c12f03e51ebe09287ae8f2704ac3c948518fba04944284c8b98fe0512644c12b0f29267e09281290f85177e2ef8132933711dc0a9498d9336264c4cb819d1319266e644899b0346267a644c19f035226a2643c02518e93216475858911dd320e22c8c81805e052263fc5a90b9d31f621684ba98f71014200859498f3) (ReplayFast.packedGroup 6 0x22633f869307121a94653833907c60b9404483210a3a130c66b432186421b22044c23d06420ce41f18c0f0d3202241d6840d104218ca190c33909960e1c30e823d04c2303c04483210c662e5c1d6869a870f0ce41f18383070e10345b386468713006c35286e50cd21b641d886cd0e2a132c130851d077e0e242b586750c7610341d686a2877f1604389438988120efc1f283888d2719fc34986ab024e1a8a355c429086e19fc34984b70d4a006400a80a7182a1aac25481290d96022c2638a6c8d57049c35546938d6604ac349456587c60b94615877d0aca18cc1c1840c8d630eec16e469d87c60b942a08c2c8cff34142ffc01b0d3a04ac37043b18a4630545ee43898e461c4c3c58726843b04ac33d4219824a19fa0fbc0ed1a29006e1d88389001a005437f869f0d16006c09386b117f5006e00d83890e061bdc35286f50d3e0aec15f86fa80370e2434f83b10dfe0eb410886a507f610dc21d801b087a0064218842919420d04381854507ca103431986350cc217fc37b84b705ca171c25482bf0df60d8c65d81f7043208740c28ae48bff09fc14183f715a50cf6135833c832332a40c844a595b22b3c18e8a4e87630e241d882110d4e1aca1d8c3890d4a0ec417280ed07f61c0c34584a50c360fc445e8ce30dea190c38244a58a8a09fc65d837b86f61bea1d8c3890dee0ee4148868a871317fc1d886b5094a0e2435283b90d721a8c148867a8d73163411a843708520bbc17283eb096e1d7454184a90d5a197c2c989b307fd0ec61d883890d511ad61d8838904221aa4353c3b9080e0da41f880f1176e164c659458f8b0e163439344a587121a4a1d8c3890d4a163c35583e5046a151415f86a70d6a18d43308561094a09fc1418a8307621a8a35ac341187119a61a086a48b1f163c2ffc3890d55154e15f871e871310ec21e84290aa610dc21883891941154e35285ff0d7208d42a98669024a04ac33f86b707720a4435a83eb0eb919a609286ba8aa710ec2ff8211086e154c54983f10cd21a942ff843b042210dc35c855315260fc41fb83df046a04ac3ae87108d7317fc10884370876049435c855315260fc436d466982561c922b4c547098615a22ffc1250bfe04ac60586b68bff17fc605812b0db917fe605823f0df208d409580f117f61c4454186690bfe342237ccc0b0db704ac39146a58db61c7460586a48dcf10041f880f717ed1b6e38d86f90dce197c5e48bc70db51b9e37c86a50e1e08d467386e68e1f1c6438b83e90df2346c35283f1094a12a4656870e8e3309fc1bd86a58d4a1be4095871881fb101c07e8bf6918f127441348c3922a09044a348c192ca131c4844615972a18f215dc3a909520fac172833b053e0a1c30482fb0c2a2fb407282ba8c5f0a7c143862e917306c46404829892218fa3e2c02701091eee101853c8b3f04bc236859e8ecf130c3be476584c218723afc7650ebe23aa3b2cd3b0f89194601a86508ebf1d9420a83b9190a0a4447083f10cb60af4671835311de23943af8a7511811d7e3af8245118d1d7e11e88d511de0af412588c08ebb0cec25485411a36130c3be865e882b10543ae84150ebe22cc46b475f882a0af42048c8511b612a43b387bb105222e446c833b0eb2131c0f0875f0a0a192c3268619179219843238a83070e230c69a8c0f04ce23723ddc4151a721eea3b3c4150eb91d7e19d8c85011216843ac4415876e0fc42098335196e105445e8355057a32143b2875f19fe1d841f585930ece1504261877d0c96197c65182751a3534f62548b6899870fbc671462b81b218aa458c02311612fd600a801b01c6330a2bcc5230af22fd42ba4d31957629540e98ade990b32146058d31057932162be87a3190a0af269dc12b05792dee5bd80e89a73049415e4d318b1a16444754c85990a163c2c188ec9a2f00c45df439d873a14f263ac01f05ea22c2311c62301c1301633683a29117132c44546238c4618645cc48d58b26234e29188d28a33148c46a43b58a320ed25c7c5230b262352239c4730915224606988908f170f8c19c878a970f0c9c26b4b6f87ee0f6418b48b1888a22c253fc0fd0a9a099c117439b88da124c0ea8d30872f175c18c80a5083e1802163c39b07220e7c1cb8473058e122a4e9caed1582074c52d413d827a29fc0b189d2827b04f40b489d2936f008c4db48f196862bcc0ea8ac490872e3c0b9483791e220dc4218241106920de11f8247106d2a365c3808491f30ad462446b181e21acc3588b7e91e3090c47848f380d606b42258c74916f108c68b4145889e051212ac8f9107209544794759916e302c3ac45158a2a2dbc59784dd166114565998b3909e62cf20c4c515180a062456f4515951a2a740c78a888a1b11c424b8ca083eb10fc230851503ea1432683c44b035a31023bec6191792191c2b6c3870ac904761f78d06818303f408e8589019e030408480770ad91cee39d877c9a6f0fdc5e64c3b9126305a467c541119d1e2e26582e5185630ea39dc73b0f151d3607e8b888e771cec09288950e991e2e3c5812b0e7534d62a0857f0ac915e629185789a6715bc26b43f387e625b42bf896a940b0bcc159828c8977061c25d4157872a055a0bac49102e9055e0ab8155009e0e8a0cac1b5190506460ca8191035e06645024577804615dc02d4d31829e000c0b94d1b8b06))) (q (q (ReplayFast.packedGroup 6 0x2574121894087671e8c1d9425d84a2097449948d5895221d238fc8d50e3e2602357c4bd030e309422f8af3186e01bc3578b4291b312a44ac48d5895612a446f43b384da0ecc592456d85ca130c19d856c87f7151c1fd866f0ad115b61fe859b0c3619bc2b6831e919f130c48744ad895612b440348cd895612b44ad4705898a130c4804461927a24d2117c461045d096e12d82611231159e19d870487070e0c2b3865e91870784486422f8cee08ba3aec3eb0eb90e660568c0882af0e640ab43f393120fca36fc0210dbd1b8617c86e08a7f008c29f44db888e136a00bc00f002d028e05680a28183348c060475d8b061d72286c4530a190a8615088c2827b014c09e4849898e271a38bc28105061c5a420c8351092210245ec5910b1a260245dc1911909224e0a588ae911b2434494814b1155222e19680148e4b12a439245679792159a41ac24f1069220e5978a9902ba2afa1c6c395074214f2150c24f048a23ea06ec0070c820374150838c909309341238848906b092c601883490e7114c4434837890a282a312c29f066e1892331c33f0cc5002e0c0800b029120863748b088d2329545ef8ade843b08743484435885e10d2401cbe317251e5e1ae8acc8f1702bc189477d877614f221ac43509a91d962c8858d11011d362c8858d12591c9e0f083450a0d1c961a285048e3f12b43af471d886610e426a471b8a4630bc64f47198a3a1d92331c08b0cc51c5e19980148e2b148c2bd47138b1625a2387c9570e1e1c4c44a88728e27255c09288028e1f25fc095880284cb0994045888a8e0b130c2a083eb09520b943be86110cbe33f22b4c25d0ad11bee4f58aa102d22cea37cc3d10461073e57881cf14a51bd61e683d100f91bb666381488dd31ba457981a3143d1ba60c6818b14650e761408283065600521c8c3910739187630e8a91033a068c508461d94662a840cf8b0887671ba41d9883d04b6220a1fdc3fb19f106660cc89a91326065c4d14199833226940d1898e833306340c58996831f06640c786ed031a1872376c18f15de068c50e418f834a069c0c78a188dd7072c55c46e98766215208dc17d185201e408d42ad892e2eba062c2e50215004600880c5055911ce22984728dcf148c2ba46e587ae15c419943238772104a12cc24b0645095641b825504b2094c12f884a84b3096442246e398d61b8c09581250e9d1b8e3bf81270e910286020832701560282370c449004e0a32050c077014111fe02b847f189d19a633485a48dbf111c0b489c28dbb00ec0ad805a8db7124c0ea81728db3108c63e422780de056c0c982268daf101420184d68b47007c2d146d5825204ac3cb46d38d9a24142c689128da30eec16c46cd8b2225f20ddc58b0d9906260dd81891909087e5928b11043e2bca366c3451876171a35cc6b913951b2e449855e8d731ae456046c9995612f235dc9db02c62c0a35cc16914f5199e254866715051ade47184c311d11a9e0b086a68d6b0c9c69946b3889e051a357c5990d5b071c62a46ab838e124c5b081728d5317e42da80868d4f11ac45d46a5806234aa351c05b000601fa34dc1cd1a490da6238836b06d2114c5f04699892e1352349c03900b51a0e1ea86818796042233fc3f7062919a62d780808caf0c7462986478bb216f4048461d831628c20ccc61d0c8e285c0cc8a208c8f06bc0cd8ade8c3b2894571819716091826211842509a50d9e1b38cd48bff17fc51c8b5305ee2d522ffc5ff16b60bd452045ff85e60be451d45e189a62ef45da42278926075411345d18a4609ba113cc4f0bc205ca112c227044916860f0876a8b1f1684605858e8b43163c20d86808b1f1b44365812b0d31055e1d0815684ab20dc12a456b804a23ca1c4c02b0711159600f8c608a7f112450244db833e233200bc019002d13460da8bf88997125c31e44a380a626da20dc9f7002901ee03d84a287830ff41e0440f893e33d21f3c33b0b410efe1b48cb282170f9c3044017802e042a1d8c25118e50dfe069837e853b0fdc1fa829c871311442e8812c870f011432b437b8896270a190c44b188d0aee5098a2703b62802148ca79152a076c52242499386106c45d410d807a01fc04680fd8b6e16b2044c58d049e233a00dcbdd0742223200ac0150036022407e86ae8113043404486a50e061a2c1dc827f06f61a7c45e82910dea0aec37b410d8112006c0868ce70da90436044801500361a9407e810d0dd61bb412483b90b060fc4209868306b60a443718a750dc904361dc84010a462fd207ecce70113022437f8089002a1adc09286a8802b022400a8691002a006c3a68682802b022400a86ff003603f43828b8f0dc103f61dc82910d4a1bdc1dc86a70dce22f432d86d70a7e1bd419a810d0d95005600a8ce70d4d0056352801b0112005407e8563086e10c436884db09960bbc2b1843708521c8c2c184b70b2a34f207ec0fd0dd2341438840fd87720a4467386e4802b022400a80fd0e4a22cc38a40fd8112006c1d886e919861b9200ac089003600541d886a70dd10056177808900361a9421b84310852005439286ed0dbe13440aa833b0b1e1c9c25b86d3156212a40f0824716d22d642d08ad9169a103c0e980fd044e2bf2044c693011217fc1d8832102561ab2190c5ff07621c12044c67f0d260e2404486a5194e0ce42618cb10ac9) (ReplayFast.packedGroup 6 0x182c53040d194660344584822b052a2cb45c68031184e2a8430e8b3b004a136c2e78b8b17420f645308b3500c302ac030444380d61a9c01e864687db2bcc03786ac86cf2a842288027028d0a5614a8a33004e08ac0688b090d5e28cc0138b0901361024550861d06ce173c5c58ba114c20f6461a8b3487b3171c0434367825a136c0ac836716750a565198b4105f211240688b09034e009c04385b10b9a138c5a1829507660f3627a8b3a876711c45f8429594662c245a081a7028e2a82115c3b3165a0a544f580d116120ecc5968b8d1542059430e8a33003e26b44d78b4103820c842e78b8b00fe01a40378af318b60fd411543b39466034458489eb07660f345a08b35003e026c204835d06360f646128af30dd201bc03f85ad063216dc3568b43064e298401c81c501210f661428a3313d6007c5848aa10c3a059422889c30b9e2e2c2d4807f000601bc02d8af3199a12745d48b3a879b2cd400f809b0812069c17c80870b6216b430285b71162138c59d8b4306ba0c6c1938a61007201ac04881cb13362b121d9c3b301a233221d9c09b08120fb41a286ce86c30f341ec42c785620eca068c0d11466026c2048361166a25c42e3844316821b3c14580a902062ecc0168aa1177e2cb42288c4905622cec2298bd9058e0cc21b0c0af06c1110e0688a33054e026c17b86cf015229840358c27165a11241a38c4887670bd4129c4451891074e22182f911f103464f58a330136102412981d31676034459a8361015a040c5308039076633ec59643b3976627ac15a89eb15420ffc2bb838b830e12f2068ca3304a60a2c0e98b3b13d60ecc17a838b01a22cb21d9c01f0102139c2d88b430b9a181463a8b2d171a1174550862d030e1b7a145c06f00d60ecc57941d393d6007c04d840908a630f44438af3158a01bc01d828b166a0d841ae80ad063629840e980910b7216bc5d0818703261b645f88aa08517026c1a289eb08a6221c562803b187a2bcc0378131003e02042d885ad0c0a169c1458b2d052b0a54068c0d1177d0a2e4f5827b05660a2c2cb828d00b60164064844d07fe29cc1038b4484a727ac519809b08122d043728253166a0d74056831b0206298429f85c305f22cb40698c5a8b872cec03589eb0072007c04d80810b6216b430285a70b6e22c40478b2d024e2e3437d85648a7f026c37280ad14c210241ae831b0a7e0be43288b2c8a7f01ac4f58039003e026c04085ad0b6e023c0948d1884a72d0412982a789e62cea129c09b12e20cd45a082530a7e061c0d6819b15422bcc5f88c290b860a9a29fc2f7003e021c2d885cd0c0a14fc5968b8d08ae2a84443844b0f123102129cb4105ee026c1088253068e235c255897484a72d0417b801f030e094c04381b10b622a842e686050896310429f815b165a2b1422b88868dcb10241b08b3505ee1b3e1a387848b8f0bdc17a8b411a2e2cb22d0c2f705f22cd41658b2c87ff27ac55086fb02b60d9e22988871589094e5798b41030e01bc0df8175171a17945968b8b05f21f12050cb4301422982073caf3033628ca04dc0e719ce026a123c83511ee21020a6c921120a052c45240fd81261bd204dc0e707fe061c123810f0b42154428c86291466233c1e683f50636026c5ed8c5b14c233bc596806b158a094c1b38027029a03f21c5c2f705ea0e2a1d9cc4514c10d9e494892b124d091e123836687270c9c2a7436796120a8667b88a503be2412123c5a101ce28cc07b8247015a04240818b3507ea0a841afc95910ea049440242a185ea0bdc5968ccf1681091e07383ff048e2984150826f0a9a0d7c1378b9318de2b1444681d315e606cc5a08b790952224a1afc905064b04943e842a1903e20f44d689af04de211c0a58ac518de11f41c988b4848f2c9412388f51806234c4b64247907a2184123884684b707ec0814253921a242c143891081cf0ecc0788b890766094c07388cf06be0a842a8801504b6024c5e78102854310cc09b813908721b3c26a88f084b70b341ca8b35146602cc38d8c6716822b1417b888c81cf094c467825306ba0ecc1af80f101ce02b4519810916120fd41ff825b1186171c3ad425b8776096a073c25306be0ecc07882cd023e0e5411e825b0542039c67b8b0881cf0e540ee80af04f228cc081810913d617f406383cf07be0fd438d80e716fa2ffc5a08ac5111a12a417c8373130d0a8640288130e362fba12dc96b11b21c6c5a04253876603c42d08cd301360e7c5d2832d0766168404d80f1023e334c087825306a229841d0839f063626bc3728bff0ae62b14192803d06ce316c1ff8b2d030e28cc013806b01fb01fc07e808e84a709ac59282a104a6096c48245a18efe16840f68b08919f135c5a188db098a233a46dc985098e2452129c947125e094c48a478982b62b121afc35f166a1e243c348d5879e329243fc38715890b8624e82e1177206122e3cb77165a009c17c86af16810ffe25e871f16810fb61b08b3487670ecc1ff8c0b1466040c063888111aa2d0443a8523193e116c22e8c2f165a0fb41dd82f505e221fc085886a87ff171c1d989ab024a1e8c40287e11026148c54184a907d6197c1ff8b408b8f171c3d188608b8f0ecc3d189ab12b225ac49c88d907d6171c5a0865f0a460ffe1ff8c9f08ba28cc1788b2c87172d0414a8b2c84bb0fac1c5424384ba)) (q (ReplayFast.packedGroup 6 0x29840da8ac502b209220dac47118d100c609c89ad135e0104626860b055a2b142a68159025a2cb413f803101fe17b20cac061166a2c242778b4280c30284011822b005e117c1bf80a10456008c017809b14660c2c596802716120bbc0ca8b4303422cec22281b515e601bc04285770b620abc2ce8387158a1a9c0308a60836b008c11580a108be00bc0da8148832b02841158023013628cc1858b2d004e2c24177829515e606542748b3a852b01bc355422b8142026c30e8a3306162cb401382ef0c620d9a050cb0916820f340508023013608ac0d08313186208041da422b96862d042718b0883cf0b5444341a185aa0eca0b2ca33004a18c426d40a196822c2414a8b4116122a8451980a1158a05941e640a1804a2c240d0802302b20dec2e485cf06322e2c41480a082cb319401140a19742138c0508af280af007c035866917f9008e584816503ce008c0c38bf90dd1008e0f3816513d62c240118b3500ae02d62808b3a80af026c0b281e7161227ac0118a33003e0bbc04385b10b3a16b418c8057016a2bcc115841f063a2b1401d815f0386053a18ec471092e1ee45ec828f96ea135205ac1e709a2059202bca3316122d0c1f68b43166a06d44638a61016a0cbc18e87608047026c177830b165a28cc01180870b6216b45c5859d0c0a169c18c85eb11622cec1478ac50076057c34d8b4300ae2bcc11581c3083e053a147ca3306162cb409a82ef08ee2f5c1578349051a005420e844d04562d14579849d0a2d079e0b289eb1612026c1778b411466007c0d380870b6216b45c585a7063217ac1478af303ce0a5627d8b34851f069c248822b0799079e0d384e316860f3402bc5b7003e11c41c98a61007201ac1478ac502be072c02b81e7024a0232147c47108b21b045ba848a82cb27ac584809b05de2a840108165146618740438c5f0b6104fe01083d8826f0b245c6405b9916016a068cc1d013d026e068828f165a026c22e813f0596309c59a8b3b026e146c14a4137851e2cb409f8c27167603441658b35013611745508137030e18b42738b42826f0a3c596813f184e2cec06882cb166a026c35283f5006209fc09b82958a022c2209bc44714660094145807f0b6217344e1815d158a04dc0228816827f0a3c5968321146627ac00f828f165a026c06882af15420e24584861d02ca0a54550813f1465055e00f8156871328cc4f5845d055e0e245508193187a2bca1c4ca3305162a8400f807f0b6216b42e685a706321b7c59d838914c2182c36e8ac4871330f45798aa114662ff4039815b16860a9e6378ac481370a3c59680d11682026c1658c27054e2cd204dca3301a20a3c596809b16810dfe0c381488137026c190c37f16ed026e4f5801f055e2a840d6809b1612059419082958b9e055e5c585a90d45026e55081ad13d6007c04d840902ae2cd41648b3b0dbe173c5c58ba114c20e6414a4157954206b422589eb003e26b44d782f709c2021c5a185b10b9a270c37d815b08e22b140ab852f05810a3e0688a330712118c58484f5168214fc068828f055e0e242318a33161213d45a085ab05aa2cec04d8409184a2bcc2cb806f004e2e842d885ad0b3a0c6435386ad158a0e1c5a145ab961228cc59a853f072f0bd40138397010e107422285ad16760c640ca822b15e513d615784f488c70e2414784631682168622f851b836e3202231c389051e03441578a330b4216ac59a82d505a62cec2d981871902118c28d8b450e1e0dc41008a728b67112404d84090aee13740358b43073229822d5c5ab030e066c6408c8315e6109459d882714c201ac16345ab889215dc270806f00d62d0c5798a610b3306c464d4389851e28cc01380d1055e026c2048aa108a20e24584861d072e2cd416a8b3b09b6173c5c58ba10b2f13a45308b43015630221cbc02705ea2f54043438994660344147838916822a841cb819319da2bca1cbca3301a20a3c1c48b4105162a842288027055e026c204857705ea2cd416a8b3b19da2bcc1cb8b430b2e29842cc80728b2f01042cb815d02a22b122cbc12d0b92175c18c839b18da2b121cbc399070e2984562815d072e17240964577804e2a3414643899542009c15785a10dc206b4354429589ba2d0a147c0d1055e28cc4f5829516120e2427a8b41051e14fe6128820851f28cc06882af052a2c244f584f516820e24013853f051e2cec2bb85b1174201fc530806f15e606d464d84e9168515de0b585a709d2016c3498b43007629846218ac4851f28cc068829516120abc4f583890a7e0cd427a8b41004e026c2418c2515e601bc03f85b10b5a181418c822b0d5a10741478c39195e18e229fc2af09ea2d040138285166a0b6c17a80870b6216b43028319051a10741158c2515e508ae037863f02e62b140e2822a89eb009c0d382f90d521b821c4ca331612009c550861d02ca04b42bb85cf000616ca14ac29517660a544f58a33004e03441578b4105f21b842fc85b50b56021c0c3819b15e60df456283891676058c5fe8a6109ba326c5a1438988b21bb2161c03302050a564f58a33004e03441578aa108a20a545a0828b07122cd41c5828b05862cec1eccc590dbd0b0e14589ad135e01fc2d885cd188e056c562847702ae14bc161438985ea312214acaa113d6009c17c86e1035a0e242fc86fb02b616d45628ba10457) (ReplayFast.packedGroup 6 0x11c422c854f022e021c0c4c8bd12b6162c4ac411787ee32b408b4175923625e20b9c4f11605059e09a81390311052624f854f122e061209bc13702b2058454d413794f6059c560411787ee0ba42678bc517c60dac08b412d825a302c00382a10d9a16442c581df114d045e08b8574825b002c096800682631e0c2bf8780825b0214096812f88e22ef2096c4f9023313fc59b40a588ca029208bc225081d039e2038c04817719b4166407780ee046405340b5816a294c0e18a4c816b0714375400b80162c1400384df160d021e17c82f715fe04dc5804083806e0c5a000c0830002021a052c037057e0a6a051c8d51725028648d894e813726d44f382f913c102160de818f1909002e005800680cb05ac0af8ac080c30c641cd4051839e071c0e28a5e80570abc14c4023878a0704642400b89f200262768b3c800f008c0038009092e002c0db8b9c8017001c004809b05de2a84005806513d60e1c562815d16762f6415782d5059e2cd45968051005611441468af30bf216d4519819300c10196550849700a6056c37d83ff158a11c4305828e80172a84004800701360bbc00589eb00ca2cd40288af3146600940c980610b6217344e1812d088e2cb459d82cf17b1014600480070046026c4d689af03662e440288a3300d20c3c2658b2d058e2cea032c009000e008c04d82ef135a26bc185830d165a28cc0288af303260184600812c80a3125c0d98613170a153430484b880172a84003800901360bbc029800b158a00ec0288af31466064c03080a10b622cec2d3845308e2128402bc2af091501460048007004606cc6228a611466132c02b400b80a6001c004809b08f61a64174800b00a20552005c009000e11ec34c809b18860d245198a6110e6015a004cb4100162cec0328023001202044f540098012001c0058b3b02c60a9a004c0231682002c59d800913d60194040c0af03d900265a0800b16760024032c4f3166900260058b3b00122b14235809b0046001c5a08a33003e019417789ad135e0214530806b03a6020459685b106060c242ce81f3014a07645798b250362089460d40858046001c04d8b4100162cec519801f00ca0bbc4d689af01462e1c2cc8af316da16c42ce860503e622c40e88b2d164a0c0c18481170ae20f72032c00b1676001c55080650df6057443f400b9682001c04d847100122b14519808517e202ec011800708b2002c579819b00de12442388bf1055e026c17789ad135e007c5b685b10b5a14bc30283190dc218040ba8c71165a298410881d105822c9408c8268810b02d404d802300122b145198b4105de2a840d6815b13d6021457981bf092201842d683190c02298405481ea810b002456280b51542056c4f5809b0046001c5198025168206b423882ef0a9e00a45308b7500d6122c04284570b6200c459640b58136008c0038009158a28cc2388b4100ca2a8422c8bf100162bcc05a80bb93d606841678312816b026c177803b003e02d42d88b6c801706c424f800a816b0abc2d384a080cb026c5198b4105de06b401286311a0d00c601580ba801331bc003c0091676008c00380310b4206dc04d82ef16ca28cc5968ccd0516094a004c023000e00c422f81b71686026c177814916ca00cc5968a7304f602d4579813109260024562846d040607e45a28b11089a0192004c031000e008c0db845f0292002463140b5806213440034031954202d460f8aa10062001c04d8b9100f301e45fd40579676026c17789eb0df6015c15b8ccd06162cd205acaa101360bbc05a8b3b088e039c579812f158a0574519806118023102097cb4301360bbc51980610b5a0c640398c6d14c1028604d82ef0dbe02842e740e7954202d4018800715422cec04d82ef172228cc0348025010a16c42e68376816b2a840038b430046026c17780b515e6124c07388f114660a2c421806081cf2d0c04d82ef0c16298403985e501432e2c05040bb8b9a343a05ac007154200c424e863c8063001c5a1802301360bbc0c381b314662bcc145849300c216c42d685cd063205cc03988f114c2182c59d86df13d600a605481ec800f2d0c0188007030e2d040ca8c830169001e018818716862d040da80e713d62d0405a802306fa2b1401d812f01360bbc22c8a3302922d9400f8033165a0c4c539827b03ce298403580810b621814003802901762d140fe8b1083cf02b40f541b5806206565a08aa102cb06b4519403196862d0401880b589ba2cea050ca3300c300945d1403196822d0c011809b05de00c422c8a3300c227ac45c8af300de028456286db0bca2e2c04140a19686079c2708b3480c3008c5198b4301360bbc00f806108b2123c1be81b1158a05245b2812f08da00cc5968a7304f6112410181f9168a2c44032c0290a161082030caf300de02142d6831900e631c4530860b11e100c60118b43168200c44f584e1166a02bc16a806480632a842258a3300c200c456240618042026c177815b0c62311a018caa10c1615ac53040239612018459a80b5006206540308b350142008c5848c83030e2f6451982af059e0e5c59640318c3a2a8458480311676026c177816480632a8430e8b090136008c0ca81b5158a0564177803115e628cc01280870b6216b42e683191386107431f4031832a02840118b0901360bbc5198025010e16c42e6859d0062)))) (q (q (q (ReplayFast.packedGroup 6 0x141c2c781bd0e1a121435f42a7851a130400c81dd037e0b3c10c8437087610f421884290dfe1bdc650869f075a027c31c864f04a61c0a146c019037e0e740568716843b0eec46580a9197d06f60df801507760d4417b82ad0982120c1464019803206fc1678437085212da00cc019054e040a00cc437003206f210cc1bf002a0d4c20d8593083106fe33d81bf07e2338c0df83f1002a100c10c80f10c520efa10cc2190d1506fe10e868a837b06040c7c18f037a019a0c8c1bf0322019e03382b1057a34ec3e342bd80ce0afc1a383a50ebe0af409581290f2a03c400d8bfb0f6e1ef4176c23503750ac61a48103019e0bb415880f7057a019c1d28c8502561a5c34a87b50e56092c28e85510ebe2f3c5fd836701f6024c3de8335067202fc3df42b185620af4644806685db0af4033812b0f6e151c03382bd02560ac41d283e10ac61a5c34a87950e5603c46638bfb0f6a0cf43de8259073e19b419c833505da1efa158c2bd0252019a0f1c3a507c20ac2033c2bd03c60dac03383b906ea22cc32d841506a604943df83690f790dd6395812506d7019c0f183f1179a10541f883b908261d0c459835310560da441641e383c61f1c03381e307e204945e6883283c7302c033c2bd133e20c40788bfb0ebe1f0c0f48067118a08d438f84bd03c62c12033c06706d620c2033c6c50d8e1d8c663809704ce1654033436b933e0af2033c75f0a3222fc4768c8500ce0a3c3ac43698ebe09ac261862f068d0d9e1f28cd086bb15440904349857e0d1e39d82bd06920d1c473875f07e20d744178323082a23a41288541190a22cc1a9870f11c61adc4448b9886bb0d1c44a88e686930d1c60588e6868f34ec3e0432f827219da18ec9fb02b62b5a189c9b9142205a451f42eb85d60c52187c1af16190c0e19d80df0986192c28142f7802a0d441ce42cf84fe2f4400a42c799720382160c14f070606ea158c4a90d96027a156c28104fe0b5a153c201038107e61f283ad03f10a6658b821715f10a561d48374851f18ac13085f51705066e28984a682c30d7405c41238eaa0d1c2428d2682370d141a088008037099c00d819b14fd03be091811a81bf0cec3b3401187a6004205fc16101bd01de07780be8093012403b428d8b221c9a008c36d00210a2e2c6866684d715fc2b3425d82c6168a12bca87077a0f12129c58b0e49002e0058b08844715f400541f18252088a05fc1f1017d0926135858884571cfc095878082db121402a816c844b0ebc66d422382561e6206ec6410a3e03720fec3a518b907e60748621081907ce09587a083270d8c1f4859a8237306c08d83a10325041e1fb80f1020d053e2bf814e83af075c09841eb82ba27520ebc5870b1a1e420eac58d1029065642b819483a7008c3f940a387d2028a0e2c0ed07f5042e1f580e10216189c1e186650ac1067e38288c0832b065462b8924832b0ec40ca419b9936303a0cac257108905e630386611a0505ce0928752829f12a412e412d824a213a05ac3fd0a3a23445e340a387d61c3a043c3450ef1001e0058006805f17a40a7400b805e31b40054051832a067a005c087005e002c02881e90da606cc0db80a303ce266c633812d02d205ca051ca9f148e075c5444051810e00bc369805107e605e40e2408798de00ba032c6b106b900be0cd8087005e079c00586d303d206cc0db8167015e02a40e98882805f0fcc29181e7001604dc03284d1005e010405a86d2810f0fcc0da84050016028c24b845308e22ea45ec836906ae075434c8087054a2dd421d8549015215e436885330bda088c29341d58146002c5ec8497175211c426a8c11059e2f420d6c06b027d066e0d6819a83a713f44e941c78a461df20cfcb2f13c60ad4593416185020a0c44540a381460fca04dc99d134e067c4ca402f805e0582032c09b1576026c03289ca826f04dc55d8c23160506b62c685910f19066e3bf858b0f010146028869082c3312c3dd414788e20e4a08bc043008d02d605a8d3081371aec0b0815f13c9023e1e88baa8017074c675800a810b1d3449189208017001c00581ed03ce02140b380af035902160038117001607b40f383f30146148c0f4818708e2153c18d81d50312021405780ad06a22e6c22084570136128c0cd8039038e0f3c2ba808f0a32051c2c685911a161d920a3cc950b1623640a68ac2811f13641348069021e023c2dd85b90b9a16bc0a3807f1411071e31481c683cf079c2c68591115d079e452858b114d02160038117001607b41f980a308e2153c0ea8189010a14cc238849f027209fc22b8ca10916245c2bc88250a4d07561fb8d1083a7001c1f98c6f0145073e5e08628838f331426c41c58a46064a0e1cabf15d6075459941b5836a16342c88720836b1bf42c58700835b06b459884f1165d06b627b84fd166d05d61fb8d12814305d4050419b948e056c5264195832a2ca415b89e0832b0ac415989e4825b2ce457681d714b502160428b31025a28c20bcc61702a2054c0bc88b5084630820b3c1670d71064e2b988b502fd059e0b3815d02c626fa0bac91b02ea160c4bd417393ae27a40eb89ba82cf2a6c4f2815b158104b617a8b2a822f06fc45d40859a020bdc1798a2a804715fc2c387f08017001c0968b0502e6001c005812d00460fcc2918084810f13346504085810a288458289a902ce) (ReplayFast.packedGroup 6 0xfec595817517190fee5188aef00de064459882f51892040c2268207167d0fbe20882c687db0b9417f807f0b620374264849487b31c4c4b343cf8fce21621ccc22b0f1905fe1e883d501ee05fa1c4c9030f9e04ac488433992ce257c19c870e834701ac012839881a322640688589113a04a440c400b8346002a19bc33707e50e0e6638096866f15f446a86e68607147419b4197960a2cdc2748b3c8317065c0c542f989e614045824265992e21720f9c1f31101098e0c284d90a95097612e89c484c30e0c42541f581e22e9c05d41a788ae2e7a0b0ccf102c10696013844905f212c20d1c1a5034e068c5a041a59482069451941bb8a8212a418141b98712216a0cfc42f03e9058e06883f10212100431483d507b633ac098c1b905c20702068c8b3198e03442158135027210e425b819081a3302c1f88109050204c41b08c0d112a0fc43148103040204241ea88b317020c8c66f80af015a2f5c26b826d08020342098c361181a135c44a83f10c5209b4081820102120f546628b81080206440c28323084a10b405780ad091603461dc847d032a0344098889b10461ecc092819e82632a945a48a3513de06b4531411195ea276415a8af681a303440b140bf8efe0afc39d83a501461b8c06080f10ee206ec1e740a382621e0c05f82610e9209941f88779057e1db43c0873b01461474131854116e60d8c33782710eee32dc3bd856d0222223a130c895017f1b8c66387830eda09843bf82f3075a147434383d9017e02743c0878304c21dfc17983ad0a3a0cdc32c8397872e1de205fc687059a02fc19a83370f010986130876884cb04c41f883b908260cd408e877b0f061e042a083550eee0a7c132876887b31da43bd876d01e21dfc3c181310e320f3e5fd8778830710940c1425982560962068c0d1158e056c4f640d182d203421e2c16902ba27421e1c2050a79058e5518a7d02c627021a5cab3150a058c4e441a995022abc0b189c4833b067404d81a303522662179c73f0e5a0bcc3a083c50e66096439e83f11a1a131404486730c9e0d2c39b84a9078614121a5c7330e7e0d2c11a8d050e610d2e39f82f30e821ccc12c873d0e5a0224339861f0cde19841f8814f0e6e0c8c5fd8355069603c439a87390cc61ca2179c73305e6302c39e42f387b20afc39d82f301e20e9439f8731046a06ec1e743d985e6030613380c102050bce60586e284b304a439480f107ca1504179823517f61cc4082872f0e760e9460c825885e704a439480f117f61cbc5e386750c760f14094872901e22fcc39d8c39074a150433786611a5e2df41f2873705e632721e7cbfb0e6d0f361ea811705010f162b181d6843b19e4344812b04390f0e19a8322843b19e4344868f112a049433e419d833a026a0cbc21d032e0634581418b9436062c517419d932206744c5417d87e22e2431480f502f90efe24e8bba877b0b0c1bf43b5893a0dd21b3c10317f600b4140430f88be00cc1bf418b8316288a0bfc07b02fe2ee40be400b80160c3c51441e38b16078a10cc583043100562c58014866f16041b3419b87d2066a062c33701890af60e5844281b704e415e407781b601da1d9ca87037108be691822e83830f140e043b1879e1be2068c15d1399010602080d08757033c066801c873b033406780d0857b11c415e439b8e761ddc143877885070a0c2bd4047951630cc023439998b2270a182c30d0609021e1cb808703550e5e1a2877e810f0e5c1a089f3010d0e5e4ac89f306831dfc1a0877a871334644ac438383e221521c0c52317590ac61c08b630c95083622f8bba830f19c42f8820c8037061c00d4257830e095a033c2b100cd0df63ad806681df061c077437b830e22da1bbc1870e3d08be117806686eb061c31e436f8bc2019a1b5c1870d910da60c383bc86bb061c30a417f830e05fa1a4c187185101ee0c3807a868f061c641433d830e326a197c187104d0c060c38b6485ef12cc03341b7836e019a0d8c1b100cd06ce0d9806682f705ec03341e9830e07a20bec18702f9060e0c381828303061c0c041c18382019a167c4b500cd06e60dc806682ef05dc033420d84960832030c5d700c10b1e1118b40857b127c13f400d801a0d72158c00d065d0276006809c81cf003407340bb801a02ea156c00d100508be006822e854f00342924095801a02520fac00d03e9030600680c081ff003407f4121801a048204bc00d012d0a360068528850700345f140c3801a030a140c00d16fd09fe006843e803b003400e427196fa0b1a127c56f0c1106be647881a835733643bf416582ca2a8450881af156905960d58165168106ae0d581a9148108765708a1b03462bb210cc1e1049e17ec04441bf8a9a34a20dec139026a0c0454380668247108c60940d1801a04e4301401987de0d2c191401581a2094a006c437087610f421884290432328415f8123001a00540df82cf0e1e1c241d581bc802b00640df801504fe0a0c1408351119602a43684123801a08642a9400d854e0a34260801903ba06fc167821904fe10dc214836f001a048c385871106860a1c25b8723095214145aa864d0b2a05e42b78271168d048e1b7800d051a13040df801903ba0b3c1f0821d0e0e048c35e421d874a06f2006c019037e0b3c00a800d050608720dec2a7051a130400c81dd013e0d1431c864f04a6)) (q (ReplayFast.packedGroup 6 0x1374312409f86aa0032048c2e900ef1484006401b84a613041c0400d8122003406880c10f3a003467380fa801b006c00680770fb2027c0b18144813f00343b9401b803601dc0488c0b0142034408c401b80ee0034048801b112a0392006c09f022601dc006812b0e69027e00680d10e95003604f80d1001a046403b400d80ee003444a80a102561a82006c077001a22540a2400d801a044e44a80a0801b003469b80770fea1fe43fe83a505d9034603b8129013f024460580a08123024403b87ff024a0244068809f01410346048811300ed027e44a886e812f12a40044091813e024407b8b890142027c04880f701a201dc082812b0252096435087f90f3a2fec6638097074a1fd411e87d5068a0c0a07dc14500ed034603b80fb0292028204fc58700ed024604f83f10646052c0ab83b9023a034409780910e9504be03b8d1f025d034603b87d90fea08d43ae80d106a61cd208ec3b9116604741798077025f04940974157912a027a0a5c09f01f701dc3fe8125112a21b204fc09f00ee03ec11a80e481f701dc050812902561ff4072879d048a0b0469b87f4813f02840a480768123049403bc951012221640788109012221641fb8949029601e405083f503fa027c31c864f0c6a19845be86070c662f2431b84a9129a0d8c69683e507f21bcc37786f10eee154448e8383047a2e0c4a98523018223f44988545095e078c0cd81030a22031c1d5807706e601a407d809301fa0a241ca839f02de0fb4068860f098215bc2818483078502460a5810f0121052e1f8889510b2052c4a4815701a2302c1dc895317ce15f44a8826b129a0714314893082af1ddc1a9865c829722cc3bb414982561ff20a2c12b01431fec4bc8145124e242c050897b051e22a20a3cbc701b2061a0a2c145127e253c3fd80c1024a21aa0a2c94f028a34844354145929e249c11f8979046a088c69b8973121604fe11a8a8303c22f4a097c74b01a204644358c0b116621bc433875d046a339c426411982561e72089c12b0ffd039649f812b0fb10346068897701ca225443440e5929604943fb40d1929604ac3fb40ab81ee33a2054c897113e08d444c4091879e253a046c5b100fd02162a8809080f301641f98223015215642ab833700f202142be81b50912121c1568c6f04ee14ec2c5808d196a05342868ada811b31bc134814d1a6e0232054c57d036a01e40428489090e0ab41118277066e25ac1158c950aa2099c0a48cc703ea040c048c0930755023638d8ada810b088c13b8079036a079c046858b1926254411587f1001a015469b855107b20214369899b0312316c663814b050e018c4e7408d844609dc4b585570ab61fbc0f3894f00aa0ebc03c853b010a036444883d919722dec14a4079844615f40e3838d03ce09dc03c894f12d612142ab87ef129e01544fc8cc70cd6053456a4079844609dc04281e70b16324c20589510456121436982cd1a6e334c0a58c6d0f2d0196199806480b30814081404f876218a201ec20d09a2126424d81990d060f7201dc07906d100be15583a3009e120200fc56f0b29002667581c103da00ec4f3800914ba00bc59b8a3119d62a74035813f03d2007a01dc01f015e2cc401d8ceb0322002452e8a3100d6016456180ab167a00f42a78bbd011a105c163403d803e002452e8a3100d600ec0578b3100b22b0c0558b3d007a135c054808d803e00ec0048a5d0ade07a459081d901a100f623c8361065900ee0178b3719d62a7400f816902ba279c56180af007500be0468423005e054c561402f805e279c0468455167e33ac54e815b01ca002452e8a3119d62a74012808d0882115c595802f13ce056c01e8b310baa314c59e812306a614dc163403d85660bd461f8bfc805f00f40178b3c807b002452e801f18ca2b0c01e80af1662023422b878b165611045188ceb153a00940c88123025e0c6c04881d91642093c054409185ea01ac04885bb0c0a2dc4605890c805f007c057802f1661023600f8ceb032202344f380af1662044c59e802f89d600ba089c139093e11c45cd80db033e0522046c00914ba266c561803d19d62a74518806b02b6044c59e81db18a617642d485bd0aca02340928898822733ac54e899b1586056c0c88a31001229740978b9b18160abc1638bfd0a62169459f80e58b960512055c03d03b6195a02cc01f015e266c01dc3870a29007e00f8b3d160a13b40cb802f8a6e2d0200fc01f1586063c23d86c118d233c200fc1c1001202c400f8009034202da00fcb37160a002452e86a70bb216f40e5803d146201ac15e808d0636044c59084d70ade13fc5a0400980b22c140ab80ab13ce063c004801f0726051c35a833d064e1b042348b3716422b0c0b5827300760724017401f82ae02ac4f38a31003e01640e08b05167a065c4cd8ac301ca057c01d81cd08fd00260ab8059031e2c145a080091682051c08c41579662016417c8b370a6e02a202cc0ad00b202a620c82c680b3016454e8a31015a2cc405489e70a6e2cdc0f482b702d21b7c0ab85ce80b301640d8832f084a0ef202cc191015a2cc405489e700b20abc15982b716562cdc324853707dd01665188aef00de064405489e7003e02b4598817507f62cac16d82f513362b0c072803b0cd201621fdc0ad032200dc2328361053a0c5419040e581ca080453841758322) (ReplayFast.packedGroup 6 0x174c5be863706e60ce4206408791aa002c16683a1007e14dc2b940438fde010c3f8407d8a6e120201fc0070002002c078811f059a0e841ca81031a6e15bc0918435007e30dc0c880db078500fe0058103026a00cc0fa80ef0361001e0788b890016047c1b082cd073e0ccc2b7832d02120fd401f8d370002001c0ee84c1066a040c0068267074203541ca80c707be01e41e1848300fa141c326865316fa18ec2e28755010e089404ac813046a1f82043c8ab01c222b203ec5070c9a194c5be863b0eaa25640708966801734dc03e800b0126040c2a8808700c7018c0c84087820615441ce407d8016024c081855100d1002e0788b890b2a01e408188d506c2154469b80f904923234043803300fa0e2c0f4800a810f03c446a8249191a03e45c48595020601e41b085511a6e021c067807c810f0e2c0b24071811a08dc11c8071010b212c093893880e3023411c807080eb03dc1184069826a0eaa031c3ab085610e425b405f84c207c4679404f86c20c42024c0ad002d011e006835b002d00460f48010808b0b74006403b86be007605a80868023004400e800916de233401d8011001200745b78377025612b201dc01102fa063a00ec0110382005c00e80b906ae0c8200ec011014a0702008c03b076602e400e8c99003a003401d80110316011402382b50091007605c801d002d004605c8017002200761ab838a802302e401d83b30d06066400b81bd07160dd41bd830d06b20d345ca80070a5614d400880b100ea2ec4161801c809326d40c689d6808f28ac0c68ae880770ed401d805108ba0efa01dc4d1002e011c024838b013626342ca803b0a9a03dc182404986b20e2a023c3b5093a005c003835b06b2003425d8c2508ba187450684ff008b276c0518b0280871ea43f587e901ca1f2a020cc91005b003c3c9881e801f04a43d74001820608040e083b3093a013c0078181017a01e408182010766012401680cd008206f4027800f01760814069820b017a0004371804f0092040c016820b017a06f402e85950a4614e402383cd0d01000602281c100be018c0008a331422010c50a406394a2292c530804382b209d464840018086011400b805d00c62a140348ba10002009c17788c9155101a64d085b10b3a1a9c559853b08e5018e63b8441089e114414d8b5680bf295c5148a9718f22c3a027c3610092040c01680cd04020ecc020806300be232c05b81c1093a06f41b3838b19be135403e80bd00f20a0408483cb05aa0b14169820b009e0b341d1826904aa14b45a58b0b09d22d42027c3610092040c01680cd04020ecc020806300be232c05b81c1093a06f41d583670716337c26a815500fa01b422082d5066a01a406986a500a602f406380d50286043c2c4823d009e021404a8a211426281c511815d015102566438a8f148a29e4013810c810b0a4464382ba809f01e4150804f03be02143d487b10f5604fc3d34085825607e4453404f854201e41c483a5187218dc2e980e90f4a07943e54049809202c40de8103010a005a026c0cd019e025400b4049809202c405e81bd0206033406780950dc50126058810300920804064837c809318a41fb83cb079203dc05e86e30162235408181fb009e073c1ce8049009a17441d1822d0a720eec0b08572811b023464a404f82060ecc0ff804e81930d240c7830f076502e605c801681831c542ca40b18162005a05fca4314de068c55b40bd971202f40b18016817b03dc07a810304ae0b0c187837f0306063a05ac409025606e2051c2b515fd02360f98125011a204a04ec3d302fd014616d80510019023609481f2810f1e7c09487e880e31fc411b87d6807f0d845ed40178292005c01f82f3024a021c3a38071046a05cc10c8744810f005c67386e280e30bcc01f80170256302c3a7406d838233841d9403f8146302c3bf8017028a1d2200dc28905e201fc0368192802f0524097803f112a02f41c78397007e22543bf812f02920afc39d8079187218e432786350cc2181c31b82f301b202f400b80cb01920d8c1d683e507f202fc342821d0ef212a400d87710a8a08dc0cd81e30a220dc417e82fb00e20b9c06e808c8037028c44a877f04ce006c0898756802f331c05185230d0e225405a8087072e0d040d580ff013a005c19483bb06da039a05ac2bf0e7622543bf82f300f20f9405f80f1187218d45be82950aba02d205ec2bf0e76031c34388950efe0bcc1f28079019e033404e8c390c6a2df414a80bf0aba036407880b58efe1cec03c8c390c72193c1f280d1050a0bcc0fc805317f61da41cd83bb14ee120c28481df0ead02761cb8341013a03fa01fc03f181605240978157016a1dd411a8223047e1dac09f8d370f0d02d6060803f82ae075c09780f10292057c44a8bf301e21cec12582f3028e0ea41b180b5178e19c42f880d9041e11bc01f83e90d1a2f1c339864f0cde19842a083fd043a2fec3c3814f09522a0c13a8ca30abe09c413e85110bde16fc09982e7017a064a0afc8950f1d04be3b6812f02af04ac179414985e61e0409281490731052e152800c829322543a84145824e0bca097c8950edd031625580c4823b0edc0064119866a0d0c03b411383be31fa07fc34116ea06aa07dcaab16bd03960ef84c7002a0ac4129407d803a03fc0bb807c81a30e9436140c584720022050c0c50c46))) (q (q (ReplayFast.packedGroup 6 0x2e00680c907ee18a400580110043020400040118032001c0278010801700045fd80f5001a000c5b783f70c52337446a80070042032403c80bd0092020401e802b00161654056402b80f204ec38e8064801700340018b6f01022fec07a83f70c52337400c80070042024c015842f0156095413480350222085c005402b801a02f400383f70c52000c5b782f7059e1a64134802a806b036458f4021806a0084000803d801a000c0db8b6e8043001c00680350006032403c8093007a02046828bfb11aa2dbc22981b31336035412a806901d2008201ec3f7006a2fec1ea83d307b603dc0984035801a03240f480350766010c2ca840507ee02740ce835d038100d61a3801108b207a400680c901260fdc0038035007a03dc038404f846e08cc64a403587ee063c03d809d062e020c0484013860200da006c3f71a260fdc0278307001a000408181e90069003600083f7012e2fec1b0808f0622125c22e809506d601f4006801700be017438e8366801b00dc07a80f307aa1b5c003802900260a04053843302960dbc006852301c6069a04bc3f7012e0ba45f4831108ba03e204bc097024603e204bc3f7009d02465f980ae80b705dc00c4041855202641964035800619fc22e800700b601041fb8cc517f634141ea83d301e2024401a8017014e01f4009c013054e2ec201ac8d507ee19fc1708035000e01e402e80c300cb0194034c2690181019604f801880b70fdc0818361019901061fb82f705d500e6082801880570a341414021946e2d444f88acb154e089c57c400f846a025a001c02b008e000c015809302060afc23a842302a5000e01580a3006e01e404d804100ca03bc0498103020200040248007010e324415f84750882048c05f84e5001e050403485cf00b600845c58003007201fc50140418056040c04980d30056026c01b80a3008200040248093020600d400381910b2a148c07e829d088200ec04684a901ce0f140d44041800e0102007c007001e039c5078a491502076c12e400f801e207207eccc50c5209a413140ef8056040c04980d2815b09b40ca80ee805700dc0818035005606440568cc50c52061421280f8815b0c241fa80ac81f3040c078c035057e02ba015c45d005503be5538a3714ca2d2c0d689f081d303dc078826881cf28f45578c7714d103861d88018806f0c8401b846500020afc5fd81b7015e024c047409f84d2027a069c0d3199d03664ef82b51635027e10f809f053208541098ae680570c2c01540d588e2015a068cce5003102961f8811d0825027e1148018810b052c04380a48033021400c406387e2018a00cc0d101aa036400c405f85d202ca00cc0e101ce03843f180190fb6302c3f287c9054619cc30f8c0701b61f7200cc7d701aa006402f809f01c1017e3eb805f01a204a4003879880bf1f7414f833f01de017c3f284c30fae161c1fb80e90fc61614339861f063e0b8c064831081df1f7414282bf0fbe038404f805f0fca130c3eb8587067e0e9c14f87e301de034407485850ce22fb415c84850f4d03be19f805f0fca1f5c2c38129016e041c3cc405f800e1f5c605805e81d31f5c12880e7912a1e62070c0d50fad021604282bf000e0fc41dc80db082603843ef812510a5038602380c9000e214408180c7014204b43ed40dd87e20ee4209804900010366003812710950216003884b057e24dc3eb808501b224d41f88c0b0772104c230893b0192011c3178932810b021406dc3f1077202ec20940858fae001c04240d9824e034206ac00700bd02a60a580a881a3001c02f8938819f052c19840cd819212fc2098315062204741678035015d032e0068cbd014902ce0a5832c802f02cc00b40938126005a043c087002d017602e801681930d6400b40bd869a005a05dc353002d026604c8016800f001c00b403f807e04f205cc241027d02de1f080d0816b15fc0dd40af855e0a6a056c2af052d003616f800c81530b5c00640a585b20032051c2c90019026e165800c812b0a4c006409386ae0032043c3510019017602e800c80fb0eec0064069937231dc4de405b8042016c189816918ee29aa032c34b063a05a40f54063801a2e0400b404380f2187201fc03f0a6e2ab201fc15b0a6e2b42019c34f0019002e58989dd056a2c52003c1030aa2001c0498069000e040c2a8839d0aa234dc003809300c6040a003c00103d200040818007026a00cc0d881f4800f002c07881090206154469b800701fa018a005c0f11712235400582cd074200fc2b98001073e0e5408183610aa234dc2988101008602cc16b8a8a808702bc032400781e22e24081810907ea002c166839f0742047c1338007000215440a8803f11aa15cc03e81b30272035406383df1a6e0eac0bd808703f6149c13f8467050a010c04d8095015e028c05282350012059c25488aa814b228447d88491285028e45789131092260a04ac0b30a2a014c051809507522dec1b940a3930e08d44a2409b800e03c408180c702120fd41ef8b891a6e026c095811a813701e409580d110221c3c1c487ad01ca202a021c03f0aa20544003800101e20b3406a8103018e04241fa83df171201e469b804301360cd405780a3138e228c06888a4814701e405180d10712131c4af40a392c2131c482409b80f202cc029809b12d625840a688d90949026e1d680e90b82) (ReplayFast.packedGroup 6 0x2ec408b802f002e019c001846680232034092887a800b004400e800b046a01742c680750952040c009802b00b2080400081b314822dac55a8b19004a113c359850b190e172400285de802700cc02f4011803a002c2c68235000e01d4254826f048e2d3c06280c1007a019451b844108be2a9c0748c8700de2be2005c0130016001c0088c0b01b6018c43287f312ca035c0fb8908802300444528011000e06ba008c0790052007415f8001068a0f8c1fc800703ba004c64984a90a8a25bc00887cb0fda1e6c0728363074a30e40768265002a18cc1e3808701b1004600e800103ba0f8c0038c93095225bc009800b075a00542608011024e219441c871501ca0f5c00d4029803a001c43080790002077415f896712d612a448280410fde25840818cc706c2031c01f807d010e052c0598029019500fe00e8055106d00e629180c28027000401f80430096032400c81ef01a208f40098c0b120a077402289611242053445287ef041217cc2ed816d00fa021c0718038809700740ee803f0026302c4b584a900f2053445287ef00960d0c242816d0a12177432a404b807e302c009890503ba01144b08087009a31bc0a8804b019d013600e8013007e302c48281dd008a25840438921000e218412f814d12d612a403c8add159215bc1b08076808b0074009803f181625ac25480790082001c4304041803a022c1f3403f8026002c073896c8027017c00980d5000206cc019c09b0205006e03f826480270074009803300fa102403c83450206031c05b8285003600e61b08087010a02cc01480008037007401c8013081201e41a28c390c6a2df41d28103018e0b4405b86070c66186400383e307f200fc2548009047615542fb8b8b00360bfc17282648037006c00e403f803a218c4838c0712c500e60f480008067004c00e83e3081201e43aa82710c69004e01c80f1000e0132005c01d000e00ec009800b008a1e6c01980db0fd60714069403380a6001c00580450ac600ec3f780330b2a01ac01f804080a700740058343068a018c3f7404580161fc2009c013000e039c01fc01d00f2002c3f887cb0fde1e6c6608bcb0545004e00980630067007400587f10fde1a743f54013810e00cc00e840300fa158c03c8595008a0d144d8847d00d602144fa8041002600fc45340458fde002e003800b007715f4039400b8016018c005803b011a0074022885d0d3a2182022c01d0952158c2ca8053066a01a4035804480d3049c4b04045803a15041f584a900fa0b9405a80df0906184432f82fb0abe0a1428783910089014e00e85630b2a049c4b0833b09862d6c5ae80c518a1002e00e803b0ac60d0c02980830b2a002c64a89f500d2049c02a88a48107007401d808310c6258c321861f0ce615a40734083803a0ebc1f5854100d2040c06b80c70106023c15f895e811f00741fe82e50c860f0430d83850b3603ac5c44083803a150413880a10cde0242029c03b00a6020c64a405380a601a404982bf011d024e00e8541075e0a1c138860d0cde3474048cbc3123d023e00e895f0d3a259c041c0210cb901a600e885d0d3a130c430862f04d6217a01dc03b0ac6036c00e88630b2a21841a283ad182e18d4035804104e2013615f885e8083007403e8087010a038c55e403b8ac600ec019814b024e01f404386fd06c2040c000832b008202cc3048121005202f4042403b803a158c1a180db0b2a01ac093808d095200ec06a804c8077007404684a90686158c2ca806b007601364fe8055192100ee00e86fd0686158c2ca806b018a00ec2b181b7192224141b78055098a27fa01dc103009a02c2019c033014900760478007003a020c0928095003b00ec04780e7046a0074605865d000e01a405d8023024a02b404e84c309ae2c8a00ec08f003a02ac60580970132024c12880e701b608d406e809f0122008c0458a588133007444a80aa803b001c00e408f813200ec073803b01e6001c05180d70cba02ec05381f7011d00ee003803a81e7001c031803a81e3049c3f640b9817203be07780070da903be003832510790386254817881a709ac3f64081826e02040b3409b83f6038203fc08700ed01ce3d1807880d700840398b5b01a601ac0e08203006e03ec2ff809a80d72d6c51d80290206299c035807f036215ac556407f96b628ec57d8191092200dc1038b5301f60692039c0211476035400081b3036e00a457d8aad14ce01bc012807f0b6216b42e683190d6601cc5af8b5d08b602fa074c0d503660002073c3f100bd038e22e8365017e01da06cc4c105c601da034c24500d202b2005c00b0435032e00580ca803b002c00e403b801600ea036c00b00d90356005838a80d3002c03440d380162332066c00b175103260058cec818b002c66f40c38016332a060c00b084d02fe0058c36817b002c23a40af801612da056c00b10f102ae0058804814f002c4aa40a38016216a04fc00b1001027600588708137002c4ad409980161fa204bc00b1011025600588068127002c3cf409180161f32047c00b11fd020e005887680eb002c1c580c4803301d400c407b84220952038c1bf0031019e033801880d308441214065845e006202fc629003101764698018809f32d400c404997820062021c54d003100f607b80188057088400c4023842209b2008c21104d100360e9802303a9)) (q (ReplayFast.packedGroup 4 0x14062800100ae011a002c00b000a08d4004c0e70001001600580af093a01d4599800503ca002401b899b002500260ee806c800b002c00e80af093a2bac241848d0b1a01d41f584a916020a2c28481b7133605c43268a99157e179c33080e10ac209ec22885430b3d0006005801d0b1a01d425480010012001400a80170906114c06680bf091a127424d801100322c04145850915d606dc0b8864d1532178c01880e0803300741a2833b0232243a008c01d001612a40008009002e033424d849d08a602fc002800700320d1419d8119002100664cd81c2802f002c00e8015000a12a40008009018a163403a801700322cd458081b3003601446348aeb03862afc00f81d11639006e00e800b0002001400c84a9001200542c68b350b2a0a1422e80e1007217f411e827880330074005800509520004004800706860d1419d801901c6004200cc01d00160d0c03e833b068a001400380a90021005e077800a802b002c0f080ee80272ccc5758b27145a2afc037802700c21912002c01d095200040048005015e1274005801d0206163405c809b00bd001600e800b09520004004845308be03140038153010200b2000c00b000a08d4005807500be0f2c081859500e2010c2918c7b00b214dc29c825b0402013c00080190092016c064801f0756) (q (ReplayFast.packedGroup 3 0x440a40138002203a008c0010fa5002e126800a801f000443e4005800220fa001c88500030004605800100c60074005800503c216342548343000602242628be4800700740058343000a078400080030516039a001c00b000a00040038483090a208c1f8824d0005001600e8001000a0d0c0314009824a002a002c01d001600140078008800b03140008005092e302c26940058002001422d845d06f200740058001000e163425480e70206018c11a80c70216004a002c001000e001400883d101ce01ec605800280271f3c092883a8007002c03a800101ce08d403180070646008c0018021006900465c48000800b) (ReplayFast.packedGroup 2 0x2001c00880090009000600380010016000c06d800e8007002c01d801b002e000a005c01b002e002400580db0026198c263808b1816187c00681150029000e00c829f098e0c7c30f8c0b0ce6000c5f580e68037001c03180018002023200cc2e50039005e1a1801c802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17693 : (runProg 6 (evenMask 217) (s17693,get4 s17693 0) p17693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h87 h90 h92 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u90 Z1443 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1452 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1454 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1455 90) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5029 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z6889 u70 70),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3620⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5305 u126 126),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7407,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2626,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨(R u109 Z664 109),(R (R Z5544 u87 87) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1969,(R Z7654 u94 94),Z1969,Z1969⟩,(R u56 Z2859 56),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R Z1091 u87 87),(R Z5830 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2212 43),Z3267,(R (R (R Z4866 u8 8) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5206 u84 84) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1503,(R (R Z6973 u70 70) u94 94),Z1503,Z1503⟩,(R u49 Z2505 49),Z3686⟩,⟨⟨(R Z349 u87 87),(R Z5368 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u43 Z1804 43),(R Z7460 u94 94),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2725 113),(R Z4086 u76 76)⟩,⟨⟨(R Z775 u80 80),(R (R Z5667 u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z2020,(R Z7772 u94 94),Z2020,Z2020⟩,(R u124 (R u107 Z3028 107) 124),(R Z4702 u126 126)⟩,⟨⟨Z1108,Z6346,Z1108,Z1108⟩,(R u107 Z2240 107),Z3337,(R (R Z4935 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5234 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1574,(R Z7033 u70 70),Z1574,Z1574⟩,Z2522,Z3769⟩,⟨⟨(R u65 Z434 65),(R (R Z5452 u91 91) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1866,(R Z7534 u94 94),Z1866,Z1866⟩,Z2787,(R Z4330 u96 96)⟩,⟨⟨(R Z905 u26 26),Z5731,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u56 Z2057 56),(R Z7793 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3108 45),(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z6785,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u45 Z2307 45),Z3433,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5272 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1590,(R Z7144 u94 94),Z1590,Z1590⟩,(R u113 Z2556 113),Z3874⟩,⟨⟨(R u107 Z556 107),(R Z5486 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1889,Z7573,Z1889,Z1889⟩,(R u56 Z2843 56),(R Z4516 u96 96)⟩,⟨⟨Z996,(R Z5769 u96 96),Z996,Z996⟩,⟨(R Z2101 u120 120),Z7844,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3182,(R Z4806 u8 8)⟩,⟨⟨(R u56 Z1210 56),(R Z6849 u94 94),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u45 Z2330 45),Z3519,(R Z5007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5035 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1381 u28 28),(R (R Z6937 u70 70) u94 94),(R Z1381 u28 28),(R Z1381 u28 28)⟩,Z2435,Z3649⟩,⟨⟨Z300,(R (R Z5317 u84 84) u96 96),Z300,Z300⟩,⟨Z1749,(R Z7414 u94 94),Z1749,Z1749⟩,(R u124 Z2668 124),(R (R Z4011 u8 8) u96 96)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R Z5550 u87 87) u96 96),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1980,(R Z7659 u94 94),Z1980,Z1980⟩,(R u56 Z2866 56),Z4600⟩,⟨⟨Z1096,(R Z5868 u126 126),Z1096,Z1096⟩,(R u43 Z2223 43),Z3274,(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5213,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1513 u94 94),(R Z6981 u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2509 113),Z3712⟩,⟨⟨Z385,(R Z5385 u84 84),Z385,Z385⟩,⟨(R u107 Z1828 107),Z7473,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2748 56),(R Z4104 u76 76)⟩,⟨⟨(R u16 Z787 16),(R Z5682 u91 91),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z2041,(R Z7777 u94 94),Z2041,Z2041⟩,(R u107 Z3042 107),(R (R Z4734 u8 8) u76 76)⟩,⟨⟨Z1112,(R Z6460 u94 94),Z1112,Z1112⟩,(R u43 Z2246 43),Z3357,(R (R (R Z4942 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5257 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1578,Z7078,Z1578,Z1578⟩,(R u49 Z2528 49),Z3816⟩,⟨⟨Z463,(R Z5464 u96 96),Z463,Z463⟩,⟨Z1875,Z7542,Z1875,Z1875⟩,Z2803,(R (R Z4376 u87 87) u91 91)⟩,⟨⟨(R Z932 u84 84),(R Z5753 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2076,Z7809,Z2076,Z2076⟩,(R u109 Z3143 109),(R (R Z4774 u8 8) u96 96)⟩,⟨⟨Z1153,Z6792,Z1153,Z1153⟩,(R u109 Z2313 109),Z3488,(R (R Z4968 u76 76) u87 87)⟩⟩,⟨⟨⟨Z194,Z5278,Z194,Z194⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),Z7163,(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,Z2575,Z3879⟩,⟨⟨(R Z589 u28 28),Z5498,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u109 Z1918 109),(R Z7598 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2847 56),Z4536⟩,⟨⟨Z1005,(R (R Z5777 u96 96) u126 126),Z1005,Z1005⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3235,(R (R (R Z4816 u8 8) u87 87) u96 96)⟩,⟨⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R Z6853 u94 94),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,(R u45 Z2335 45),Z3545,(R (R Z5013 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5045 u76 76) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1466,(R Z6945 u70 70),Z1466,Z1466⟩,Z2482,Z3671⟩,⟨⟨(R Z323 u8 8),(R Z5322 u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1756,Z7429,Z1756,Z1756⟩,(R u49 Z2688 49),(R Z4032 u8 8)⟩,⟨⟨(R u16 Z726 16),(R Z5572 u87 87),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1991 u70 70),(R Z7704 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2952,Z4632⟩,⟨⟨Z1100,(R Z6054 u70 70),Z1100,Z1100⟩,(R u107 Z2228 107),(R u56 Z3284 56),(R (R Z4903 u8 8) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5217,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1517 u94 94),(R (R Z7005 u70 70) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z5420 u87 87),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1849,Z7480,Z1849,Z1849⟩,Z2759,(R Z4214 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2047,(R Z7783 u94 94),Z2047,Z2047⟩,(R u124 Z3089 124),(R (R Z4740 u8 8) u76 76)⟩,⟨⟨Z1122,Z6670,Z1122,Z1122⟩,(R u107 Z2269 107),Z3375,(R (R (R Z4950 u76 76) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5261,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1582,Z7094,Z1582,Z1582⟩,(R u49 Z2532 49),Z3830⟩,⟨⟨(R u78 Z503 78),(R Z5468 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1880,Z7556,Z1880,Z1880⟩,(R Z2834 u120 120),(R Z4404 u87 87)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5759 u96 96) u126 126),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2082,Z7816,Z2082,Z2082⟩,(R u109 Z3151 109),(R (R Z4782 u8 8) u126 126)⟩,⟨⟨Z1159,Z6802,Z1159,Z1159⟩,(R u109 Z2317 109),Z3496,(R (R Z4974 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5285,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u16 Z1628 16),(R Z7261 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5521 u87 87) u91 91),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1950,(R Z7602 u94 94),Z1950,Z1950⟩,(R u56 Z2851 56),(R Z4554 u96 96)⟩,⟨⟨Z1064,Z5789,Z1064,Z1064⟩,Z2175,Z3252,(R (R Z4849 u8 8) u96 96)⟩,⟨⟨Z1266,Z6862,Z1266,Z1266⟩,(R u109 (R u78 Z2359 78) 109),Z3575,(R (R (R Z5019 u76 76) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5194 u84 84) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1472,(R (R Z6962 u70 70) u94 94),Z1472,Z1472⟩,(R Z2486 u80 80),Z3680⟩,⟨⟨Z333,(R (R (R Z5330 u84 84) u87 87) u96 96),Z333,Z333⟩,⟨Z1780,(R Z7455 u94 94),Z1780,Z1780⟩,(R u113 Z2712 113),(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z767,(R Z5658 u91 91),Z767,Z767⟩,⟨(R Z1995 u70 70),Z7729,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u124 (R u90 Z2988 90) 124),Z4656⟩,⟨⟨Z1104,Z6302,Z1104,Z1104⟩,(R u107 Z2234 107),Z3318,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5225 u87 87) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1534,(R Z7021 u70 70),Z1534,Z1534⟩,(R u113 Z2517 113),Z3761⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z5429 u87 87) u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1858,(R Z7492 u94 94),Z1858,Z1858⟩,(R (R Z2782 u120 120) u126 126),(R Z4248 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5712 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2051,(R Z7788 u94 94),Z2051,Z2051⟩,(R u124 (R u92 Z3097 92) 124),(R (R Z4744 u8 8) u76 76)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z6730 u70 70),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R u124 (R u107 Z2274 107) 124),Z3384,(R (R Z4956 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5268 u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1586,(R Z7137 u94 94),Z1586,Z1586⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R u43 Z522 43),Z5474,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1885,Z7561,Z1885,Z1885⟩,(R (R Z2838 u87 87) u120 120),(R Z4484 u91 91)⟩,⟨⟨Z990,(R Z5763 u96 96),Z990,Z990⟩,⟨Z2090,Z7837,Z2090,Z2090⟩,Z3173,(R (R Z4799 u8 8) u87 87)⟩,⟨⟨Z1165,Z6810,Z1165,Z1165⟩,(R u109 Z2326 109),Z3505,(R Z5003 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5291,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1647 u28 28),Z7399,(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u113 Z2613 113),(R (R Z3975 u8 8) u76 76)⟩,⟨⟨(R u109 Z657 109),(R (R Z5532 u87 87) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1962,Z7611,Z1962,Z1962⟩,(R u56 Z2855 56),(R Z4564 u96 96)⟩,⟨⟨Z1077,(R Z5809 u126 126),Z1077,Z1077⟩,Z2202,Z3262,(R (R Z4860 u8 8) u96 96)⟩,⟨⟨(R u92 (R u90 Z1335 90) 92),Z6876,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3613,(R Z5023 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5030 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z6900 u70 70),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3632⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z5306,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7408,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2628,(R Z4008 u8 8)⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z5545 u87 87) u96 96),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1970,(R Z7655 u94 94),Z1970,Z1970⟩,(R u56 Z2861 56),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z1093,(R Z5845 u126 126),Z1093,Z1093⟩,(R u43 Z2213 43),Z3268,(R (R Z4867 u8 8) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5207 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1504,(R Z6977 u70 70),Z1504,Z1504⟩,(R u113 Z2506 113),Z3707⟩,⟨⟨(R Z350 u87 87),(R (R Z5376 u84 84) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1807,Z7463,Z1807,Z1807⟩,(R u113 Z2726 113),(R Z4092 u76 76)⟩,⟨⟨Z776,(R (R (R Z5670 u91 91) u96 96) u126 126),Z776,Z776⟩,⟨Z2021,(R Z7773 u94 94),Z2021,Z2021⟩,(R u124 (R u107 Z3031 107) 124),(R Z4704 u126 126)⟩,⟨⟨Z1109,Z6404,Z1109,Z1109⟩,(R u107 Z2241 107),Z3351,(R (R Z4937 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5247 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1575,(R Z7035 u70 70),Z1575,Z1575⟩,(R u49 Z2523 49),Z3773⟩,⟨⟨(R u65 Z440 65),Z5455,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1869,(R Z7535 u94 94),Z1869,Z1869⟩,(R u56 Z2795 56),(R Z4332 u96 96)⟩,⟨⟨Z906,Z5733,Z906,Z906⟩,⟨(R u56 Z2061 56),(R Z7795 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u45 Z3111 45),(R Z4769 u8 8)⟩,⟨⟨Z1149,Z6786,Z1149,Z1149⟩,(R u45 Z2309 45),Z3434,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5275 u96 96) u126 126),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1591,Z7149,Z1591,Z1591⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5488,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1890,Z7574,Z1890,Z1890⟩,(R u56 Z2844 56),Z4520⟩,⟨⟨Z999,(R (R Z5772 u96 96) u126 126),Z999,Z999⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7846,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3211,(R Z4808 u8 8)⟩,⟨⟨(R u56 Z1216 56),(R Z6850 u94 94),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u45 Z2331 45),Z3521,(R (R Z5010 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5036 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1382 u28 28),(R Z6939 u70 70),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u16 Z2455 16),Z3652⟩,⟨⟨Z320,(R Z5318 u84 84),Z320,Z320⟩,⟨Z1753,Z7419,Z1753,Z1753⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4012 u8 8) u96 96)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z5554 u87 87),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1981,Z7666,Z1981,Z1981⟩,(R u49 Z2902 49),Z4604⟩,⟨⟨Z1097,(R Z6042 u70 70),Z1097,Z1097⟩,(R u43 Z2224 43),(R u56 Z3278 56),(R Z4889 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1514 u94 94),(R (R Z7002 u70 70) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2510 113),Z3719⟩,⟨⟨Z386,(R Z5392 u84 84),Z386,Z386⟩,⟨(R u107 Z1830 107),Z7474,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2749 56),(R (R Z4116 u76 76) u126 126)⟩,⟨⟨(R u16 Z796 16),(R Z5693 u91 91),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z2043,(R Z7778 u94 94),Z2043,Z2043⟩,(R u124 Z3083 124),(R (R Z4736 u8 8) u76 76)⟩,⟨⟨Z1113,(R Z6597 u94 94),Z1113,Z1113⟩,(R u43 Z2247 43),Z3359,(R (R Z4944 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5258 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1579,Z7081,Z1579,Z1579⟩,(R u49 Z2529 49),Z3826⟩,⟨⟨Z474,(R Z5465 u96 96),Z474,Z474⟩,⟨Z1876,Z7545,Z1876,Z1876⟩,Z2807,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z941,(R Z5754 u96 96),Z941,Z941⟩,⟨Z2077,Z7811,Z2077,Z2077⟩,(R u109 Z3145 109),(R Z4775 u8 8)⟩,⟨⟨Z1154,(R Z6797 u94 94),Z1154,Z1154⟩,(R u109 Z2314 109),Z3489,(R (R (R Z4969 u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u96 96),Z7166,(R (R (R Z1620 u87 87) u91 91) u96 96),(R (R (R Z1620 u87 87) u91 91) u96 96)⟩,(R u49 Z2579 49),Z3880⟩,⟨⟨Z618,(R Z5501 u126 126),Z618,Z618⟩,⟨(R u109 Z1924 109),(R Z7599 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2848 56),(R Z4548 u126 126)⟩,⟨⟨Z1008,(R (R Z5781 u96 96) u126 126),Z1008,Z1008⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7851,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3236,(R (R Z4821 u8 8) u87 87)⟩,⟨⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z6855 u94 94),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,(R u45 Z2337 45),Z3550,(R (R Z5014 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5049 u76 76) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1467,(R Z6947 u70 70),Z1467,Z1467⟩,(R Z2483 u80 80),Z3672⟩,⟨⟨Z328,(R (R Z5325 u84 84) u126 126),Z328,Z328⟩,⟨Z1770,Z7430,Z1770,Z1770⟩,(R u49 Z2694 49),(R Z4056 u76 76)⟩,⟨⟨(R u16 Z732 16),(R (R Z5579 u87 87) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1992 u70 70),Z7705,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2963,(R Z4644 u126 126)⟩,⟨⟨Z1101,(R Z6056 u70 70),Z1101,Z1101⟩,(R u107 Z2229 107),(R u124 Z3296 124),(R (R Z4921 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5221,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1521,(R (R Z7008 u70 70) u94 94),Z1521,Z1521⟩,(R u113 Z2514 113),Z3758⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z5421 u87 87) u96 96),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1850,Z7482,Z1850,Z1850⟩,Z2770,(R Z4216 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5709 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,(R Z7784 u94 94),Z2048,Z2048⟩,(R u124 (R u92 Z3093 92) 124),(R (R (R Z4741 u8 8) u76 76) u96 96)⟩,⟨⟨Z1125,Z6697,Z1125,Z1125⟩,(R u107 Z2270 107),Z3378,(R (R Z4951 u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,Z5262,Z141,Z141⟩,⟨Z1583,(R Z7098 u94 94),Z1583,Z1583⟩,(R u113 Z2549 113),Z3831⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5471 u96 96) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1881,Z7558,Z1881,Z1881⟩,(R (R Z2835 u87 87) u120 120),(R Z4420 u87 87)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z5760 u96 96),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2084,Z7822,Z2084,Z2084⟩,(R Z3153 u126 126),(R Z4783 u8 8)⟩,⟨⟨Z1160,Z6803,Z1160,Z1160⟩,(R u109 Z2321 109),Z3498,(R (R (R Z4977 u76 76) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5286,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u16 Z1633 16),(R Z7264 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2603 113),Z3884⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5522 u87 87) u91 91) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1955,(R Z7604 u94 94),Z1955,Z1955⟩,(R u56 Z2852 56),(R Z4555 u96 96)⟩,⟨⟨Z1065,Z5791,Z1065,Z1065⟩,Z2177,Z3258,(R Z4850 u8 8)⟩,⟨⟨(R Z1279 u26 26),Z6869,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2360 109),Z3577,(R (R Z5020 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5198 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1473,(R Z6966 u70 70),Z1473,Z1473⟩,(R u49 Z2490 49),Z3682⟩,⟨⟨Z335,(R (R Z5333 u84 84) u87 87),Z335,Z335⟩,⟨Z1781,(R Z7456 u94 94),Z1781,Z1781⟩,(R u113 Z2713 113),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R Z772 u80 80),(R Z5662 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1996,(R Z7769 u94 94),Z1996,Z1996⟩,(R u90 Z2992 90),(R Z4668 u126 126)⟩,⟨⟨Z1105,Z6304,Z1105,Z1105⟩,(R u107 Z2235 107),Z3321,(R (R Z4927 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5229 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z7026 u70 70),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨(R u1 Z414 1),(R Z5430 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1859,(R Z7503 u94 94),Z1859,Z1859⟩,(R Z2783 u120 120),Z4252⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5715 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 Z2052 56),(R Z7790 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u124 (R u92 Z3098 92) 124),(R (R Z4745 u8 8) u76 76)⟩,⟨⟨(R Z1143 u94 94),(R Z6739 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u124 (R u107 Z2276 107) 124),Z3385,(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5269 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1587,(R Z7140 u94 94),Z1587,Z1587⟩,(R u113 Z2553 113),Z3866⟩,⟨⟨(R u43 Z528 43),(R Z5479 u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1886,Z7562,Z1886,Z1886⟩,(R Z2839 u87 87),(R Z4488 u91 91)⟩,⟨⟨Z992,(R (R Z5766 u96 96) u126 126),Z992,Z992⟩,⟨Z2093,Z7839,Z2093,Z2093⟩,Z3174,(R (R Z4803 u8 8) u96 96)⟩,⟨⟨Z1167,(R Z6820 u94 94),Z1167,Z1167⟩,(R u109 Z2327 109),Z3512,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7402 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2614 113),(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u109 Z659 109),(R Z5537 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1964,Z7622,Z1964,Z1964⟩,(R u56 Z2856 56),(R Z4568 u96 96)⟩,⟨⟨Z1078,Z5810,Z1078,Z1078⟩,Z2203,Z3263,(R (R Z4861 u8 8) u96 96)⟩,⟨⟨(R u92 (R u90 Z1336 90) 92),Z6877,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3614,(R Z5024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5031 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z6933 u70 70),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3635⟩,⟨⟨(R Z272 u14 14),(R Z5312 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1731,Z7410,Z1731,Z1731⟩,(R u56 Z2647 56),(R (R Z4009 u8 8) u96 96)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5546 u87 87) u96 96),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1972,(R Z7656 u94 94),Z1972,Z1972⟩,(R u56 Z2864 56),(R Z4588 u96 96)⟩,⟨⟨(R Z1094 u87 87),Z5846,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u43 Z2217 43),(R u56 Z3272 56),(R Z4868 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5208 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1506,(R Z6978 u70 70),Z1506,Z1506⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨(R Z351 u87 87),(R (R Z5377 u84 84) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u107 Z1815 107),Z7465,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2734,(R Z4096 u76 76)⟩,⟨⟨(R u16 Z783 16),(R (R Z5671 u91 91) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z2025,(R Z7775 u94 94),Z2025,Z2025⟩,(R u124 (R u107 Z3033 107) 124),Z4708⟩,⟨⟨Z1110,(R Z6416 u94 94),Z1110,Z1110⟩,(R u43 Z2243 43),Z3352,(R (R (R Z4938 u76 76) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5248 u91 91) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1576,Z7070,Z1576,Z1576⟩,(R u49 Z2525 49),Z3774⟩,⟨⟨(R u65 Z443 65),Z5459,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1870,(R Z7538 u94 94),Z1870,Z1870⟩,(R u56 Z2796 56),Z4350⟩,⟨⟨(R Z907 u26 26),Z5738,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u56 Z2063 56),(R Z7796 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u45 Z3115 45),(R (R Z4770 u8 8) u87 87)⟩,⟨⟨Z1151,Z6789,Z1151,Z1151⟩,(R u45 Z2311 45),Z3437,(R (R Z4964 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5276 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1592,Z7151,Z1592,Z1592⟩,(R u113 Z2558 113),Z3876⟩,⟨⟨(R u16 Z576 16),(R Z5492 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u45 Z1892 45),Z7584,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2845 56),Z4524⟩,⟨⟨Z1001,(R Z5773 u96 96),Z1001,Z1001⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7848,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3232,(R (R Z4811 u8 8) u126 126)⟩,⟨⟨(R u56 Z1219 56),(R Z6851 u94 94),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u45 Z2332 45),Z3524,(R Z5011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5037 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1383 u28 28),(R Z6941 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2456,Z3653⟩,⟨⟨(R Z321 u8 8),(R Z5319 u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1754,(R Z7425 u94 94),Z1754,Z1754⟩,Z2681,(R Z4029 u8 8)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z5561 u87 87),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1983,Z7684,Z1983,Z1983⟩,Z2942,(R Z4616 u126 126)⟩,⟨⟨Z1098,(R Z6044 u70 70),Z1098,Z1098⟩,(R u43 Z2225 43),(R u56 Z3279 56),(R (R Z4896 u8 8) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1515 u94 94),(R (R Z7003 u70 70) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2511 113),Z3733⟩,⟨⟨Z389,(R Z5403 u84 84),Z389,Z389⟩,⟨Z1833,Z7478,Z1833,Z1833⟩,(R u56 Z2750 56),(R Z4120 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5700 u91 91) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2044,(R Z7781 u94 94),Z2044,Z2044⟩,(R u124 (R u92 Z3085 92) 124),(R (R (R Z4737 u8 8) u76 76) u87 87)⟩,⟨⟨Z1114,(R Z6598 u94 94),Z1114,Z1114⟩,(R u43 Z2249 43),Z3372,(R (R Z4946 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5259,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1580,(R Z7086 u94 94),Z1580,Z1580⟩,(R u49 Z2530 49),Z3827⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5466 u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1877,Z7552,Z1877,Z1877⟩,Z2827,(R Z4392 u87 87)⟩,⟨⟨Z953,(R Z5755 u96 96),Z953,Z953⟩,⟨Z2079,Z7812,Z2079,Z2079⟩,(R u109 Z3147 109),(R Z4778 u8 8)⟩,⟨⟨Z1155,Z6798,Z1155,Z1155⟩,(R u109 Z2315 109),Z3491,(R (R Z4971 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5283 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1622 u87 87) u96 96),Z7167,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u49 Z2588 49),Z3881⟩,⟨⟨(R u45 Z634 45),Z5502,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1931 109),(R Z7600 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2849 56),Z4552⟩,⟨⟨(R Z1014 u28 28),(R Z5782 u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237,(R (R (R Z4839 u8 8) u91 91) u96 96)⟩,⟨⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),Z6858,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,(R u109 Z2356 109),Z3553,(R (R Z5015 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5056 u76 76) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1468,(R Z6958 u70 70),Z1468,Z1468⟩,(R Z2484 u80 80),Z3674⟩,⟨⟨Z330,(R Z5326 u84 84),Z330,Z330⟩,⟨Z1778,Z7431,Z1778,Z1778⟩,Z2705,(R Z4062 u76 76)⟩,⟨⟨Z750,(R Z5580 u87 87),Z750,Z750⟩,⟨(R Z1993 u70 70),Z7707,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u124 (R u90 Z2976 90) 124),Z4648⟩,⟨⟨Z1102,(R (R Z6066 u70 70) u94 94),Z1102,Z1102⟩,(R u107 Z2230 107),(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5223 u87 87) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1523,(R Z7013 u70 70),Z1523,Z1523⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨(R Z402 u70 70),(R Z5423 u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1853,Z7485,Z1853,Z1853⟩,Z2779,Z4224⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5710 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2049,(R Z7786 u94 94),Z2049,Z2049⟩,(R u124 Z3095 124),(R (R Z4742 u8 8) u76 76)⟩,⟨⟨Z1128,(R (R Z6722 u70 70) u94 94),Z1128,Z1128⟩,(R u124 (R u107 Z2271 107) 124),Z3380,(R (R Z4954 u76 76) u91 91)⟩⟩,⟨⟨⟨Z161,Z5263,Z161,Z161⟩,⟨Z1584,(R Z7109 u94 94),Z1584,Z1584⟩,(R u113 Z2550 113),Z3832⟩,⟨⟨Z512,(R Z5472 u96 96),Z512,Z512⟩,⟨Z1882,Z7559,Z1882,Z1882⟩,(R (R Z2836 u87 87) u120 120),(R Z4472 u91 91)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5761 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2086,Z7829,Z2086,Z2086⟩,Z3165,(R (R Z4784 u8 8) u84 84)⟩,⟨⟨Z1161,Z6805,Z1161,Z1161⟩,(R u109 Z2324 109),Z3500,(R (R Z4993 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5287,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u16 Z1639 16),Z7282,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5527 u87 87) u91 91),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1956,Z7605,Z1956,Z1956⟩,(R u56 Z2853 56),(R Z4556 u96 96)⟩,⟨⟨Z1067,(R Z5794 u126 126),Z1067,Z1067⟩,Z2178,Z3260,(R Z4854 u8 8)⟩,⟨⟨(R u90 Z1287 90),Z6873,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 (R u78 Z2362 78) 109),Z3579,(R Z5021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5200 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1474,(R Z6967 u70 70),Z1474,Z1474⟩,(R u49 Z2491 49),Z3683⟩,⟨⟨Z341,(R (R Z5335 u84 84) u87 87),Z341,Z341⟩,⟨Z1782,(R Z7457 u94 94),Z1782,Z1782⟩,(R u113 Z2714 113),(R Z4080 u76 76)⟩,⟨⟨(R Z773 u80 80),(R (R Z5663 u91 91) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2006,(R Z7770 u94 94),Z2006,Z2006⟩,(R u43 Z3018 43),Z4672⟩,⟨⟨Z1106,(R Z6314 u94 94),Z1106,Z1106⟩,(R u107 Z2238 107),Z3322,(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5230 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1572,(R Z7027 u70 70),Z1572,Z1572⟩,(R u113 Z2520 113),Z3763⟩,⟨⟨(R u1 Z423 1),(R (R Z5444 u91 91) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1862,Z7509,Z1862,Z1862⟩,(R (R Z2784 u120 120) u126 126),(R Z4284 u84 84)⟩,⟨⟨Z883,(R Z5716 u96 96),Z883,Z883⟩,⟨Z2054,(R Z7791 u94 94),Z2054,Z2054⟩,(R u124 Z3099 124),(R (R Z4746 u8 8) u76 76)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z6747,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R u45 Z2299 45),Z3388,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z174,(R Z5270 u96 96),Z174,Z174⟩,⟨Z1588,(R Z7141 u94 94),Z1588,Z1588⟩,(R u113 Z2554 113),Z3868⟩,⟨⟨(R u43 Z532 43),Z5480,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1887,Z7563,Z1887,Z1887⟩,(R u56 Z2841 56),(R Z4496 u91 91)⟩,⟨⟨Z993,(R Z5767 u96 96),Z993,Z993⟩,⟨(R Z2096 u120 120),Z7841,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3176,(R Z4804 u8 8)⟩,⟨⟨Z1201,Z6831,Z1201,Z1201⟩,(R u109 Z2328 109),Z3515,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5296 u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7403,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2616 113),(R Z3983 u8 8)⟩,⟨⟨(R u109 Z660 109),(R (R Z5542 u87 87) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1966,Z7627,Z1966,Z1966⟩,(R u56 Z2857 56),(R Z4570 u96 96)⟩,⟨⟨(R Z1089 u87 87),(R Z5816 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2204,Z3264,(R (R Z4862 u8 8) u96 96)⟩,⟨⟨(R u92 (R u90 Z1337 90) 92),Z6880,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3615,(R (R Z5027 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5034 u76 76) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1353 90),(R Z6934 u70 70),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 (R u107 Z2421 107) 109),Z3641⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5315 u84 84) u91 91),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1742,Z7411,Z1742,Z1742⟩,(R u124 Z2662 124),(R (R Z4010 u8 8) u96 96)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z5549 u87 87) u96 96) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1975,(R Z7657 u94 94),Z1975,Z1975⟩,(R u56 Z2865 56),Z4592⟩,⟨⟨Z1095,(R Z5855 u126 126),Z1095,Z1095⟩,(R u43 Z2222 43),(R u56 Z3273 56),(R Z4878 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5212 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1507,(R Z6979 u70 70),Z1507,Z1507⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5380 u84 84) u96 96) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u107 Z1827 107),Z7467,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2745 56),(R Z4100 u76 76)⟩,⟨⟨(R u16 Z784 16),(R Z5675 u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z2032,(R Z7776 u94 94),Z2032,Z2032⟩,(R u107 Z3037 107),(R Z4732 u126 126)⟩,⟨⟨Z1111,(R Z6458 u94 94),Z1111,Z1111⟩,(R u43 Z2244 43),Z3353,(R (R Z4941 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5253 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1577,(R Z7073 u94 94),Z1577,Z1577⟩,(R u49 Z2526 49),Z3801⟩,⟨⟨Z459,(R Z5462 u126 126),Z459,Z459⟩,⟨Z1873,Z7541,Z1873,Z1873⟩,(R u56 Z2797 56),Z4352⟩,⟨⟨(R Z908 u26 26),Z5746,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u56 Z2066 56),Z7799,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u45 Z3121 45),(R Z4773 u8 8)⟩,⟨⟨Z1152,Z6790,Z1152,Z1152⟩,(R u45 Z2312 45),Z3464,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5277,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1614,Z7162,Z1614,Z1614⟩,Z2574,Z3877⟩,⟨⟨(R u16 Z583 16),Z5494,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u45 Z1898 45),Z7587,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u56 Z2846 56),Z4528⟩,⟨⟨Z1002,(R Z5774 u96 96),Z1002,Z1002⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3234,(R Z4812 u8 8)⟩,⟨⟨(R Z1222 u8 8),(R Z6852 u94 94),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u45 Z2334 45),Z3525,(R (R Z5012 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5040 u76 76) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1385 u28 28),(R Z6942 u70 70),(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2475,Z3654⟩,⟨⟨(R Z322 u8 8),(R Z5320 u84 84),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1755,Z7427,Z1755,Z1755⟩,(R u49 Z2682 49),(R Z4031 u8 8)⟩,⟨⟨Z724,(R Z5567 u87 87),Z724,Z724⟩,⟨Z1986,Z7687,Z1986,Z1986⟩,Z2946,Z4624⟩,⟨⟨Z1099,(R Z6052 u70 70),Z1099,Z1099⟩,(R u107 Z2227 107),Z3280,(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1516 u94 94),(R (R Z7004 u70 70) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨Z398,(R (R Z5410 u84 84) u126 126),Z398,Z398⟩,⟨Z1837,Z7479,Z1837,Z1837⟩,Z2754,Z4212⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5701 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2046,(R Z7782 u94 94),Z2046,Z2046⟩,(R u124 (R u92 Z3087 92) 124),(R (R (R Z4739 u8 8) u76 76) u91 91)⟩,⟨⟨Z1115,(R Z6600 u94 94),Z1115,Z1115⟩,(R u43 Z2251 43),Z3373,(R (R Z4947 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5260,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1581,Z7091,Z1581,Z1581⟩,(R u49 Z2531 49),Z3829⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5467 u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1879,Z7553,Z1879,Z1879⟩,Z2830,(R Z4402 u87 87)⟩,⟨⟨Z959,(R Z5756 u96 96),Z959,Z959⟩,⟨Z2080,Z7814,Z2080,Z2080⟩,(R u109 Z3150 109),(R Z4779 u8 8)⟩,⟨⟨Z1158,Z6799,Z1158,Z1158⟩,(R u109 Z2316 109),Z3495,(R (R Z4973 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5284,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z7171,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u49 Z2591 49),Z3882⟩,⟨⟨(R u45 Z637 45),(R Z5508 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1943,(R Z7601 u94 94),Z1943,Z1943⟩,(R u56 Z2850 56),(R Z4553 u96 96)⟩,⟨⟨Z1042,(R (R Z5788 u96 96) u126 126),Z1042,Z1042⟩,Z2155,Z3246,(R (R Z4844 u8 8) u91 91)⟩,⟨⟨Z1254,Z6860,Z1254,Z1254⟩,(R u109 Z2357 109),Z3560,(R (R Z5016 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5193 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1471,(R Z6959 u70 70),Z1471,Z1471⟩,(R Z2485 u80 80),Z3675⟩,⟨⟨Z331,(R (R Z5329 u84 84) u87 87),Z331,Z331⟩,⟨Z1779,Z7433,Z1779,Z1779⟩,(R u113 Z2708 113),(R Z4064 u76 76)⟩,⟨⟨Z764,(R (R Z5653 u91 91) u96 96),Z764,Z764⟩,⟨(R Z1994 u70 70),Z7711,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u124 (R u90 Z2987 90) 124),Z4652⟩,⟨⟨Z1103,(R (R Z6068 u70 70) u94 94),Z1103,Z1103⟩,(R u107 Z2232 107),Z3317,(R (R Z4923 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5224 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1528,(R Z7015 u70 70),Z1528,Z1528⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z5426 u87 87),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1856,Z7487,Z1856,Z1856⟩,(R (R Z2781 u120 120) u126 126),Z4236⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2050,(R Z7787 u94 94),Z2050,Z2050⟩,(R u124 (R u92 Z3096 92) 124),(R (R Z4743 u8 8) u76 76)⟩,⟨⟨Z1134,(R Z6724 u70 70),Z1134,Z1134⟩,(R u107 Z2273 107),Z3382,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5267,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1585,Z7117,Z1585,Z1585⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R u43 Z519 43),Z5473,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1884,Z7560,Z1884,Z1884⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4476 u91 91) u96 96)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5762 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2088,Z7832,Z2088,Z2088⟩,Z3171,(R (R (R Z4789 u8 8) u84 84) u96 96)⟩,⟨⟨Z1164,(R Z6809 u94 94),Z1164,Z1164⟩,(R u109 Z2325 109),Z3501,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5290 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u16 Z1641 16),Z7289,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5531 u87 87) u91 91),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1959,Z7607,Z1959,Z1959⟩,(R u56 Z2854 56),(R Z4560 u96 96)⟩,⟨⟨Z1076,Z5797,Z1076,Z1076⟩,Z2201,Z3261,(R (R Z4859 u8 8) u96 96)⟩,⟨⟨(R Z1306 u91 91),Z6875,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 (R u78 Z2364 78) 109),Z3603,(R Z5022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5203 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1477,(R Z6970 u70 70),Z1477,Z1477⟩,(R u49 Z2495 49),Z3684⟩,⟨⟨Z344,(R (R (R Z5338 u84 84) u87 87) u126 126),Z344,Z344⟩,⟨(R u43 Z1789 43),(R Z7458 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R Z774 u80 80),(R (R Z5665 u91 91) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2017,(R Z7771 u94 94),Z2017,Z2017⟩,(R u43 Z3019 43),Z4676⟩,⟨⟨Z1107,(R Z6316 u94 94),Z1107,Z1107⟩,(R u107 Z2239 107),Z3328,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5233 u87 87) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1573,(R Z7030 u70 70),Z1573,Z1573⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨Z429,(R Z5449 u91 91),Z429,Z429⟩,⟨Z1863,(R Z7533 u94 94),Z1863,Z1863⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4308 u84 84) u126 126)⟩,⟨⟨(R Z904 u26 26),Z5720,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u56 Z2055 56),(R Z7792 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3105,(R (R (R Z4749 u8 8) u76 76) u126 126)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z6784 u94 94),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u45 Z2300 45),Z3405,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5271 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1589,(R Z7142 u94 94),Z1589,Z1589⟩,(R u113 Z2555 113),Z3873⟩,⟨⟨(R u107 Z551 107),Z5483,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1888,(R Z7569 u94 94),Z1888,Z1888⟩,(R u56 Z2842 56),(R Z4512 u91 91)⟩,⟨⟨Z995,(R Z5768 u96 96),Z995,Z995⟩,⟨(R Z2099 u120 120),Z7842,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3179,(R Z4805 u8 8)⟩,⟨⟨(R u56 Z1208 56),(R Z6848 u94 94),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2329,Z3517,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z5298,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7405,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2617 113),(R Z3984 u8 8)⟩,⟨⟨(R u109 Z663 109),(R (R Z5543 u87 87) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1967,(R Z7653 u94 94),Z1967,Z1967⟩,(R u56 Z2858 56),(R Z4572 u96 96)⟩,⟨⟨(R Z1090 u87 87),Z5823,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2206,(R u56 Z3266 56),(R (R Z4863 u8 8) u96 96)⟩,⟨⟨(R u90 Z1341 90),Z6882,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3619,(R Z5028 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17693 ok17693)
