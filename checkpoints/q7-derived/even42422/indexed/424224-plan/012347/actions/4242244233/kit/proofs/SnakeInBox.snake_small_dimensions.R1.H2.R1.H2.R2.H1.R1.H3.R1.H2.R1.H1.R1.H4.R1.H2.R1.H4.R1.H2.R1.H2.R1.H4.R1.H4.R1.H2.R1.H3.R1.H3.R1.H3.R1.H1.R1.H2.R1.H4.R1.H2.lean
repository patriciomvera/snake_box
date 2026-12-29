import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29309 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208171) (lf 3589) (lf 3589)) (node (lf 61693611) (lf 14180660309020) (lf 61693611) (lf 61693611)) (node (lf 7614145052117128) (lf 31999188016) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31333140680) (lf 34409052208) (lf 31333140680) (lf 31333140680))) (node (node (lf 52761221) (lf 201065) (lf 52761221) (lf 52761221)) (node (lf 12869137) (lf 8881051534403614) (lf 12869137) (lf 12869137)) (node (lf 10891858449) (lf 17614501858312) (lf 10891858449) (lf 10891858449)) (node (lf 32409245359) (lf 8390126299830352) (lf 32409245359) (lf 32409245359))) (node (node (lf 21258769) (lf 27669333532) (lf 21258769) (lf 21258769)) (node (lf 64843443) (lf 17482160586828) (lf 64843443) (lf 64843443)) (node (lf 102039) (lf 12251944214548) (lf 102039) (lf 102039)) (lf 34021435061)) (node (node (lf 15889) (lf 14175564766224) (lf 15889) (lf 15889)) (node (lf 34275679903) (lf 28362956836) (lf 34275679903) (lf 34275679903)) (node (lf 124645) (lf 17618535745572) (lf 124645) (lf 124645)) (lf 9024618900871388))) (node (node (node (lf 83603) (lf 219447) (lf 83603) (lf 83603)) (node (lf 31855040165) (lf 27405621276) (lf 31855040165) (lf 31855040165)) (node (lf 11687544482993220) (lf 16385215355964) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62772907) (lf 16248963387440) (lf 62772907) (lf 62772907))) (node (node (lf 45425285) (lf 216433) (lf 45425285) (lf 45425285)) (node (lf 10774258872239122) (lf 17481623703592) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 32401365705) (lf 6909074462504968) (lf 32401365705) (lf 32401365705)) (lf 8953355323415726)) (node (node (lf 11422415381) (lf 21918957598) (lf 11422415381) (lf 11422415381)) (node (lf 49637019) (lf 15344343197704) (lf 49637019) (lf 49637019)) (node (lf 63059) (lf 8599300335509524) (lf 63059) (lf 63059)) (lf 64874167)) (node (node (lf 5262036981152760836) (lf 21231582236) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 28642218693) (lf 34418280484) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 15965226033190) (lf 27576901) (lf 27576901)) (lf 34291445487))) (node (node (node (lf 100997) (lf 216393) (lf 100997) (lf 100997)) (node (lf 14914708015) (lf 32241664028) (lf 14914708015) (lf 14914708015)) (node (lf 10892381711) (lf 16247781644368) (lf 10892381711) (lf 10892381711)) (node (lf 32408721069) (lf 8319478650687538) (lf 32408721069) (lf 32408721069))) (node (node (lf 4866635143709728262) (lf 215421) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 8201194005) (lf 12530055408684) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523140) (lf 17612087502862) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32409246441)) (node (node (lf 77447) (lf 33865660512) (lf 77447) (lf 77447)) (node (lf 16017965) (lf 34418266120) (lf 16017965) (lf 16017965)) (node (lf 104091) (lf 8174478674646052) (lf 104091) (lf 104091)) (lf 66976507)) (node (node (lf 5299825683971458054) (lf 34124353564) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 60661447) (lf 29975142442) (lf 60661447) (lf 60661447)) (node (lf 64342693) (lf 16790399770666) (lf 64342693) (lf 64342693)) (lf 204035))) (node (node (node (lf 52240007) (lf 217431) (lf 52240007) (lf 52240007)) (node (lf 32123999887) (lf 21237878814) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252632206) (lf 7328125834763272) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8460567284127916) (lf 8390123615475772) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 27829026447) (lf 21215591452) (lf 27829026447) (lf 27829026447)) (node (lf 64318117) (lf 8458842018981940) (lf 64318117) (lf 64318117)) (node (lf 60999) (lf 8386818906552334) (lf 60999) (lf 60999)) (lf 64875251)) (node (node (lf 81563) (lf 19358824464) (lf 81563) (lf 81563)) (node (lf 33324599) (lf 14521860114452) (lf 33324599) (lf 33324599)) (node (lf 33880910028) (lf 7330603494040612) (lf 33880910028) (lf 33880910028)) (lf 34560407285)) (node (node (lf 6587435529) (lf 23379074076) (lf 6587435529) (lf 6587435529)) (node (lf 28104298181) (lf 16795916888106) (lf 28104298181) (lf 28104298181)) (node (lf 64868007) (lf 17620147937322) (lf 64868007) (lf 64868007)) (lf 198949)))) (node (node (node (node (lf 4650039322884967428) (lf 198961) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8200149547) (lf 24459111452) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701662856) (lf 67216944) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29153899) (lf 16243326221360) (lf 29153899) (lf 29153899))) (node (node (lf 11279883) (lf 199021) (lf 11279883) (lf 11279883)) (node (lf 15179471401) (lf 17475986571294) (lf 15179471401) (lf 15179471401)) (node (lf 15192072777) (lf 8315212405953544) (lf 15192072777) (lf 15192072777)) (node (lf 34288819919) (lf 8390129521055848) (lf 34288819919) (lf 34288819919))) (node (node (lf 54862473) (lf 25183772) (lf 54862473) (lf 54862473)) (node (lf 48058007) (lf 27680358478) (lf 48058007) (lf 48058007)) (node (lf 25473621) (lf 16237689069588) (lf 25473621) (lf 25473621)) (lf 32943483573)) (node (node (lf 49681) (lf 19358859280) (lf 49681) (lf 49681)) (node (lf 32305) (lf 14525085546532) (lf 32305) (lf 32305)) (node (lf 124647) (lf 17620146364452) (lf 124647) (lf 124647)) (lf 8918858818762940))) (node (node (node (lf 5509637) (lf 213313) (lf 5509637) (lf 5509637)) (node (lf 62216869) (lf 17482160576540) (lf 62216869) (lf 62216869)) (node (lf 53843653) (lf 34418292796) (lf 53843653) (lf 53843653)) (node (lf 121453) (lf 16386939738160) (lf 121453) (lf 121453))) (node (node (lf 23123268740) (lf 211321) (lf 23123268740) (lf 23123268740)) (node (lf 63793843) (lf 27674057768) (lf 63793843) (lf 63793843)) (node (lf 16520780028104) (lf 17617454659592) (lf 16520780028104) (lf 16520780028104)) (lf 15195757137)) (node (node (lf 9716666119236100) (lf 51167272) (lf 9716666119236100) (lf 9716666119236100)) (node (lf 50161323) (lf 15347295998984) (lf 50161323) (lf 50161323)) (node (lf 114397) (lf 11429457447972) (lf 114397) (lf 114397)) (lf 17487962426550)) (node (node (lf 5263726381305709572) (lf 17475986537500) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 30791801541) (lf 14525086070822) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 8386822127777830) (lf 28625445) (lf 28625445)) (lf 9024755801373886))) (node (node (node (lf 69127) (lf 213327) (lf 69127) (lf 69127)) (node (lf 14910510631) (lf 32243769372) (lf 14910510631) (lf 14910510631)) (node (lf 6020121941324106766) (lf 16798746208360) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34020383461) (lf 8316593774820412) (lf 34020383461) (lf 34020383461))) (node (node (lf 21378702983) (lf 213375) (lf 21378702983) (lf 21378702983)) (node (lf 10844766129644564) (lf 23116955692) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 32940337813) (lf 17614503431182) (lf 32940337813) (lf 32940337813)) (lf 32409244369)) (node (node (lf 41758343) (lf 10877012555792) (lf 41758343) (lf 41758343)) (node (lf 32799277) (lf 15347297571854) (lf 32799277) (lf 32799277)) (node (lf 25475669) (lf 17615046071332) (lf 25475669) (lf 25475669)) (lf 66975475)) (node (node (lf 31052353159) (lf 14041878648860) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 14525355555882) (lf 102985) (lf 102985)) (node (lf 29151847) (lf 7331291494119466) (lf 29151847) (lf 29151847)) (lf 198921))) (node (node (node (lf 70153) (lf 211297) (lf 70153) (lf 70153)) (node (lf 32128196239) (lf 7471065300229150) (lf 32128196239) (lf 32128196239)) (node (lf 10892384841) (lf 5992631513925640) (lf 10892384841) (lf 10892384841)) (node (lf 122479) (lf 17624984512572) (lf 122479) (lf 122479))) (node (node (lf 7259959083474570) (lf 51138588) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8597930391455892) (lf 16516865122356) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 111315) (lf 11289871009812) (lf 111315) (lf 111315)) (lf 64874163)) (node (node (lf 24410653) (lf 6344063994313744) (lf 24410653) (lf 24410653)) (node (lf 8470158879) (lf 28358762516) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 6697971986495524) (lf 48671) (lf 48671)) (lf 34023008957)) (node (node (lf 10421727417093156) (lf 17478134029340) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 28104298121) (lf 29977240624) (lf 28104298121) (lf 28104298121)) (node (lf 16267922985) (lf 17624979793962) (lf 16267922985) (lf 16267922985)) (lf 207141)))) (node (node (node (node (lf 83589) (lf 197939) (lf 83589) (lf 83589)) (node (lf 14645746219) (lf 14595394670620) (lf 14645746219) (lf 14645746219)) (node (lf 61709003) (lf 34415141938) (lf 61709003) (lf 61709003)) (node (lf 29152811) (lf 14319978842160) (lf 29152811) (lf 29152811))) (node (node (lf 87691) (lf 209261) (lf 87691) (lf 87691)) (node (lf 12866065) (lf 12530312829992) (lf 12866065) (lf 12866065)) (node (lf 6056784125626454032) (lf 13487288901640) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288293551) (lf 17624996046952) (lf 34288293551) (lf 34288293551))) (node (node (lf 13381139) (lf 32255041564) (lf 13381139) (lf 13381139)) (node (lf 8668436843023510) (lf 28485664852) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31769177) (lf 7330601346556948) (lf 31769177) (lf 31769177)) (lf 16868812368052)) (node (node (lf 26147) (lf 11840967949340) (lf 26147) (lf 26147)) (node (lf 101059) (lf 15352403632164) (lf 101059) (lf 101059)) (node (lf 120515) (lf 17623904475172) (lf 120515) (lf 120515)) (lf 13449173917031518))) (node (node (node (lf 18098693) (lf 222127) (lf 18098693) (lf 18098693)) (node (lf 6589011495) (lf 27680349212) (lf 6589011495) (lf 6589011495)) (node (lf 58041037) (lf 16247776925758) (lf 58041037) (lf 58041037)) (node (lf 16806894125) (lf 34423760944) (lf 16806894125) (lf 16806894125))) (node (node (lf 27425576068) (lf 217465) (lf 27425576068) (lf 27425576068)) (node (lf 8527149196461202) (lf 16521157978152) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 16520779501712) (lf 8177086256685064) (lf 16520779501712) (lf 16520779501712)) (lf 15195742769)) (node (node (lf 47524485) (lf 26218119214) (lf 47524485) (lf 47524485)) (node (lf 65889963) (lf 15349711927304) (lf 65889963) (lf 65889963)) (node (lf 113307) (lf 8314941286140964) (lf 113307) (lf 113307)) (lf 25854794584152)) (node (node (lf 15691169481860) (lf 26862440476) (lf 15691169481860) (lf 15691169481860)) (node (lf 8036632260609156) (lf 15352404156454) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 12254897004586) (lf 62247653) (lf 62247653)) (lf 34560669936))) (node (node (node (lf 10235399) (lf 209233) (lf 10235399) (lf 10235399)) (node (lf 14910508559) (lf 34124394524) (lf 14910508559) (lf 14910508559)) (node (lf 32132931275) (lf 16386966215788) (lf 32132931275) (lf 32132931275)) (node (lf 34020383405) (lf 8317006091683900) (lf 34020383405) (lf 34020383405))) (node (node (lf 27824824975) (lf 221567) (lf 27824824975) (lf 27824824975)) (node (lf 47539861) (lf 13767274434606) (lf 47539861) (lf 47539861)) (node (lf 8600134121530564) (lf 12938336296974) (lf 8600134121530564) (lf 8600134121530564)) (lf 34557254353)) (node (node (lf 77449) (lf 12388846811152) (lf 77449) (lf 77449)) (node (lf 49638061) (lf 15349981936654) (lf 49638061) (lf 49638061)) (node (lf 24422989) (lf 13491046998052) (lf 24422989) (lf 24422989)) (lf 128747)) (node (node (lf 15829951136902) (lf 16515789248540) (lf 15829951136902) (lf 15829951136902)) (node (lf 10890807817) (lf 14527771484202) (lf 10890807817) (lf 10890807817)) (node (lf 27037223) (lf 8597928898754602) (lf 27037223) (lf 27037223)) (lf 208137))) (node (node (node (lf 9293627404848132) (lf 218465) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 16380782793870) (lf 13765126950942) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393801) (lf 7329637663262728) (lf 13040393801) (lf 13040393801)) (node (lf 17074804271) (lf 17623374417982) (lf 17074804271) (lf 17074804271))) (node (node (lf 4464137) (lf 26218093596) (lf 4464137) (lf 4464137)) (node (lf 8470154775) (lf 24459132982) (lf 8470154775) (lf 8470154775)) (node (lf 111255) (lf 8314801699702804) (lf 111255) (lf 111255)) (lf 16271074901)) (node (node (lf 25677346447) (lf 14175560028176) (lf 25677346447) (lf 25677346447)) (node (lf 50163359) (lf 15972888006676) (lf 50163359) (lf 50163359)) (node (lf 12391577405141072) (lf 8386821859342372) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560404157)) (node (node (lf 10492233332577826) (lf 14592710305820) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 28104297097) (lf 28371355696) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 34406425648) (lf 16267907625) (lf 16267907625)) (lf 202023)))) (node (node (node (node (lf 99975) (lf 219445) (lf 99975) (lf 99975)) (node (lf 14645746213) (lf 17344184225820) (lf 14645746213) (lf 14645746213)) (node (lf 8247326714725514) (lf 15971287879740) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62248651) (lf 15970863194160) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 207215) (lf 53302923) (lf 53302923)) (node (lf 5480321169996402704) (lf 16516057685032) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 28105874065) (lf 16785836367880) (lf 28105874065) (lf 28105874065)) (lf 8953355324476622)) (node (node (lf 47001235) (lf 33874049052) (lf 47001235) (lf 47001235)) (node (lf 50166443) (lf 8953351672225876) (lf 50166443) (lf 50166443)) (node (lf 111305) (lf 8316450967156756) (lf 111305) (lf 111305)) (lf 31780407)) (node (node (lf 91811) (lf 13765120637980) (lf 91811) (lf 91811)) (node (lf 11428729413) (lf 16385209064484) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 17615046595622) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560931567))) (node (node (node (lf 43324037) (lf 209221) (lf 43324037) (lf 43324037)) (node (lf 8468586023) (lf 16521157978140) (lf 8468586023) (lf 8468586023)) (node (lf 62233285) (lf 15971289976900) (lf 62233285) (lf 62233285)) (node (lf 6561189211801688108) (lf 17617734106162) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10615529999) (lf 201607) (lf 10615529999) (lf 10615529999)) (node (lf 15719492147) (lf 34124382248) (lf 15719492147) (lf 15719492147)) (node (lf 124627) (lf 17623360262152) (lf 124627) (lf 124627)) (lf 15194169905)) (node (node (lf 77335) (lf 27700019278) (lf 77335) (lf 77335)) (node (lf 17205419922586) (lf 15352396292104) (lf 17205419922586) (lf 17205419922586)) (node (lf 108235) (lf 6626366291203108) (lf 108235) (lf 108235)) (lf 32831091)) (node (node (lf 7394316839) (lf 25186332) (lf 7394316839) (lf 7394316839)) (node (lf 27038279) (lf 16385209588774) (lf 27038279) (lf 27038279)) (node (lf 64346853) (lf 14316489170986) (lf 64346853) (lf 64346853)) (lf 197891))) (node (node (node (lf 43848327) (lf 218453) (lf 43848327) (lf 43848327)) (node (lf 23533014671) (lf 13765120643102) (lf 23533014671) (lf 23533014671)) (node (lf 27836386959) (lf 34422242926) (lf 27836386959) (lf 27836386959)) (node (lf 31869737645) (lf 17620152655932) (lf 31869737645) (lf 31869737645))) (node (node (lf 27829018251) (lf 19352536592) (lf 27829018251) (lf 27829018251)) (node (lf 49638053) (lf 8951422426589230) (lf 49638053) (lf 49638053)) (node (lf 8600133718083732) (lf 17616114050062) (lf 8600133718083732) (lf 8600133718083732)) (lf 17624595028176)) (node (node (lf 29030426760) (lf 14175560022032) (lf 29030426760) (lf 29030426760)) (node (lf 33872505004) (lf 16247764342798) (lf 33872505004) (lf 33872505004)) (node (lf 32815645) (lf 16377276031012) (lf 32815645) (lf 32815645)) (lf 13378667733375036)) (node (node (lf 14103629349) (lf 12392873352220) (lf 14103629349) (lf 14103629349)) (node (lf 14114132489) (lf 16246161070122) (lf 14114132489) (lf 14114132489)) (node (lf 61197991) (lf 8317003675764778) (lf 61197991) (lf 61197991)) (lf 198933))) (node (node (node (lf 27015844487) (lf 202083) (lf 27015844487) (lf 27015844487)) (node (lf 15179472429) (lf 14177443814430) (lf 15179472429) (lf 15179472429)) (node (lf 13040393745) (lf 11425699351560) (lf 13040393745) (lf 13040393745)) (node (lf 6597218146260130862) (lf 8601230923323460) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10884489743) (lf 27423184924) (lf 10884489743) (lf 10884489743)) (node (lf 10915272581729302) (lf 14183080959048) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 114375) (lf 11702187873300) (lf 114375) (lf 114375)) (lf 16271067733)) (node (node (lf 15281266963598) (lf 8456088408053776) (lf 15281266963598) (lf 15281266963598)) (node (lf 66944671) (lf 34418272276) (lf 66944671) (lf 66944671)) (node (lf 54887) (lf 17617730436132) (lf 54887) (lf 54887)) (lf 34021432029)) (node (node (lf 31587130027) (lf 17341499861020) (lf 31587130027) (lf 31587130027)) (node (lf 29180138121) (lf 31193878576) (lf 29180138121) (lf 29180138121)) (node (lf 32407669449) (lf 15968178829360) (lf 32407669449) (lf 32407669449)) (lf 197931))))) (node (node (node (node (node (lf 5637) (lf 212269) (lf 5637) (lf 5637)) (node (lf 8245123388097674) (lf 14592978742300) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8177095005538440) (lf 32002333744) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32273452232) (lf 13494536666160) (lf 32273452232) (lf 32273452232))) (node (node (lf 52765321) (lf 202089) (lf 52765321) (lf 52765321)) (node (lf 29647407) (lf 16513910226974) (lf 29647407) (lf 29647407)) (node (lf 15192072781) (lf 11700577260552) (lf 15192072781) (lf 15192072781)) (node (lf 34288819943) (lf 17623916009552) (lf 34288819943) (lf 34288819943))) (node (node (lf 38084233) (lf 27700010012) (lf 38084233) (lf 38084233)) (node (lf 50163367) (lf 8458845508642894) (lf 50163367) (lf 50163367)) (node (lf 126615) (lf 12939141603348) (lf 126615) (lf 126615)) (lf 34021427925)) (node (node (lf 49695) (lf 8458424870280208) (lf 49695) (lf 49695)) (node (lf 17480430476446) (lf 29973569572) (lf 17480430476446) (lf 17480430476446)) (node (lf 117443) (lf 8177090014781476) (lf 117443) (lf 117443)) (lf 9024618900871356))) (node (node (node (lf 99987) (lf 208189) (lf 99987) (lf 99987)) (node (lf 49633963) (lf 16520084232220) (lf 49633963) (lf 49633963)) (node (lf 11688645606021706) (lf 34409063996) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65918635) (lf 16386402865200) (lf 65918635) (lf 65918635))) (node (node (lf 53813893) (lf 218023) (lf 53813893) (lf 53813893)) (node (lf 48065203) (lf 14183613110312) (lf 48065203) (lf 48065203)) (node (lf 28105347729) (lf 7331286930716680) (lf 28105347729) (lf 28105347729)) (lf 8953285932850350)) (node (node (lf 11422411269) (lf 21231601182) (lf 11422411269) (lf 11422411269)) (node (lf 65895091) (lf 15346490689544) (lf 65895091) (lf 65895091)) (node (lf 63051) (lf 17620142170132) (lf 63051) (lf 63051)) (lf 66973415)) (node (node (lf 5263726381306497570) (lf 16513910193180) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 30789702341) (lf 14522670142502) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 34403278886) (lf 27576869) (lf 27576869)) (lf 9024756340350174))) (node (node (node (lf 43330181) (lf 212301) (lf 43330181) (lf 43330181)) (node (lf 14911036943) (lf 31506460) (lf 14911036943) (lf 14911036943)) (node (lf 14919441935) (lf 16248990390376) (lf 14919441935) (lf 14919441935)) (node (lf 34019333837) (lf 8601228507404338) (lf 34019333837) (lf 34019333837))) (node (node (lf 21378702987) (lf 219517) (lf 21378702987) (lf 21378702987)) (node (lf 15719492133) (lf 8458291189422124) (lf 15719492133) (lf 15719492133)) (node (lf 6128138514200037396) (lf 6625951021549582) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557255405)) (node (node (lf 93847) (lf 33874049120) (lf 93847) (lf 93847)) (node (lf 16017949) (lf 14519711049742) (lf 16017949) (lf 16017949)) (node (lf 128667) (lf 8315216164049956) (lf 128667) (lf 128667)) (lf 66451187)) (node (node (lf 24607805063) (lf 11980286482460) (lf 24607805063) (lf 24607805063)) (node (lf 54365831) (lf 14523744937002) (lf 54365831) (lf 54365831)) (node (lf 60132005) (lf 34404327466) (lf 60132005) (lf 60132005)) (lf 205711))) (node (node (node (lf 43855495) (lf 218455) (lf 43855495) (lf 43855495)) (node (lf 25681546895) (lf 17475986542622) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252630158) (lf 17611280620552) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882986311850156) (lf 8601229849581628) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 6132957785691270) (lf 21918923804) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 64318101) (lf 8881054487193652) (lf 64318101) (lf 64318101)) (node (lf 36375) (lf 17617456232462) (lf 36375) (lf 36375)) (lf 65923827)) (node (node (lf 79507) (lf 17336668010512) (lf 79507) (lf 79507)) (node (lf 16539167) (lf 15346493835284) (lf 16539167) (lf 16539167)) (node (lf 49759) (lf 8315765919867940) (lf 49759) (lf 49759)) (lf 34560407277)) (node (node (lf 14105727525) (lf 16516057685020) (lf 14105727525) (lf 14105727525)) (node (lf 31325523653) (lf 16797527500842) (lf 31325523653) (lf 31325523653)) (node (lf 60657319) (lf 8319477576945706) (lf 60657319) (lf 60657319)) (lf 199973)))) (node (node (node (node (lf 69253) (lf 201009) (lf 69253) (lf 69253)) (node (lf 14642600491) (lf 17479207775260) (lf 14642600491) (lf 14642600491)) (node (lf 20748875) (lf 67223088) (lf 20748875) (lf 20748875)) (node (lf 32299627) (lf 16380765699120) (lf 32299627) (lf 32299627))) (node (node (lf 19668491) (lf 200045) (lf 19668491) (lf 19668491)) (node (lf 12868113) (lf 16513912332318) (lf 12868113) (lf 12868113)) (node (lf 13040390673) (lf 17615038731272) (lf 13040390673) (lf 13040390673)) (node (lf 34288819887) (lf 8601235755161704) (lf 34288819887) (lf 34288819887))) (node (node (lf 27955371144) (lf 42778652) (lf 27955371144) (lf 27955371144)) (node (lf 64843431) (lf 17344989544526) (lf 64843431) (lf 64843431)) (node (lf 23374409) (lf 16787446980628) (lf 23374409) (lf 23374409)) (lf 17350255036628)) (node (node (lf 18979) (lf 17336668045328) (lf 18979) (lf 18979)) (node (lf 31281) (lf 15349719267364) (lf 31281) (lf 31281)) (node (lf 118467) (lf 8319476771639332) (lf 118467) (lf 118467)) (lf 9024618093459644))) (node (node (node (lf 9703941) (lf 215361) (lf 9703941) (lf 9703941)) (node (lf 62225069) (lf 14596199980060) (lf 62225069) (lf 62225069)) (node (lf 62233291) (lf 15350799829054) (lf 62233291) (lf 62233291)) (node (lf 15195231821) (lf 16799258171440) (lf 15195231821) (lf 15195231821))) (node (node (lf 27418236036) (lf 213369) (lf 27418236036) (lf 27418236036)) (node (lf 48064147) (lf 16520352668712) (lf 48064147) (lf 48064147)) (node (lf 14390073069712) (lf 7331424369671176) (lf 14390073069712) (lf 14390073069712)) (lf 15195757105)) (node (node (lf 47524499) (lf 32263430184) (lf 47524499) (lf 47524499)) (node (lf 50157211) (lf 28355616776) (lf 50157211) (lf 50157211)) (node (lf 113363) (lf 6626091413294116) (lf 113363) (lf 113363)) (lf 13237654830239832)) (node (node (lf 30783396517) (lf 23097004060) (lf 30783396517) (lf 30783396517)) (node (lf 28642216581) (lf 15349719791654) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 17617462523942) (lf 30722629) (lf 30722629)) (lf 8989227831901374))) (node (node (node (lf 3936775) (lf 216399) (lf 3936775) (lf 3936775)) (node (lf 8468059663) (lf 17349552955420) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732878) (lf 16798749354088) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408718029) (lf 17617736727612) (lf 32408718029) (lf 32408718029))) (node (node (lf 23526186631) (lf 215423) (lf 23526186631) (lf 23526186631)) (node (lf 10844766129637396) (lf 17340426141740) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 29718055573) (lf 11701382566926) (lf 29718055573) (lf 29718055573)) (lf 34557255377)) (node (node (lf 48053911) (lf 19337852944) (lf 48053911) (lf 48053911)) (node (lf 32799261) (lf 29967802382) (lf 32799261) (lf 32799261)) (node (lf 25475661) (lf 12254091698212) (lf 25475661) (lf 25475661)) (lf 66975467)) (node (node (lf 12530342511750) (lf 14179318126620) (lf 12530342511750) (lf 12530342511750)) (node (lf 14112034373) (lf 15349989276714) (lf 14112034373) (lf 14112034373)) (node (lf 27577895) (lf 8175716430542890) (lf 27577895) (lf 27577895)) (lf 200969))) (node (node (node (lf 9808650761) (lf 213345) (lf 9808650761) (lf 9808650761)) (node (lf 13080233331854) (lf 11978420542494) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040393805) (lf 11288260397064) (lf 13040393805) (lf 13040393805)) (node (lf 17075330639) (lf 17620153180222) (lf 17075330639) (lf 17075330639))) (node (node (lf 7259959083474566) (lf 23128201244) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 93751) (lf 8882978632556596) (lf 93751) (lf 93751)) (node (lf 114393) (lf 6274108103346196) (lf 114393) (lf 114393)) (lf 65922739)) (node (node (lf 81439) (lf 10877029858320) (lf 81439) (lf 81439)) (node (lf 17062194735) (lf 29969375252) (lf 17062194735) (lf 17062194735)) (node (lf 114383) (lf 7331290688813092) (lf 114383) (lf 114383)) (lf 34023004861)) (node (node (lf 10421727417093128) (lf 12531118139420) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 31325523593) (lf 28369254448) (lf 31325523593) (lf 31325523593)) (node (lf 16270021193) (lf 13080607614000) (lf 16270021193) (lf 16270021193)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 202035) (lf 99973) (lf 99973)) (node (lf 8200149541) (lf 26868748316) (lf 8200149541) (lf 8200149541)) (node (lf 53843595) (lf 34418287666) (lf 53843595) (lf 53843595)) (node (lf 28087851) (lf 15969252575280) (lf 28087851) (lf 28087851))) (node (node (lf 104075) (lf 197999) (lf 104075) (lf 104075)) (node (lf 29647401) (lf 14042147085352) (lf 29647401) (lf 29647401)) (node (lf 6056785156821782544) (lf 14311925768200) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 34288291535) (lf 17624191786092) (lf 34288291535) (lf 34288291535))) (node (node (lf 39660179) (lf 42790940) (lf 39660179) (lf 39660179)) (node (lf 93877) (lf 17483234328660) (lf 93877) (lf 93877)) (node (lf 31765065) (lf 8315763772384276) (lf 31765065) (lf 31765065)) (lf 17350251358388)) (node (node (lf 84643) (lf 11978407427100) (lf 84643) (lf 84643)) (node (lf 102083) (lf 15972892200996) (lf 102083) (lf 102083)) (node (lf 120483) (lf 17624172911652) (lf 120483) (lf 120483)) (lf 13449173917023294))) (node (node (node (lf 18106885) (lf 200005) (lf 18106885) (lf 18106885)) (node (lf 8468586027) (lf 17344989535260) (lf 8468586027) (lf 8468586027)) (node (lf 62235341) (lf 16385215880254) (lf 62235341) (lf 62235341)) (node (lf 15195216429) (lf 8316454993688626) (lf 15195216429) (lf 15195216429))) (node (node (lf 27425579140) (lf 219513) (lf 27425579140) (lf 27425579140)) (node (lf 92725) (lf 32241664040) (lf 92725) (lf 92725)) (node (lf 43603) (lf 8317823746088968) (lf 43603) (lf 43603)) (lf 15195230801)) (node (node (lf 55913093) (lf 26894712904) (lf 55913093) (lf 55913093)) (node (lf 13081980261530) (lf 15349980363784) (lf 13081980261530) (lf 13081980261530)) (node (lf 114379) (lf 17614509198372) (lf 114379) (lf 114379)) (lf 25854794059864)) (node (node (lf 15692243223684) (lf 27400359964) (lf 15692243223684) (lf 15692243223684)) (node (lf 8036632797480068) (lf 15972892725286) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 12942094393386) (lf 64344805) (lf 64344805)) (lf 67501308))) (node (node (node (lf 18632199) (lf 211285) (lf 18632199) (lf 18632199)) (node (lf 5444222897855681550) (lf 17488603052060) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28105873039) (lf 16799283079276) (lf 28105873039) (lf 28105873039)) (node (lf 32408705709) (lf 17618542037052) (lf 32408705709) (lf 32408705709))) (node (node (lf 27829019279) (lf 21915252752) (lf 27829019279) (lf 27829019279)) (node (lf 64318131) (lf 7473266470984750) (lf 64318131) (lf 64318131)) (node (lf 7755433910044820) (lf 14312731074574) (lf 7755433910044820) (lf 7755433910044820)) (lf 34557252305)) (node (node (lf 76425) (lf 12526286288912) (lf 76425) (lf 76425)) (node (lf 66419381) (lf 15350787246094) (lf 66419381) (lf 66419381)) (node (lf 32815701) (lf 14315683864612) (lf 32815701) (lf 32815701)) (lf 129661)) (node (node (lf 8104935922943110) (lf 23116929052) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14116229701) (lf 15352405205034) (lf 14116229701) (lf 14116229701)) (node (lf 62771943) (lf 17617463572522) (lf 62771943) (lf 62771943)) (lf 197903))) (node (node (node (lf 9293627406684678) (lf 220075) (lf 9293627406684678) (lf 9293627406684678)) (node (lf 16380782791822) (lf 8458014432464926) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187877449) (lf 8174062599686152) (lf 15187877449) (lf 15187877449)) (node (lf 17074802223) (lf 8390123883911230) (lf 17074802223) (lf 17074802223))) (node (node (lf 6581132809) (lf 24201947164) (lf 6581132809) (lf 6581132809)) (node (lf 10911423350197270) (lf 17479207796790) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 108231) (lf 8596276678510612) (lf 108231) (lf 108231)) (lf 16271074869)) (node (node (lf 25677344399) (lf 19352539152) (lf 25677344399) (lf 25677344399)) (node (lf 66944695) (lf 16246155302932) (lf 66944695) (lf 66944695)) (node (lf 52837) (lf 8597928093448228) (lf 52837) (lf 52837)) (lf 34560400093)) (node (node (lf 5372023466279846922) (lf 24184383516) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31329718981) (lf 29981968432) (lf 31329718981) (lf 31329718981)) (node (lf 6489413298765219880) (lf 13081949796400) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 207143)))) (node (node (node (node (lf 75403) (lf 220469) (lf 75403) (lf 75403)) (node (lf 10562741395806762) (lf 17481623703580) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 105037) (lf 15972898492476) (lf 105037) (lf 105037)) (node (lf 62248619) (lf 16245742149680) (lf 62248619) (lf 62248619))) (node (node (lf 45425291) (lf 209263) (lf 45425291) (lf 45425291)) (node (lf 91699) (lf 17478134029352) (lf 91699) (lf 91699)) (node (lf 32401366729) (lf 34395414536) (lf 32401366729) (lf 32401366729)) (lf 8953355324476590)) (node (node (lf 47003283) (lf 34134096924) (lf 47003283) (lf 47003283)) (node (lf 50166427) (lf 34124394592) (lf 50166427) (lf 50166427)) (node (lf 47699) (lf 8597925945964564) (lf 47699) (lf 47699)) (lf 31254071)) (node (node (lf 84517) (lf 14039999593500) (lf 84517) (lf 84517)) (node (lf 5840188786643076100) (lf 16795915315236) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117349) (lf 12941557522470) (lf 117349) (lf 117349)) (lf 34560931519))) (node (node (node (lf 51712645) (lf 211273) (lf 51712645) (lf 51712645)) (node (lf 6589009423) (lf 28485658652) (lf 6589009423) (lf 6589009423)) (node (lf 62241485) (lf 16247778498628) (lf 62241485) (lf 62241485)) (node (lf 6561611630827837484) (lf 8317004749506610) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 4865508142411944966) (lf 211325) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 7126927893) (lf 32243769384) (lf 7126927893) (lf 7126927893)) (node (lf 108179) (lf 8601222870259720) (lf 108179) (lf 108179)) (lf 12955629021876272)) (node (node (lf 14433815) (lf 28505325652) (lf 14433815) (lf 14433815)) (node (lf 17205148865690) (lf 15972884860936) (lf 17205148865690) (lf 17205148865690)) (node (lf 128723) (lf 6696735035905060) (lf 128723) (lf 128723)) (lf 32831083)) (node (node (lf 5298136284355380230) (lf 32241635356) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 54366919) (lf 16795915839526) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 15965762904106) (lf 62245573) (lf 62245573)) (lf 201607))) (node (node (node (lf 52236935) (lf 221525) (lf 52236935) (lf 52236935)) (node (lf 32123999911) (lf 14589757509662) (lf 32123999911) (lf 32123999911)) (node (lf 32132402831) (lf 34423809652) (lf 32132402831) (lf 32132402831)) (node (lf 34019318445) (lf 8319479992864828) (lf 34019318445) (lf 34019318445))) (node (node (lf 23529856647) (lf 21915287568) (lf 23529856647) (lf 23529856647)) (node (lf 49638037) (lf 23385391150) (lf 49638037) (lf 49638037)) (node (lf 45639) (lf 7331287736023054) (lf 45639) (lf 45639)) (lf 17624595026128)) (node (node (lf 79387) (lf 14587878455312) (lf 79387) (lf 79387)) (node (lf 97855) (lf 16385203297294) (lf 97855) (lf 97855)) (node (lf 58043085) (lf 16789594464292) (lf 58043085) (lf 58043085)) (lf 13378667733366844)) (node (node (lf 6587436553) (lf 13767268129820) (lf 6587436553) (lf 6587436553)) (node (lf 5912387943877872708) (lf 16247771682858) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64872167) (lf 17618537318442) (lf 64872167) (lf 64872167)) (lf 202005))) (node (node (node (lf 52761223) (lf 204131) (lf 52761223) (lf 52761223)) (node (lf 12869161) (lf 14177450105886) (lf 12869161) (lf 12869161)) (node (lf 15187877393) (lf 6626087655197704) (lf 15187877393) (lf 15187877393)) (node (lf 6597710727469374510) (lf 8319482677219408) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 12853769) (lf 27431573532) (lf 12853769) (lf 12853769)) (node (lf 50163379) (lf 17481623715912) (lf 50163379) (lf 50163379)) (node (lf 126687) (lf 6626364143719444) (lf 126687) (lf 126687)) (lf 16271059509)) (node (node (lf 15281266961550) (lf 6415532250651664) (lf 15281266961550) (lf 15281266961550)) (node (lf 25683648159) (lf 15346766466084) (lf 25683648159) (lf 25683648159)) (node (lf 6381115388755739682) (lf 7331840444631076) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34021431997)) (node (node (lf 45438603) (lf 17478939338780) (lf 45438603) (lf 45438603)) (node (lf 31327621769) (lf 31197024304) (lf 31327621769) (lf 31327621769)) (node (lf 16524007557320) (lf 16243057784880) (lf 16524007557320) (lf 16524007557320)) (lf 199979))))) (node (node (node (node (node (lf 9733) (lf 210223) (lf 9733) (lf 9733)) (node (lf 88621) (lf 24452819996) (lf 88621) (lf 88621)) (node (lf 8177644761352328) (lf 32804497456) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32273451208) (lf 14319173532720) (lf 32273451208) (lf 32273451208))) (node (node (lf 13763258682500) (lf 207209) (lf 13763258682500) (lf 13763258682500)) (node (lf 15179472401) (lf 21237907486) (lf 15179472401) (lf 15179472401)) (node (lf 13040392721) (lf 6626362533106696) (lf 13040392721) (lf 13040392721)) (node (lf 32409243343) (lf 17624184446032) (lf 32409243343) (lf 32409243343))) (node (node (lf 54862479) (lf 28496930844) (lf 54862479) (lf 54862479)) (node (lf 50163351) (lf 8951426721556558) (lf 50163351) (lf 50163351)) (node (lf 8670640303869078) (lf 13076581081108) (lf 8670640303869078) (lf 8670640303869078)) (lf 34021427893)) (node (node (lf 14865) (lf 14587881629712) (lf 14865) (lf 14865)) (node (lf 16546353) (lf 14523743364132) (lf 16546353) (lf 16546353)) (node (lf 117411) (lf 8317827504185380) (lf 117411) (lf 117411)) (lf 9024618900863164))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62216875) (lf 27411912732) (lf 62216875) (lf 62216875)) (node (lf 54893259) (lf 34415147068) (lf 54893259) (lf 54893259)) (node (lf 61707947) (lf 16798721298480) (lf 61707947) (lf 61707947))) (node (node (lf 53828241) (lf 219505) (lf 53828241) (lf 53828241)) (node (lf 24609384083) (lf 27405621288) (lf 24609384083) (lf 24609384083)) (node (lf 32401365649) (lf 8175711867140104) (lf 32401365649) (lf 32401365649)) (lf 123505)) (node (node (lf 9714463872918532) (lf 26213924894) (lf 9714463872918532) (lf 9714463872918532)) (node (lf 49632923) (lf 15346759126024) (lf 49632923) (lf 49632923)) (node (lf 63003) (lf 8601224480872468) (lf 63003) (lf 63003)) (lf 66973367)) (node (node (lf 5263725831013024772) (lf 21237873692) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791799493) (lf 15347303863334) (lf 30791799493) (lf 30791799493)) (node (lf 30726757) (lf 8175715893671974) (lf 30726757) (lf 30726757)) (lf 9024756340341950))) (node (node (node (lf 51718789) (lf 216397) (lf 51718789) (lf 51718789)) (node (lf 8468059687) (lf 33855422492) (lf 8468059687) (lf 8468059687)) (node (lf 14918913551) (lf 16248993536104) (lf 14918913551) (lf 14918913551)) (node (lf 34019333805) (lf 17624981891122) (lf 34019333805) (lf 34019333805))) (node (node (lf 23526186635) (lf 210303) (lf 23526186635) (lf 23526186635)) (node (lf 15719492117) (lf 14179322862636) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523092) (lf 17614234994702) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32409246417)) (node (node (lf 41758355) (lf 34134096992) (lf 41758355) (lf 41758355)) (node (lf 32799285) (lf 15346760698894) (lf 32799285) (lf 32799285)) (node (lf 8811378329097370) (lf 8385584908751908) (lf 8811378329097370) (lf 8811378329097370)) (lf 66451179)) (node (node (lf 31052357287) (lf 12530044393500) (lf 31052357287) (lf 31052357287)) (node (lf 60657287) (lf 14525087119402) (lf 60657287) (lf 60657287)) (node (lf 8601235784829092) (lf 8315766725174314) (lf 8601235784829092) (lf 8601235784829092)) (lf 209815))) (node (node (node (lf 52252295) (lf 210267) (lf 52252295) (lf 52252295)) (node (lf 32128196263) (lf 11840981587998) (lf 32128196263) (lf 32128196263)) (node (lf 8389164117101710) (lf 7328538151626760) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8882779749193900) (lf 17623910766652) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 7258857692533894) (lf 26213891100) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25414683285) (lf 24190697524) (lf 25414683285) (lf 25414683285)) (node (lf 60951) (lf 17623361835022) (lf 60951) (lf 60951)) (lf 64349875)) (node (node (lf 79499) (lf 17474107488272) (lf 79499) (lf 79499)) (node (lf 33324591) (lf 14522665423892) (lf 33324591) (lf 33324591)) (node (lf 48719) (lf 8597240898675748) (lf 48719) (lf 48719)) (lf 34560407229)) (node (node (lf 14103628297) (lf 23385365532) (lf 14103628297) (lf 14103628297)) (node (lf 27030030985) (lf 34415137834) (lf 27030030985) (lf 27030030985)) (node (lf 8671741968485542) (lf 8601227433662506) (lf 8671741968485542) (lf 8671741968485542)) (lf 202021)))) (node (node (node (node (lf 71301) (lf 203057) (lf 71301) (lf 71301)) (node (lf 8199099941) (lf 14045636759580) (lf 8199099941) (lf 8199099941)) (node (lf 20223499) (lf 15350796683314) (lf 20223499) (lf 20223499)) (node (lf 28628555) (lf 16793084132400) (lf 28628555) (lf 28628555))) (node (node (lf 73355) (lf 203117) (lf 73355) (lf 73355)) (node (lf 29647405) (lf 17338547105822) (lf 29647405) (lf 29647405)) (node (lf 15187874321) (lf 12937530990600) (lf 15187874321) (lf 15187874321)) (node (lf 32409231023) (lf 17623922301032) (lf 32409231023) (lf 32409231023))) (node (node (lf 7088659) (lf 25200156) (lf 7088659) (lf 7088659)) (node (lf 33201942195) (lf 17482429022286) (lf 33201942195) (lf 33201942195)) (node (lf 31765077) (lf 34398560276) (lf 31765077) (lf 31765077)) (lf 17350255036596)) (node (node (lf 20003) (lf 17474107523088) (lf 20003) (lf 20003)) (node (lf 42965956656) (lf 15349987703844) (lf 42965956656) (lf 42965956656)) (node (lf 118435) (lf 17623367602212) (lf 118435) (lf 118435)) (lf 130687))) (node (node (node (lf 18092549) (lf 219457) (lf 18092549) (lf 18092549)) (node (lf 16243074880676) (lf 27674057756) (lf 16243074880676) (lf 16243074880676)) (node (lf 31864494789) (lf 15352410447934) (lf 31864494789) (lf 31864494789)) (node (lf 15195228749) (lf 34421659696) (lf 15195228749) (lf 15195228749))) (node (node (lf 14041896522884) (lf 214393) (lf 14041896522884) (lf 14041896522884)) (node (lf 63794867) (lf 17482429013032) (lf 63794867) (lf 63794867)) (node (lf 16520780028048) (lf 17617723096072) (lf 16520780028048) (lf 16520780028048)) (lf 15195755089)) (node (node (lf 55913107) (lf 34142485544) (lf 55913107) (lf 55913107)) (node (lf 65896107) (lf 29966229512) (lf 65896107) (lf 65896107)) (node (lf 113355) (lf 7329778860313636) (lf 113355) (lf 113355)) (lf 25854794590312)) (node (node (lf 12392634598532) (lf 23365963804) (lf 12392634598532) (lf 12392634598532)) (node (lf 7473132551373956) (lf 15349988228134) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 17617730960422) (lf 30722597) (lf 30722597)) (lf 34560932593))) (node (node (node (lf 10228231) (lf 218447) (lf 10228231) (lf 10228231)) (node (lf 14914706987) (lf 17486992433180) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485730830) (lf 34420663912) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408717997) (lf 7331843665856572) (lf 32408717997) (lf 32408717997))) (node (node (lf 27821153927) (lf 217471) (lf 27821153927) (lf 27821153927)) (node (lf 49638067) (lf 17477865619500) (lf 49638067) (lf 49638067)) (node (lf 32941386389) (lf 6626363338413070) (lf 32941386389) (lf 32941386389)) (lf 34557254377)) (node (node (lf 48049799) (lf 11839088900112) (lf 48049799) (lf 48049799)) (node (lf 16793233949) (lf 14525079779342) (lf 16793233949) (lf 16793233949)) (node (lf 32817757) (lf 12941289087012) (lf 32817757) (lf 32817757)) (lf 130811)) (node (node (lf 15829952974498) (lf 14591636559900) (lf 15829952974498) (lf 15829952974498)) (node (lf 9816541705) (lf 14526160865322) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 8316453919946794) (lf 29150759) (lf 29150759)) (lf 201993))) (node (node (node (lf 9291425160367108) (lf 215393) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 16380782793894) (lf 12390737405982) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187877453) (lf 6625950216243208) (lf 15187877453) (lf 15187877453)) (node (lf 17075330607) (lf 8319480261300286) (lf 17075330607) (lf 17075330607))) (node (node (lf 7259959083209862) (lf 26217568284) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8470160935) (lf 14180665039926) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 6625951826855956) (lf 111303) (lf 111303)) (lf 8813030826419378)) (node (node (lf 16530959) (lf 11976528384016) (lf 16530959) (lf 16530959)) (node (lf 17062194719) (lf 15350788818964) (lf 17062194719) (lf 17062194719)) (node (lf 130783) (lf 8175715625236516) (lf 130783) (lf 130783)) (lf 34560404205)) (node (node (lf 87595) (lf 14042952394780) (lf 87595) (lf 87595)) (node (lf 29180138181) (lf 29979867184) (lf 29180138181) (lf 29180138181)) (node (lf 16270021161) (lf 16241715602480) (lf 16270021161) (lf 16270021161)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 205107) (lf 71303) (lf 71303)) (node (lf 14642600485) (lf 16519547359260) (lf 14642600485) (lf 14642600485)) (node (lf 61710027) (lf 15349993995324) (lf 61710027) (lf 61710027)) (node (lf 62773995) (lf 16244131530800) (lf 62773995) (lf 62773995))) (node (node (lf 44899979) (lf 201071) (lf 44899979) (lf 44899979)) (node (lf 15179469329) (lf 14179586563112) (lf 15179469329) (lf 15179469329)) (node (lf 28105874121) (lf 15961199501320) (lf 28105874121) (lf 28105874121)) (node (lf 34288291503) (lf 17624997095532) (lf 34288291503) (lf 34288291503))) (node (node (lf 40708755) (lf 51179548) (lf 40708755) (lf 40708755)) (node (lf 93364) (lf 16521160089684) (lf 93364) (lf 93364)) (node (lf 56994505) (lf 8597238751192084) (lf 56994505) (lf 56994505)) (lf 126583)) (node (node (lf 85667) (lf 12390725860380) (lf 85667) (lf 85667)) (node (lf 104131) (lf 16246159497252) (lf 104131) (lf 104131)) (node (lf 124611) (lf 17624978221092) (lf 124611) (lf 124611)) (lf 13449173914926142))) (node (node (node (lf 70277) (lf 202053) (lf 70277) (lf 70277)) (node (lf 6589011471) (lf 17482429013020) (lf 6589011471) (lf 6589011471)) (node (lf 31867640517) (lf 34415148094) (lf 31867640517) (lf 31867640517)) (node (lf 16805829165) (lf 8597929972496434) (lf 16805829165) (lf 16805829165))) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (node (lf 8201201189) (lf 31506472) (lf 8201201189) (lf 8201201189)) (node (lf 109267) (lf 8388192490790920) (lf 109267) (lf 109267)) (lf 15195230769)) (node (node (lf 55929493) (lf 27431583820) (lf 55929493) (lf 55929493)) (node (lf 17205419926698) (lf 15350785673224) (lf 17205419926698) (lf 17205419926698)) (node (lf 128735) (lf 11704335356964) (lf 128735) (lf 128735)) (lf 128635)) (node (node (lf 8034429470852228) (lf 27669319708) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 101959) (lf 16246160021542) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 13079533871146) (lf 61196997) (lf 61196997)) (lf 67501296))) (node (node (node (lf 37556871) (lf 212309) (lf 37556871) (lf 37556871)) (node (lf 5444222897855679502) (lf 11978407432222) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32132931215) (lf 16799286225004) (lf 32132931215) (lf 32132931215)) (node (lf 34019330765) (lf 8177093236006972) (lf 34019330765) (lf 34019330765))) (node (node (lf 23529856651) (lf 19344930832) (lf 23529856651) (lf 23529856651)) (node (lf 32930883237) (lf 14591908161582) (lf 32930883237) (lf 32930883237)) (node (lf 8600134121530516) (lf 16236883763214) (lf 8600134121530516) (lf 8600134121530516)) (lf 17624595028200)) (node (node (lf 111253) (lf 13763241588752) (lf 111253) (lf 111253)) (node (lf 66419373) (lf 15352397864974) (lf 66419373) (lf 66419373)) (node (lf 24422941) (lf 15964957597732) (lf 24422941) (lf 24422941)) (lf 16807942749)) (node (node (lf 6587436581) (lf 17340426115100) (lf 6587436581) (lf 6587436581)) (node (lf 11964549641) (lf 15971283161130) (lf 11964549641) (lf 11964549641)) (node (lf 64869095) (lf 8316591358901290) (lf 64869095) (lf 64869095)) (lf 203023))) (node (node (node (lf 9293627406684676) (lf 197987) (lf 9293627406684676) (lf 9293627406684676)) (node (lf 6589012521) (lf 13765133242398) (lf 6589012521) (lf 6589012521)) (node (lf 10892382737) (lf 8314800089090056) (lf 10892382737) (lf 10892382737)) (node (lf 17074789935) (lf 17624985036862) (lf 17074789935) (lf 17074789935))) (node (node (lf 12853775) (lf 24470383644) (lf 12853775) (lf 12853775)) (node (lf 10915272581735462) (lf 7262026287585352) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 126675) (lf 17614236567572) (lf 126675) (lf 126675)) (lf 16808995413)) (node (node (lf 15277104901262) (lf 16512031150096) (lf 15277104901262) (lf 15277104901262)) (node (lf 50159263) (lf 16247765915668) (lf 50159263) (lf 50159263)) (node (lf 54885) (lf 17617461999652) (lf 54885) (lf 54885)) (lf 34560400061)) (node (node (lf 45963947) (lf 16516862994460) (lf 45963947) (lf 45963947)) (node (lf 31325522569) (lf 28374507568) (lf 31325522569) (lf 31325522569)) (node (lf 6489131342348980264) (lf 13494268229680) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 208167)))) (node (node (node (node (lf 83595) (lf 210231) (lf 83595) (lf 83595)) (node (lf 25412589221) (lf 14183613110300) (lf 25412589221) (lf 25412589221)) (node (lf 14651005509) (lf 16246165788732) (lf 14651005509) (lf 14651005509)) (node (lf 65920747) (lf 16383181627440) (lf 65920747) (lf 65920747))) (node (node (lf 53813899) (lf 211313) (lf 53813899) (lf 53813899)) (node (lf 10770135703634962) (lf 14595394670632) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 28105872017) (lf 7330599735944200) (lf 28105872017) (lf 28105872017)) (lf 8460704723606702)) (node (node (lf 7400970914441363) (lf 34142485532) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 65896125) (lf 17349552959600) (lf 65896125) (lf 65896125)) (node (lf 47691) (lf 17617457805332) (lf 47691) (lf 47691)) (lf 33353271)) (node (node (lf 7125357093) (lf 14177439071260) (lf 7125357093) (lf 7125357093)) (node (lf 5840189336398889988) (lf 16797525927972) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28627557) (lf 13078997000230) (lf 28627557) (lf 28627557)) (lf 34560929471))) (node (node (node (lf 76421) (lf 213321) (lf 76421) (lf 76421)) (node (lf 14911036967) (lf 17345794844700) (lf 14911036967) (lf 14911036967)) (node (lf 8318658068976836) (lf 16797534316612) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34020383467) (lf 8599304362041394) (lf 34020383467) (lf 34020383467))) (node (node (lf 4866635141830415366) (lf 212349) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 15717393957) (lf 17486992433192) (lf 15717393957) (lf 15717393957)) (node (lf 109141) (lf 17623897135112) (lf 109141) (lf 109141)) (lf 12955629020815408)) (node (node (lf 77459) (lf 42791008) (lf 77459) (lf 77459)) (node (lf 17205417301146) (lf 16247762769928) (lf 17205417301146) (lf 17205417301146)) (node (lf 108187) (lf 6907841270010916) (lf 108187) (lf 108187)) (lf 33355379)) (node (node (lf 5299825684777029154) (lf 31477788) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 60658375) (lf 34418281510) (lf 60658375) (lf 60658375)) (node (lf 62245541) (lf 16240641859626) (lf 62245541) (lf 62245541)) (lf 201987))) (node (node (node (lf 39657095) (lf 210263) (lf 39657095) (lf 39657095)) (node (lf 25681548943) (lf 21231587358) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252632262) (lf 34423815796) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8882986311862476) (lf 8389848737566780) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 27824823943) (lf 19352552976) (lf 27824823943) (lf 27824823943)) (node (lf 64322229) (lf 17478134054958) (lf 64322229) (lf 64322229)) (node (lf 61017) (lf 8175712672446478) (lf 61017) (lf 61017)) (lf 17624594501840)) (node (node (lf 41760403) (lf 19352533008) (lf 41760403) (lf 41760403)) (node (lf 16543279) (lf 16795909548046) (lf 16543279) (lf 16543279)) (node (lf 66435797) (lf 34402754596) (lf 66435797) (lf 66435797)) (lf 13378667731269692)) (node (node (lf 14105727527) (lf 14042147085340) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877872648) (lf 16383600024618) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 8177090820087850) (lf 62770887) (lf 62770887)) (lf 205077))) (node (node (node (lf 38081157) (lf 209251) (lf 38081157) (lf 38081157)) (node (lf 6589010449) (lf 14589760677918) (lf 6589010449) (lf 6589010449)) (node (lf 13040392777) (lf 7329775102217224) (lf 13040392777) (lf 13040392777)) (node (lf 34288819947) (lf 8389851421921360) (lf 34288819947) (lf 34288819947))) (node (node (lf 21242377) (lf 27669317148) (lf 21242377) (lf 21242377)) (node (lf 48064167) (lf 14183617829964) (lf 48064167) (lf 48064167)) (node (lf 114327) (lf 8315214016566292) (lf 114327) (lf 114327)) (lf 16807930421)) (node (node (lf 7824008685366414) (lf 11976541494288) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275684015) (lf 14522669618212) (lf 34275684015) (lf 34275684015)) (node (lf 118501) (lf 8176265381054500) (lf 118501) (lf 118501)) (lf 34021423805)) (node (node (lf 61692587) (lf 13768341875740) (lf 61692587) (lf 61692587)) (node (lf 31329718921) (lf 31730751536) (lf 31329718921) (lf 31329718921)) (node (lf 32273452260) (lf 16380497262640) (lf 32273452260) (lf 32273452260)) (lf 203051))))) (node (node (node (node (node (lf 5639) (lf 216367) (lf 5639) (lf 5639)) (node (lf 6588487205) (lf 16517131430940) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701663880) (lf 32807643184) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 120427) (lf 15968447265840) (lf 120427) (lf 120427))) (node (node (lf 71179) (lf 209257) (lf 71179) (lf 71179)) (node (lf 12868137) (lf 17338547093534) (lf 12868137) (lf 12868137)) (node (lf 15187876369) (lf 7330049980126216) (lf 15187876369) (lf 15187876369)) (node (lf 32409243311) (lf 17624989755472) (lf 32409243311) (lf 32409243311))) (node (node (lf 28089589385) (lf 28505319452) (lf 28089589385) (lf 28089589385)) (node (lf 64847543) (lf 16520352677966) (lf 64847543) (lf 64847543)) (node (lf 111193) (lf 15962810114068) (lf 111193) (lf 111193)) (lf 34021419701)) (node (node (lf 49693) (lf 16512031178768) (lf 49693) (lf 49693)) (node (lf 32317) (lf 15348377084964) (lf 32317) (lf 32317)) (node (lf 120551) (lf 8599302482993188) (lf 120551) (lf 120551)) (lf 9024618898766012))) (node (node (node (lf 68101) (lf 211265) (lf 68101) (lf 68101)) (node (lf 49633957) (lf 17344721098780) (lf 49633957) (lf 49633957)) (node (lf 31863445189) (lf 34409070140) (lf 31863445189) (lf 31863445189)) (node (lf 8812479994762410) (lf 34420609072) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 53828229) (lf 203659) (lf 53828229) (lf 53828229)) (node (lf 47539859) (lf 16520084232232) (lf 47539859) (lf 47539859)) (node (lf 32401363601) (lf 8316449356544008) (lf 32401363601) (lf 32401363601)) (lf 15195757161)) (node (node (lf 4974933053048890372) (lf 42778664) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 65895083) (lf 14522662278152) (lf 65895083) (lf 65895083)) (node (lf 6237280849675981850) (lf 17624974026772) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 64868023)) (node (node (lf 5263726380768838660) (lf 17338547059740) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 28641168005) (lf 29974093862) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 8316453383075878) (lf 28625477) (lf 28625477)) (lf 9024756338244798))) (node (node (node (lf 51726981) (lf 210255) (lf 51726981) (lf 51726981)) (node (lf 6319525391) (lf 34124382236) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732934) (lf 16386429344872) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31871310509) (lf 8175856285416508) (lf 31871310509) (lf 31871310509))) (node (node (lf 27821153931) (lf 211867) (lf 27821153931) (lf 27821153931)) (node (lf 15717386773) (lf 8458428628376620) (lf 15717386773) (lf 15717386773)) (node (lf 29181184661) (lf 6626088460504078) (lf 29181184661) (lf 29181184661)) (lf 34557255401)) (node (node (lf 48049811) (lf 34142485600) (lf 48049811) (lf 48049811)) (node (lf 16013853) (lf 14522663851022) (lf 16013853) (lf 16013853)) (node (lf 113245) (lf 8596691142857764) (lf 113245) (lf 113245)) (lf 129787)) (node (node (lf 31050256007) (lf 13766999693340) (lf 31050256007) (lf 31050256007)) (node (lf 8106588688450694) (lf 15349720840234) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 118375) (lf 6909079025907754) (lf 118375) (lf 118375)) (lf 220075))) (node (node (node (lf 6977933276680327) (lf 207763) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123997839) (lf 6345165384997918) (lf 32123997839) (lf 32123997839)) (node (lf 107089) (lf 5851894024521736) (lf 107089) (lf 107089)) (node (lf 8882986310277292) (lf 17624179203132) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 7259957204161670) (lf 42749980) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32930876053) (lf 17478939361332) (lf 32930876053) (lf 32930876053)) (node (lf 6165082517612825622) (lf 5992633124538388) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 65924851)) (node (node (lf 16005653) (lf 10877015178256) (lf 16005653) (lf 16005653)) (node (lf 33324575) (lf 15347299144724) (lf 33324575) (lf 33324575)) (node (lf 65119) (lf 17616119817252) (lf 65119) (lf 65119)) (lf 34023009005)) (node (node (lf 14105727497) (lf 17340694551580) (lf 14105727497) (lf 14105727497)) (node (lf 31327621831) (lf 34418283562) (lf 31327621831) (lf 31327621831)) (node (lf 119401) (lf 17623906048042) (lf 119401) (lf 119401)) (lf 204069)))) (node (node (node (node (lf 75397) (lf 208177) (lf 75397) (lf 75397)) (node (lf 14641550885) (lf 14183076237340) (lf 14641550885) (lf 14641550885)) (node (lf 54368971) (lf 16247773780018) (lf 54368971) (lf 54368971)) (node (lf 28628523) (lf 34409577520) (lf 28628523) (lf 28628523))) (node (node (lf 79499) (lf 207213) (lf 79499) (lf 79499)) (node (lf 15179471377) (lf 23110637608) (lf 15179471377) (lf 15179471377)) (node (lf 15192072721) (lf 13074970468360) (lf 15192072721) (lf 15192072721)) (node (lf 34288293583) (lf 17624190737512) (lf 34288293583) (lf 34288293583))) (node (node (lf 13380115) (lf 51167260) (lf 13380115) (lf 13380115)) (node (lf 33201942183) (lf 16521157984340) (lf 33201942183) (lf 33201942183)) (node (lf 25473609) (lf 6626913899537428) (lf 25473609) (lf 25473609)) (lf 17350255028404)) (node (node (lf 22051) (lf 21216902172) (lf 22051) (lf 22051)) (node (lf 35395) (lf 15350793013284) (lf 35395) (lf 35395)) (node (lf 124651) (lf 8601226628356132) (lf 124651) (lf 124651)) (lf 17076903487))) (node (node (node (lf 9710085) (lf 220481) (lf 9710085) (lf 9710085)) (node (lf 89647) (lf 16520352668700) (lf 89647) (lf 89647)) (node (lf 54893253) (lf 15972899016766) (lf 54893253) (lf 54893253)) (node (lf 16806894157) (lf 34422185008) (lf 16806894157) (lf 16806894157))) (node (node (lf 27425579146) (lf 215971) (lf 27425579146) (lf 27425579146)) (node (lf 63792787) (lf 28479367208) (lf 63792787) (lf 63792787)) (node (lf 16520780026000) (lf 7331836686534664) (lf 16520780026000) (lf 16520780026000)) (lf 15195755057)) (node (node (lf 28635900563) (lf 23396663342) (lf 28635900563) (lf 28635900563)) (node (lf 47011483) (lf 14525078206472) (lf 47011483) (lf 47011483)) (node (lf 128733) (lf 8174203796737060) (lf 128733) (lf 128733)) (lf 25854794590296)) (node (node (lf 15692245060258) (lf 24172843036) (lf 15692245060258) (lf 15692245060258)) (node (lf 8036082504795268) (lf 15350793537574) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 8177090283216934) (lf 26511909) (lf 26511909)) (lf 34560669936))) (node (node (node (lf 10231303) (lf 201041) (lf 10231303) (lf 10231303)) (node (lf 14910510607) (lf 33855434780) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853350202382) (lf 34420670056) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34020383437) (lf 8176268602279996) (lf 34020383437) (lf 34020383437))) (node (node (lf 23529857679) (lf 219519) (lf 23529857679) (lf 23529857679)) (node (lf 47539877) (lf 12530323844142) (lf 47539877) (lf 47539877)) (node (lf 32939281045) (lf 17615040304142) (lf 32939281045) (lf 32939281045)) (lf 32408720081)) (node (node (lf 77461) (lf 11976528377872) (lf 77461) (lf 77461)) (node (lf 11126790996121628) (lf 15349713500174) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 25475613) (lf 13078728564772) (lf 25475613) (lf 25475613)) (lf 128755)) (node (node (lf 15828877395078) (lf 23110637596) (lf 15828877395078) (lf 15828877395078)) (node (lf 14114132549) (lf 15350794586154) (lf 14114132549) (lf 14114132549)) (node (lf 31247911) (lf 8386822664648746) (lf 31247911) (lf 31247911)) (lf 206089))) (node (node (node (lf 4758337232222555140) (lf 217441) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 16378768215182) (lf 12528176360478) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384785) (lf 6907425195051016) (lf 10892384785) (lf 10892384785)) (node (lf 15195741743) (lf 8389849006002238) (lf 15195741743) (lf 15195741743))) (node (node (lf 74257) (lf 23396637724) (lf 74257) (lf 74257)) (node (lf 7395364375) (lf 16517131452470) (lf 7395364375) (lf 7395364375)) (node (lf 126681) (lf 7329639273875476) (lf 126681) (lf 126681)) (lf 125557)) (node (node (lf 5155429569463331854) (lf 14038120550416) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50163375) (lf 15971277393940) (lf 50163375) (lf 50163375)) (node (lf 114335) (lf 8316453114640420) (lf 114335) (lf 114335)) (lf 34560404189)) (node (node (lf 10488109895271434) (lf 14180391872540) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 31327621829) (lf 29980392496) (lf 31327621829) (lf 31327621829)) (node (lf 15194165801) (lf 16791473513520) (lf 15194165801) (lf 15194165801)) (lf 200999)))) (node (node (node (node (lf 75399) (lf 208179) (lf 75399) (lf 75399)) (node (lf 14645748269) (lf 26875039772) (lf 14645748269) (lf 14645748269)) (node (lf 54367883) (lf 15352409923644) (lf 54367883) (lf 54367883)) (node (lf 65919723) (lf 34411153456) (lf 65919723) (lf 65919723))) (node (node (lf 53288587) (lf 205711) (lf 53288587) (lf 53288587)) (node (lf 29647377) (lf 23379074088) (lf 29647377) (lf 29647377)) (node (lf 32401366733) (lf 16236078456840) (lf 32401366733) (lf 32401366733)) (node (lf 34288279215) (lf 17624997619822) (lf 34288279215) (lf 34288279215))) (node (node (lf 47000211) (lf 33865660444) (lf 47000211) (lf 47000211)) (node (lf 50166451) (lf 8882982927523924) (lf 50166451) (lf 50166451)) (node (lf 111317) (lf 17616115622932) (lf 111317) (lf 111317)) (lf 33354359)) (node (node (lf 87715) (lf 12528165338140) (lf 87715) (lf 87715)) (node (lf 100933) (lf 16247770109988) (lf 100933) (lf 100933)) (node (lf 124579) (lf 6626366559638566) (lf 124579) (lf 124579)) (lf 13449173378055230))) (node (node (node (lf 39129733) (lf 206149) (lf 39129733) (lf 39129733)) (node (lf 14911036971) (lf 28479367196) (lf 14911036971) (lf 14911036971)) (node (lf 58038981) (lf 34418293822) (lf 58038981) (lf 58038981)) (node (lf 6561611630829422636) (lf 17617465669682) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 10611335695) (lf 199555) (lf 10611335695) (lf 10611335695)) (node (lf 8201201173) (lf 33855422504) (lf 8201201173) (lf 8201201173)) (node (lf 108227) (lf 8599298724896776) (lf 108227) (lf 108227)) (lf 15195218481)) (node (node (lf 14592727393412) (lf 27691630670) (lf 14592727393412) (lf 14592727393412)) (node (lf 17205419926682) (lf 14527762571272) (lf 17205419926682) (lf 17205419926682)) (node (lf 114331) (lf 6274522567693348) (lf 114331) (lf 114331)) (lf 33356411)) (node (node (lf 85543) (lf 28476198940) (lf 85543) (lf 85543)) (node (lf 20746823) (lf 16247770634278) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 13491852304426) (lf 61196965) (lf 61196965)) (lf 67500272))) (node (node (node (lf 39654023) (lf 217429) (lf 39654023) (lf 39654023)) (node (lf 25681548967) (lf 12528165343262) (lf 25681548967) (lf 25681548967)) (node (lf 32132404935) (lf 34421718636) (lf 32132404935) (lf 32132404935)) (node (lf 34019330733) (lf 8317830725410876) (lf 34019330733) (lf 34019330733))) (node (node (lf 27824823947) (lf 26210220048) (lf 27824823947) (lf 27824823947)) (node (lf 32930883221) (lf 8458841213675566) (lf 32930883221) (lf 32930883221)) (node (lf 8599858840176788) (lf 34396987406) (lf 8599858840176788) (lf 8599858840176788)) (lf 16593399697616)) (node (node (lf 111241) (lf 14038120544272) (lf 111241) (lf 111241)) (node (lf 34006723245) (lf 15972886433806) (lf 34006723245) (lf 34006723245)) (node (lf 32815693) (lf 16239836553252) (lf 32815693) (lf 32815693)) (lf 16807942717)) (node (node (lf 5513169417) (lf 17477865592860) (lf 5513169417) (lf 5513169417)) (node (lf 14112033289) (lf 15972893773866) (lf 14112033289) (lf 14112033289)) (node (lf 61198023) (lf 17617732009002) (lf 61198023) (lf 61198023)) (lf 206095))) (node (node (node (lf 38081159) (lf 200035) (lf 38081159) (lf 38081159)) (node (lf 12869165) (lf 14040004859934) (lf 12869165) (lf 12869165)) (node (lf 15192072783) (lf 17614233421832) (lf 15192072783) (lf 15192072783)) (node (lf 6597710796861000750) (lf 8317831799152708) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 21242383) (lf 26886311964) (lf 21242383) (lf 21242383)) (node (lf 10915272581735446) (lf 14045642004552) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 108183) (lf 8314939138657300) (lf 108183) (lf 108183)) (lf 16808995381)) (node (node (lf 15281266963606) (lf 11839102539792) (lf 15281266963606) (lf 15281266963606)) (node (lf 66944687) (lf 34415126548) (lf 66944687) (lf 66944687)) (node (lf 58981) (lf 8316590553594916) (lf 58981) (lf 58981)) (lf 34560391869)) (node (node (lf 23533541003) (lf 24190674972) (lf 23533541003) (lf 23533541003)) (node (lf 31329723081) (lf 29985120304) (lf 31329723081) (lf 31329723081)) (node (lf 32407670473) (lf 14318905096240) (lf 32407670473) (lf 32407670473)) (lf 216361)))) (node (node (node (node (lf 99979) (lf 214327) (lf 99979) (lf 99979)) (node (lf 45438629) (lf 14595931543580) (lf 45438629) (lf 45438629)) (node (lf 5984586550283113540) (lf 16247776401468) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 34414305328) (lf 62772939) (lf 62772939))) (node (node (lf 53828235) (lf 215409) (lf 53828235) (lf 53828235)) (node (lf 10774259140945442) (lf 16519547359272) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 32401366673) (lf 8315762161771528) (lf 32401366673) (lf 32401366673)) (lf 8953355324464302)) (node (node (lf 76309) (lf 21231584798) (lf 76309) (lf 76309)) (node (lf 49637035) (lf 15343537888264) (lf 49637035) (lf 49637035)) (node (lf 63069) (lf 17617726241812) (lf 63069) (lf 63069)) (lf 66973427)) (node (node (lf 13569905189) (lf 14589757504540) (lf 13569905189) (lf 13569905189)) (node (lf 5840189336935760900) (lf 34415134756) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 14315952300070) (lf 30724709) (lf 30724709)) (lf 34560925375))) (node (node (node (lf 84613) (lf 214345) (lf 84613) (lf 84613)) (node (lf 8468585999) (lf 17483234322460) (lf 8468585999) (lf 8468585999)) (node (lf 106063) (lf 34418296900) (lf 106063) (lf 106063)) (node (lf 32408721101) (lf 17620150034482) (lf 32408721101) (lf 32408721101))) (node (node (lf 4866635143709728266) (lf 213919) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 15717393941) (lf 11980299590700) (lf 15717393941) (lf 15717393941)) (node (lf 15725791765) (lf 17624970881032) (lf 15725791765) (lf 15725791765)) (lf 12955628752379952)) (node (node (lf 81559) (lf 51179616) (lf 81559) (lf 81559)) (node (lf 96829) (lf 16797518587912) (lf 96829) (lf 96829)) (node (lf 128715) (lf 7330053738222628) (lf 128715) (lf 128715)) (lf 33355371)) (node (node (lf 5299825134215644166) (lf 33855393820) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 52792967) (lf 28364529706) (lf 52792967) (lf 52792967)) (node (lf 64342725) (lf 16378081337386) (lf 64342725) (lf 64342725)) (lf 203659))) (node (node (node (lf 43851399) (lf 214359) (lf 43851399) (lf 43851399)) (node (lf 32128196267) (lf 16513910198302) (lf 32128196267) (lf 32128196267)) (node (lf 7825252091006094) (lf 6624438387743752) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8882986311862444) (lf 17623373893692) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 27829018247) (lf 26210254864) (lf 27829018247) (lf 27829018247)) (node (lf 47532693) (lf 7473129837336628) (lf 47532693) (lf 47532693)) (node (lf 45591) (lf 8316450161850382) (lf 45591) (lf 45591)) (lf 30729779)) (node (node (lf 41760395) (lf 16512031143952) (lf 41760395) (lf 41760395)) (node (lf 16543263) (lf 34418269198) (lf 16543263) (lf 16543263)) (node (lf 66435789) (lf 6626916047021092) (lf 66435789) (lf 66435789)) (lf 13378666925963324)) (node (node (lf 14103629321) (lf 14179586563100) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877871624) (lf 16385210637354) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770855) (lf 8317828309491754) (lf 62770855) (lf 62770855)) (lf 210207))) (node (node (node (lf 27015844485) (lf 199017) (lf 27015844485) (lf 27015844485)) (node (lf 15179472425) (lf 14589766969374) (lf 15179472425) (lf 15179472425)) (node (lf 15187876425) (lf 8174200038640648) (lf 15187876425) (lf 15187876425)) (node (lf 32409245391) (lf 17623379136592) (lf 32409245391) (lf 32409245391))) (node (node (lf 10884489737) (lf 27691621404) (lf 10884489737) (lf 10884489737)) (node (lf 48064151) (lf 14595934693452) (lf 48064151) (lf 48064151)) (node (lf 126663) (lf 17615041877012) (lf 126663) (lf 126663)) (lf 34021435093)) (node (node (lf 15901) (lf 12526297312272) (lf 15901) (lf 15901)) (node (lf 34275683999) (lf 15347303339044) (lf 34275683999) (lf 34275683999)) (node (lf 120549) (lf 8317002870458404) (lf 120549) (lf 120549)) (lf 34019326653)) (node (node (lf 45962891) (lf 14043220831260) (lf 45962891) (lf 45962891)) (node (lf 8177645701663940) (lf 31733897264) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524007557320) (lf 16792815695920) (lf 16524007557320) (lf 16524007557320)) (lf 207147))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65a98c27a9cc2212781120f94ff7027848e0c58ff60df8ae62bc83467a29ea13fdc3163f68fde45b91723f08ff60d18aea7a8c11212383e5794c4922e69e517a7c0ca0e74ed701e81623b586b17a4ca8a74f88520585e8b7738fc141bd0ce41b5e872d89df97a0de0a3f05e7f2d88cc2796cb0e2fe5e370589e3321588762a25da32ea8b31533cd4e78d54bf1df80493fcc71e25f87393ddd9263c598e23dd83aa63e85fa0cc83c66588bb20e880be63080c6032803200b839a117831659b967252f856215985a216685a6632994665b805e2d694ce109990e0d484023f08b3245b8b623fc9e8a65954cf0c5840e04483de3fe914e3f2835152fcb023748a0a28c8c013ddd9260cc8f7617e94ce64394be0e88f166388b122ef8bb265a99622d19e3152fd66e59c80ca03180be76898c23748dca28294be65b54cf6498f7653384ae7a154cf17e83325339da20e55e330cc8f166388316103846e30883e23fe914e3f283460d285660179d3a6325da317e83323c598e200b80be15898c216699467688fc245b8ff278c990e76dc46a0449e81533c5fa0cc966e59c8b123748dca15483a665b80ca03180be28298c252f990e18f86521979e5a65582fa11f82da53354bf3c598e22d6831611a840e04483de3fe914e3f2834616382aa632449b30884993ddd92663e8f7652f847219499553ddd8fa64983323c598e20c5966e59c9db645b8fc276899461669e9279f834a01380020018066017995e632872208b826e0aa829e2658f762c08dd63749d3e282804a1df875e21486422a24f770cc8f16638831674e85d618f83763dd990d79fc59a3c598e22d6996e3729e7d7a4cf16638840e7a45e7f3c598e22cd8b526598ef63865da33c598e20c5867e1099e9a65b85a63729e7e6598b520d1834a76880666578b7e2678e2179fc3323729e7e1698f16638831659b96722dc87660d0834a7688b5e2d19d3a65799621808722022899e76587611d9cb723c598e20138066017995e632872226787657a6c3162d685860d15e97659996a7508c1231b5e9318f990d7a3cff23f683e20f78af2003837d78cc65278c5e8b3c598e20c59df27a25db73fc99267a38f166389e92109840e76d5e933c598e20c583e27a25e8f3c598e23fc8fda63e99260c58af20df800e7a09e8b64386527a1c63e655870a6515e830c5840e0f75e7f16985fe08c856179ecd4a2fe5e7728a8a0979ccb622fe5e6f3608bfd79acb5231b5e673bd8e25798c0ca0e85e5f0229d89796c5660ca8f166389946768856a161993a65b85fa3729d39441d14e4415e570b282c60125e530c78fda3fc837e00383e53ddcfde3dd8ff60f75e4f4639151792cffa3df8fbd3dccf720045e4712c80be1018b0e0e95e232e98d8e7885df7310832604a84c277d5e430878541176c31a117837a0df85da027995612e98c178fd14e4464ed73bf8ed674f5e3b1c8876721c876521ac71e2d5897e1cf484f21a884e2a2502345b902178dcc122e48c6e2bd911245b90e978cc70a6554f1778699461c599253c1cf062978f1578bcbb22fe5e2b1c88765789c0ca2825e233cf8d35787de124455e1b16c832601f844e0d65e1702f839d784d1724055e0f2e08326170835d3e2cf8a4485e0b45b8fd9780c3261029e01781c3260238b860d95e0301f835977fc3262e0807e0d95dfb2e98bf93dfcf7e3f850fb2bd8f8a43e5df710f840576dddb66435df330783e177bcc2e30c8a8977acfda45b9011779c32601f8369778cee23865ddf3f7902b45c8ff514ec21e14e4f873e19029776c7220238b861d75dd73cf8f69774c7220238b861d85dcf45b8ff1772d14e41a5dc70c9808e2e18361770c07e0545dbf4538fc976ecb52017835176dc63e65150f33df90f22bd5db304a9daf310840576acc72333cff245b9111331ccc62bf8ccd3efc31e027848e0df41d74638fbd074c1d200a81d5769cdca16a8e21768d8e2651858263255170268b960df54eb04c8a89539cdca2d98e15530cbbe30a8d4552cd15a4579055302cc0a52c94ea2f694e5420d14642054bf63e9926118990d302cc0a5308bd652f4c0b2f78be25454c073028afa3015d9f0ee83aa6395d6f2b59d6d766c4b67645d971f987c62825d933108d395f9d7e65f88a09311cc46101571b2b687065c64dcf2828a8a3738b323a58e51763cea23a78b31756dd5a0be88130af8049201c8122768805762c7222678b7e1d95d873ce8f6930ecc3e30e8a89760d0d675fd17e42a509b20588413e3cf8e4265d7b2b58776207892a22f5d770fa84e175cce8e0fa86aa19c5d6f1dd88c575ace9a3d35d673a38f11758c81e21e4d432b68e4a3a68f56130867134fcd422c38d3d427cc4a2a2466b4199172427466719a8a861995d5f2e48c2233c5d5b0a282ba0be5d5713383a5754cb662fd5d4f3218caa2cc5d4b3228cae2cc5d470b082ed750d96a6598d566495d3f04781262a2449b0c7849a0f85d3b08b856174dc3160d25d3301e8155) (ReplayFast.packedGroup 6 0x35e435f0c9835d7f4c3726cd5fcf65587193a2ca262f88e613a1ce8a3a18b317f2ca622a18f1141fd15e41f5fc73248c7a2cc5fc32539f857efc27e7d7c1060ac5ed70bf9f5d462d18a13d9ed57eece624549fb74638ace4628f25409d14e4095fb309f8ade06782160ba80ee03e82ba2045ec32b7877624e9ec17ebce3239847bf2f880d61cc87bd7bfca2e7bf566f2b786fe59b5fab0518049261c9662615fa72f69c4d7e8c76e1ee5f9f35f915a457913d560c2fe5605f933a39f917bfce0e7bf49ab25a8aba26a5f9b0419f9725382157e4c6ee7d95f8f2538db5630cada6305f8b0ac828618a5f8728c8106085811a058808201e88027e0ca020ac5f633988cd67d8916142cd0e642c508f463908d7dfce8e1a99ea94bcc52614892f17dec06a0545f732b38e2e7dc5e970cb9e957ddc6d65625f733368d7a3cb9e6644e5f672b69f657dbc9be26e85f17dac966286824237d8aaa2625eb725a9eb563ec96a63e5f673d68d163d35f6335e914345191417d5cabe3c05583560990e7d749a31d289a1350ce4a3509ec5643c6f22b6990d560d5827d55f5f0c394c97d6cade6435d472b79d457d5c30e5645eff25a8aba7bf5f532af8f0d560d5820c39599560d35638b9581562c37217c55832b3830a0c394ca4bb8ade0b0996e09f990e0ba95821ad86ea05a81a255f958a13d837233a8f2e12a9f4f466900f451900d7d2cc9e2af8f117cbc96a7bf5db3397917b7cb9179350ce9a1b982c27d086723509db17d1df263975f432b782960b082f97cfcaba3c45f3b2078a897cdcd163db5f3337f8b317cbd17e4555f2b2598dea262596f2b7996d630c6e66305f2775f91557c8c0fa03b80497c7cdf63975f1b38b99697c5c9661cc89811b6ce6e1b65f1301a815940ed18e40e4d233489f09793de4e40e5f0f799915142ed18e42e89cd7c2ce3e3918b3126aca2e26a505f418905d7c1d19a425d146425551f37b8e5d088c5ea17c822215053574d5830e5475f032b786f27515eff09a89a97beca262f58e617badd8e7ba5ef728789122b85ef30689d797bbc9722a25eeb1b7866e19c855a76b5ee774f80497b8c93e2315edf27087b90d7cb6e0d75edb1619acd40fd15e40f5ed74639ed5655d9564625ed741387197b4ce963a48b317b3c9723a48dd97b2c49e6fe5ec72b68e9a1bc8f557b0c1a222f5ebf25a8ab626a5ebb25a89a97adc7422685eb325a89a1438d0e64385e6f2e98b6279b5eaf3488d2a2cc5eab151866d7a7ccfa3418b31659c2be06182e942ad96642a5e9730d84057a3d0d2799d18e4625e633a39e532af8c9e3c35e431a59939784cace38e86c23c946db2b38e3a1b68f2576bc4022cc5d8b38e86c265a5d4345f917965bc6e20a59d4565acace39b993a3c9917a659d17e46459632e98f45657d0e24399165655d18e413593b39b8eb5643c27e751434b019834963ecab61d089a5638c12212d9dad3f6c0de2f1cfda45b8f912f0cbc62f08a09632cc4234d58c33a6966f3928f49448c32a2f19e613f8c32a18a86162828bc67a74fcb01e81613ddc1220544f1701e9d3e054404364980421c499553b5d0223f045db2d98bf9059cb6a7658c01010cf1663880426439eb205940430108f1663884ae64983aa63e41670108f166388316059914e3fe99260ea98fa13284c67aa416705990263f280423c598e20c599260ea98fa18184ca131996a6309ea6400904a44885da6599e963b5996e18a85661719dba6324ed73dd993a3c598e20c5857a3ab9dba65198ca16d8629176cf7664e8f166388316176996e15e8dbe0d4800a15047671158ed5176c6063c598e20c587660d4833f1598629059d0260108f7664e8f1663883162bb833e0599e4263241673c598e22d6996e2d499662d7995e0229e11010cf7664e8f16638831601098fa12b84ca1319926643996a630840e3089ea63fe9002453904a3f291227ab856615d857a15a98ca65b99460598b362d78b5265799662679e65059cf7664e8f166389eae15e996e15d98ca0c5834a01380661d9995e6599d42762883631c40431178f7664e8f1663885da6438166659841e794856615d857a632996e3c598e21078b520c5966e59c9df27a38ffa45b914e3f08fe20d2804e00080660df83766578b8e2e585d61c88b7e2679d8a21b99621d8885209b87e61f1829e010822a3734167176990e3c598e27ac9eb6651863a18d85da643845e3dd993a3c598e20c59e527a3857615e916e632996e3f081661d983497adc5da6438f7664e8f16638856a1069e53176990e3c598e27ab8ff63f098c245b84d279499697acc40e64945db3dd993a3c598e212f992665a8b9a1768fda45b8fc27ad84267ac5eb73dd993a3c598e27ab856a7acc6326515eaf3c598e20c583420d1804e019805e2d48b5a65798ca659996e784c872762484f7848fc5059cf16638966e59c884d057c15e0068165213cb5e2d4995e659808a2139d89186cbaa374861a3ce8e51794cc227945eab)) (q (ReplayFast.packedGroup 6 0x5828cde56c60f383c8e6140ccb1e330459326290321645d0f7439c7e15e9b113aecc6a3ae61af103842a1099b9986ac41a1079bf5869cb1238861a3021a19f2e08369866cca211661970229e29864c1a6085618f3cb9f0e398618b3cb9e8e2b147ef1fb87ce28261872eb8baa28261832a48989849cb66849617f0c7840e0d2615310684266e15edb854a17e7b69c6d85fc57215e9ae9854db2a8549cd185ecc9e328815985dce3a7eddfb62b161732de84520da616f2a4a08185acdf62a8a081859d8ae3ab98b9800cdee3c9ce6e8008f25858ce5e657d95e2b1615f38b8e32579615b1129e95855d742614856a609615315a9c89853c3fa2cc614b2868dea2a9a08140cd0b240c614740a9015850ce0a3c1613f3e28c7184ecc9e7585fb77ed90d184dcabe327887984ccdea397612f3368f2d84ac12a012510f04a910d849cb623c1612307088c9847c5522cc611b0488405845cd1675a611334488b9843c7327265f7f0b09f7d842ce2e397610730a8b31840c35283fd0723f54d1f3498d1e2cc60fb2dd875d0afc2be06b82e983dc78e28260f33e091651b6c2761b68e3a42fd0be46560ef2c48e1983acdc638660e70468151838ce9a3d560df27f880d836c93a835c77622e60d32918845833c4c276460cb2778a060ac60c70208759830c08282fcb7e1d860bb1db9d9d82dc19a01241b70be81ab06a81b60124acb02f8ac982ccbe27eb60af3a386a63c45d6324b9d6182acc523c060a71568dd9828cb8678a609f42590dd826c8d676760971dd81c9824cc2a330608f1cb8dde7ac608b1bf82ed821cc9e250887a29f8f11820df46262607f020875d81ec11a056607728182ed81cce4a1bf8f5581bc6f281ace9a3d260673a18a89818c07a054605f2918f21816c3fe19c605720a8cfe22e50ef3048b3a2fa8c7243b9101809ce6e38b8f210a3c28e8095fef7fb8981814ce2e3c9604f1dd88bd812c76e22460474309101810c0761d6603f2088a8980ec11a058516f0a6916d760dd8226060374358ac53e3cf8e45260330a2804980bce2e39b8f2580ac2c20ba60271528239808cb7e1d75f277c98981807c81e22e601b1db8899389c5c6387ce262c08e1d7f8c8162245f772d19d357bdc28a08e5ee330e8d397a8ce823d35e472da875d77cc1220584e5777c8e55790c08e2e1836977cc9c21ed5dbb3a08f45767c8162235d5b423888d755c08a1d7571b20788bd545ccda1b58f2d4bcc7761ff518f01b8076269517f0a6917302d8a0945bc28e012515f2b79d59456ca327f847bf28587bd453c5267e9514738e9f7544dcade5c6512f14392f1449cad67b8434b2d78349445cab2790510f0cb9e4543dc31a7a8453b0ed9d9d0c8c32214e50e70ef9515418c31e77c4ae30c59db90ddc31a0dd4acb0ca9d5514fc32214f45430c885410dfc31a0df437b0c683790f9c31e0f943df0c783dd0f8c31e0f847371c787351cec71e1ce473f1c7873d0d1c3160d143530c58351224caca224498b2598989260c9662604ac72b18ae13c9cace3c942df2b482dd3cacace3ca4f232b38f21227caca227489b2b28899223caca22348972b288950d3c3160d343430c5834140dd06240d4f834398f813ded14e3de4fb74538fb53e6d14e3e650c345c90c1419d1724194fc745c8fc543bd172445508b45190893fbd1463fb50bf45790bd43ad15e456508745f9085401d17e4014a4f4638a4d402d18e402504b4129135433d04a44350a341290a141cd04a41c4faf4338fad3e7d0ce3e74fbb44b8fb9431d16e4314f7345b8f71432d16e4494fa745b8fa52bdd0f62bd50c743a8af5430d0ee2bd4a4f4328a4d273d0c227350bf42f89cd3e0d0c627340133e080113decf7a00443830c68381778cac67bd45ff2d99de108cc5a6372823217f85617adca2a2ad9eb53cbcace3cb49a32ae89a1658cada6585fbf28c9fbd7d9ce827d9486b01888697a9c31e7a95e170ca9e15638c32e6385da72e09da5766cbbe7664c470cb8c4575acada75a436b0c983690d9c3260d947631c88761376c972376423b25d82390d8c3260d8435b0c983590e8c32a0e843a70ca83a50e7c32a0e7439b0ca83990e5c32a0e549b325a89b1269c96a26949af25a89ad20cc72a20c475b1c88759805c11e74c475f1c8875d22fcad622f478f1c9878d101c32e10148c32b588c122ecad622e48c72b588c5232cad62324f572b68f553d1cada3d14f4f2b68f4d158c3321585d3b0cc9d390bdcade0bd42eb2b782e90bbcade0bb4f4b2b68f493d4cada3d45f431b89f417b3ce3e7b3601309e82b11efc9021ef42fb2b782f9803c77a282600b067a0070b086ea0bccade0bc60037c38e5d7ffcb663859ffb2c48bf9268c96a38189a1658ce466585ff72ea8c017fccad61dd8a09659cade6595fef1cb880178fc97e602506b31c9e3e41a5feb2db8bfd7f9c18606480497f8c94e04182b2280880d7f7ce32397469b38b8e6e2ac869a37b9db23ad5fdb52c87197f5c912) (ReplayFast.packedGroup 6 0x5e996723089ea60f996aa0439697081a301552d6421e4873620d96ce5528c220f8554b59497ae1fd97a635885322429549590d642308979d2bbc00a159808221c8b761d787925a596ea2bb400b159834200283452bbd6ce2dd808221c875e2bb8c223f09dce0f9810e05581de14c8d625a9871660d56a78a587de59c56975b385661e496ea2bb8c2201596967a283412bbd7ae5a98aed5bacb463578b9288083455a5c7925b3856601583423f48fd63e790ce5a58b465b8cd5e5b6cb922fa56cf2b58ade117846e11e84865d2969202f811a07656975a597ae5a9c7de5e98d6207f85315a5c79202083e6043800e037967f0778155590cad62b7979e11b9ea60f9849a5a9810e00398568cc975e409c0be13181d92bbd6521fa97ad002cb5a2d18b5e2bb8aea2cd856601380060028056017969611b83e63fe902659096da61e85ae1509819590c8721d7964279798968a5967d590d6421fa96e1548c316102901a4049dbe773834a0d0834600180560178b362ba8b462d68b52548844a5a5846e0f956975e796ce5f18872267a195548d6ea62254af181870552ac09e128a33114fcada2b7a3121c1432352aa31e8be840a1598ad62b797da5f7832211697825f98fc23f59e0a77390ce14f94ae6019ea65a5811a07680be024974e124a33152bcad62b68ade8cd8c2a34f94c235197f63528d8a5d38b8e2d18bea5fb8ff61ec96965968206074453f14f980613284d25d38ff65a5453f1178c227a983e65a5800e131a3325d3432352a97de8c7840a159844a5ff8b520d18fc2782832211784ba12b84be5a5974e601809e8cc432315997fe2d483463f090225f78ada2b7870617586525f4832214f96d636f85c660354ab29b8a6a1ad867219b83ea15194ae54886be2b794a952bcada2b794ae1b586d253154af2b786c652b57e70c589f227d89fa275834a0d09e9a5f9805e603887279796d55bad67a5ba98aa61d899e8ae633b027837d8cdcba62b58ada30a8d8234c63332e6837d8cac1128b763231a886718c7e2fa8c7a3228ca632f3238b318cae2fa5cb8ada5d08f668c9cca23da6323314a3221a897158c8c67e116631f8bea31d8c6cad62b6a3198c7d70611187165c5631b3108bbe35163172b58ada3108ba6351554b2b5955223795498bfcad64b892e68bf88ee32992e98c4ca6e29a854619d416f2b58ade52a816e54a630f0378f9a406630b0df8bea8c1d0ce3fa630302a81c98bfcad64b992e223592dd8bee2fa8c087168bf630310f97818bfe2fa16c843e5e362fb0f68a6e29a86a28bdc59e19d62f32ef9e15272cad62b7812a17ac0be07645e717a89ca17962ef04a84b210162eb103a2e70159d358b8c0ca02f88bd8b7cc2211b853285183e58b5c09e8b562db13084058b5cb9677ac47614c9dea0df62d32b98af231c62cf037a2cb41c8fa18b1ccea3ca48931db88e2224624b01a820689255eb24195e957bc8da23995ed57ac8ee24495e98b0cc2a32e62bf342878222e60672afa0658aec7ea2da80761d862b728087d60ac62b3041915a0ac8bf22809e2a20062af28788e22b162ab12184a26cf54cf2ce94cd8a9c93e36b62a302fa2358a7d19a4679096438888e26d8ac58a6ca2e03e82660ac629701d8b6a1fa875d8a4c43e01f8161889ce2e889628f45090dd8a2caba2af9e298a1cb762df8f0580dd42a2f693616e2c8fa80d58f34dd8bd64d858cf63c83c60ee83ce63358f36e283ca0ec98f16e2db8a63562832e085c2388627f6a09b966b6840e6fc5a8389f84121099a8189fdaaa1069b7589ecc4284662770ec83ba6a662733609e716b4e27289d9aee10b9ad189dc42610a9c9189cda9e70484326f95bdb2de836142dcb82779459737d859540de1262fe45977da824242d90361655a8f6a39b1e1059ab5693c57a693595f6578e616e2c3be6945a6f69b9b8a6f6840e6b15b8b105841e6a55b6300d826d69bdb8a6d8842a69b626f74fa212054626b2de9de5899c07a09b4acb2ef8ac9898cbaa394625f2ae8c923818f01896ca962b162572a589062b162532a588fa2b141af06e81ae012624f020a24b0468155891c12205560478118be9890cbce87d623f021808e269623b2bf8d3988dc3a63918bbe3d5623334b9d6988bca5e298867188ac3ea11662273979f0e3c86223280829222fa21f20b804963eca2a63e621b30c8831885ca2a203621301e8082269620f8789fe6882e1e20bd82f20a48811881c18a065804985cc07e85c4f4f04681cd348ded23d28d223d362032fa90ce3f560371cc8a92426908680d507b1db87b641e908642661ff29f887987ec2c20bc61f72788a0220261f3251880587bc78606688bd69dc42a69d61eb2c78e21879ce2e85b61e30ae828a0bb61df38e85ed876e0fe1cd5ef70ae9ef5875ce5e45e8ebd874cabe32d8f0d873cbea037a1cb3e79109871c8aa25661c301a815586fc81622561bb3288f0d86dc3ea19961b33a3866d80cc29280c560b38c8e2e50555b3))) (q (q (ReplayFast.packedGroup 6 0x2d48ae23048fd63e28c6d5aacbbe0e656a317097055a7c0be0e556972b68f666055693592974e59683ae5c1564b59283aa0ed9645592d64a0f096f514fcc1231c444314f8a6e29a844219c56632219d5d110c4423a98ada3d9444314f800a11096625a2ca6e29a9ea914fcea60028ada2b7870614f86063d984425de98160ea974159ed7165f683aa5d554c72ec94c559cc0b20e756670e683962ec80b259d566360597420ea83c25de9682556c0b20e544431109559594c0b2590cbb20e7555b61485c285954c3530845a8c5a31a54d54c32b58ada8cd94c254dd53655696f60f19765556c3ba0ea972554dd7065fd83b25d3552b2b58ada54a95362b58ada54a8cde556552b3368cd654a55332b58ada55e953233a955558fde8252a560f0c3830a4b555fb4d083124a455ef0c082fe0c192b957acade552cff6409552329b8a6a19b54c70e780322cc50274c7830e52e4ff70bf89cb0c193710f8c09a8cc43832ef839d002c6a200243470c283124d043233f1816f4058531002c40a0c8800a05b85668c780560d08fc27828fc6405a2fa7738fd23e7834611283e21178ad62b68ade2728c428c68d462e38ff6409986e1c185d65de809a0e05027310845e2b58ada3518b8e34f8d4a8c5844a159840a01583423f590ce3659026618985e6168b521ec8be9409c45e2b68ade18987053fdcada2b786ca1b194c5272c3220028ff5126cada3da43e32b681f614c8d4a2728f6a62c43470158316102845a0d1952255283e28cd95ea12681e65ab90e65a2449b30aa3362b58ada14c8d4a34c8b8e12690e640955eb8cd80d21028ad627c89d6583853235295fa052820a203963e57a95ee554563f1c5982d57ee2fe57e560f2b58ade07781fe07484d257e8d8a616870a60b55fb2b78ad604681ca0248c2a2b68d322e3837e5d8886687143e35dc809a0df8af20f8554b2b58ade552811a02f81da13384c6610870a619554b5529db65ad554b2b58ada30a8bbe34c8d4a362853207981fe5aa55232b58ada5e397be8cd97ae439974a53084ca1c297950d1cad62b7845e548811a07681d202481de036416f00283228c7a2fa1598ad62b7816e116834611795220468aee076965202f846259255231178ad62b69522530954a5a484625a2554b11a84765d255235ef846a5ad434710283463fdc7166104aef2b58ade57e43472b58ade8cd83465eb96762bb95fa5ab4aef8cd8ff65d98aee4049dce76d43472d183463f08fc677390165489652598954a76d963d552cad62b6954a3528d7234f8042219820a871554b2b58ade14c870a077966613481d1548cb460d18fc64058ad62b78aee552952257ec11a5a5554b2b58866362821225655232d183463f1901657e853235c97a65aa8ff65d84aef30a8ad62b694c21338bbe34c8d4a36295fa14c416f112800a0c8a31e048816e1c5845e2b58ade61096628c6975611d969e02a81d9272cd4a2b58ada3108d3e7668d321308b8e2e9849a35a96b28ce976d126d7668ce96ad05bc40a1598ad62b68ade1c4816e1c5983e610982a2d48c428c68d461c183465d58b8e1758fc2782837905bc7121c5984212f9829002c3228c7840a1598ad62b79522002844a048849a55289ca05b81d207284ba02a96661c2966105bc00a0fa816d272c1de2bb8532355967905bc40a8c783221599522002844a126954a05b8aee272871660f969e2d494aa7a0834557ec7165a781f260b4aef07782122bb8531272c40a0c885668c79522002844a126954a272816f58f967a355816e14c49cb102a31e0c88566548800a112954a57e89ca14c55fb2b58d4a3558d5e2bb895e1fd9889272c32200281ea5a7870a272449b126954b117847a1218482272cada2b789ca5a294ae5a849cb27290271c59755126c44a15995221028ad62b7849a2bb853207781e607f96aa60b81d21c284ba6164aef3588d56620449b159840a01583423f48f9e048844a548849a1e490262bb81de08285320378d5602596b12bbcad62bb8959409c0561028ad62b7814a07d85320378d56024809607296b1126c40a2b5849a052895e2bbcd4a07d8531126cad6255960e254400b159a31e0c895228be840a11696ce0028fc23f49e0a773906e3e78aee5908b5e019954a57e96ea1e8849a2199671126cad62b797a63089ea612683e65aa985a043800e8cc90265d856eb5b38ad62b7873620d96725ba81de07981fe5aa811a072809202fa3325d856eb14c80de358800e5e996a730883e559ccad6254979e583cd4a077853157ec0d22b589f22758792200880a2198d9e25681de08280de02587165a7554b10296420198b5e54895fa1e496ea55255fb5b3840a5d7873657e8d625a98866052967157ec40a5d796ce2b58532077979e59c88ea245960e32995f95e7cad6219895559ccad62b796715d7d6ce2b58ade20d96a614c81de255975e59cd7a659c8c227a983e65aa810e8c0575f2b5890a237890257c56a75b38ad62b78d4a3588952) (ReplayFast.packedGroup 6 0x1c59c9d868dbea6a8843270a616b0a080cd859ca320419f89856c93e8645f836fa9bfe25f9a05276c9da7e0587b1df80cd617c10661e985d7fbc80e2009f632da9e297c7c0aa01a81093afc6ee3af9f36838520f2869f1d482d20a4838049756ccd67d88d7a26d9d5a44e5f6338b9f6103aca1a37da16a397823e45582b275f8a027fb40e7039800203a4e5b39689ba399596b38b8aae37b868a65a61373cb9f0686f5f277c98e65847ca1a37a8982399872e89061130a080f60ac58ff2898aa21cc8df663f610f1ba9d45822ce2e1b39969821cdea2868e2e1b38f25813c93a8135f7f3928e3e1585f472ab873264e5eab0a586f60bd5e9b0698d2e23154c70ca94c57a3c3ba8b55e8b288a1e554ccabe821552b54a953179dcb6677e551738e951579ac28a0ba5e3b0f0a2e977ac9da8ad5db7103a1a95e3ca925e35db339b9e1173ecba689c5cf7048a2916f6c296822434b1b89f7d0c5c3160d25bbf173a1a1268ca2a2685b8b1549ecd6d0c8c623087868875a5f25a9e7564ecdea63fdf4626058cf238876e22358ab38b9db264e58970b08ade3a38abe2a258836ef9c361049cad61ecb162c18c025fb8bf9607d81e5cb857a62a587773d9c323559cf9618cd3623258372a18f0d5fbc94e60d453b63397ee14e9a5e0f098fd617c7221c98a3220246571958a89615cada25b87265f1ce4a5f1584324b87221caa13560dc7221c9810628c8801601c93e601582f234a10d603ca328ac58071ca872684457ef633992a6aa83ae6d057c70a18a0920bc18e20b88bd5e5e2c232e8c2e3d1578f2848ac53afc6ee81a4eb33ac8a3e3af578304a8c428b64f2b2b19e8e3ca57735dc97825e384265bf5783104985d5dcd7da5c1841a5e0575f00a81515c8d8425c8842610c97fd5c8d70610b972d5c7c0822dd9e395c5d742614842660556a35c797215a5cd0e3408b31592c12285656470cc832e19d553b5c197fe1079781439c09e77a404f0c690e5002d64a54e8ada013800a1a985b63d998165d096f2143805e5dc400b592953a013800a59a85a2151854e59696965f697065eb841a01a96465e0569714397ad596c9fa27582b1591c32a27e89d6048969659683a202c82b1110d64611056970e68b0e101566b29b8a6a2b68ade19b8676181975d54ec00a29b8a6a16c807e167836219b86762bf812212b8405013c00a4d5964a15989f22b68a5227596963da8f665c58d4a1a98016013a21201a808201e96a23668eda368880e17485460e88b8e54e980e0d38fd6433971e59a97f6109983559ad66a2fa571f5fb842660b566b1ec879e59a553b5ce97265b1971e5c8897e1e79539592c00a27c89f62b6964a008802601a807e01e96924d596963da8f661a996a231e8d863668eda3248bca84785d15a8d84261596a15a5d8165e59742109985159ec212054564b59296965c5967a5f198525e5d79616c85b65d0805e5bc57c71a386924df567b592967a5c5cada3da8f661a998065f19716610985710b84265cb57171a9800a32787165c5840e77c978d5f1d80600297da5c196a21068c9e77c97815a5d64a2b6850e5a58f6a3d986a65f698065a88d9a54d5697002987559ec6a6615564b0028ada4d5964a1a98f6661d564b00293561598a6e29a8a662b68a526158f6a3d98ea6560980654d967a3668da61a78f1241185a63838f8a19d9696048964a8ae97c5601c59e16f85c2618569735295365c1969636698065ff8c1279a58775de98160ea83b60ee97425a0976262758630028a6a2948f121748c920d8585f1039715616c02205858576148716605584360f97da10a971560ac07e6f6581b2bf83615a8ca6a29497fe3c484325a8580f2cd8b5e2d68b5261e98aa0209e395f9cb6e01f83615f7d7425f3840e60557d35d098ae10a98155f1c87a05857bf0bf95115ebcade7b597a74c883064e7579f1818bb20e6454336f85415e5c56616c85b616685ba5d096f260998ba36f821e2d685423b5834d5dcc56616d859a16e96f260998ba0878dbe2d683523f09022150576f7a08375494cb66300524f494924e7c857672899b895d8cb6e5d6575f12b87055d6c0720d85757037974f3e78fd15d2cb0e33056773e98179591d64659d83c25c956470f196455bdcbb25b556eb2ef83a15b5cd9a79c56af1fd81095a5cd8e126565b2c5838e01244435c1965a0f297f5002ca6e29a86a211083ea19d85a616785a2116a3120028ada27e89d60ac96ae3d98aee5a596d662783c65d056d78cd96b213796cf2ec83a15adc3a213756b302c80aa13756af29a8ada294968b3c2a3263c456673f09dce7a954c32ec913702c83a12b8cc1e0f944431a88a6e29a8442167843e19d4443189800a1108ae259e8ada2b791360ea87061c2975944dc00a1108ae259e870a44d4ae32b8839a0e58bb202c94c25c996470f39645530c3c60f096652b8c6065a24443110800a102856629a8ada29498163da8f663528ca23c497fe17085c653097065b59806)) (q (ReplayFast.packedGroup 6 0x20061f30bf830603a8a2e09a937214384f64e7a1f24f060b3289a0b1919c62603a62430b1a241918c85e831581b01f812210f981a101645b03ba2c1914c23e7ca946d8c4cebe1bb9f0a16985ba8bfc40219961f31bba22e8bfa1f188bc6ee88b4f4b39286fa3d262ff1699eb988bc6a288b512f44ba3128bf92e9905c6ee87c6133286a13187cc6a286d60d3884815582ec8d282e60037aba3f103ac0ea8345f2b2a99f2903ac0ea8214a370c1948903ac0ea37b82fe0c18a3658ba00246590ea3968bce57b8a26286946e51094261d0810687c4a370c182fe28d948d800c6ce8004a3783483060bf8a3652262fb2398d7928dca3657b5efb2798a8928de41628da2fa37b83060bf946e5028a1a1af9fde7be814a4e764170c182fe03a944128dd5ee03a82fe0c1944228d894a8be8dee50286be052939e7be9fde3968a262f3a4597bec68a45a905e1c684ee7be93c128de2fa28d8dee3db8e1e0c182fe50294821af9cea71886ee735c5064f04a3757b80ea0bf83065108f6e8be8a2e1a28dee0c182fe2b4940a5208e321af827628d9cd68fe8ff5735d15645a9d424178eb2914871a4f08d6e1bb9cd528dcab62338932251945a5098a262f5876e1eda0f24608a4228da3158becdee0c182fe8be8e1e905645f7f68e598becdee8be645b5098742915c10620162fb0c18f1a8be64531b185061c6644f7958a89912cb3231fa447208840231360eb3878a7e297a0ea1d48b7221e64434128fd590fca9a858ca22858641f630a41e3db643b345a3f190dcdf63964f8f35e8f8e2264387392838590cc3fe19e40eb03aa0d30bf83064f9608b31aa0d23ae40eb8218aae37b868a82280ea0bf8306523642b2538db903ac306821868a2ab8dee82280ea18aa2fb0bf8a2e0b595fa2b6896a1b98e4a63082868388ebe3dba29a3fda42a4f08d8e8d786c613d9a9e7038fe20ec9b39887d35a148929d821c3068be5efb8878ebd1edcbd628990ea1ed89c27be40eb0c1a08603a82fe90c8dea0bf94267c98ff590cd4324fc8df67c9937d90bc72e20140eb03aa0870bf946d03ace1e8be82fe4f982fe0b5a0861a28dea2a88a1a28c95fa502810638c80ea875894e3179481821e0860bf8dea90ad48e905d3723a686e63928f4a90593c18bec2fe522622f0faa22d7f8c8d67f8512b344a41933dc73290a4c5b1a2a2f9315cc56316912a33d642b2868aa226064270a0a389803ce4e803642310fa361907cf66365a41b39286e68384e572898e55905c6c613d9c19904ce32875640f1439fcd902c50e4b94ebb2ab86923ae5c7371c9a3e15d9af1901ce0a3808b31900df4e129508b422883d8ffcd1a23063c31168c522115083776a3c21d74e5726090ae75f90824558e558fecbda39663f73a694ea19ca117312883158bc6ce80b55d71bba115570d62e57095d552fc72652f63c32dd8459823ce868f04e6701382211edd0ea41f8e6682387b58fcce4a1be8f558fbcd1a36b63eb1039ae98f9cb622fd63e31b386be5794eb737a8eb58f7d52e13b93557cdce0a3809ead3d2cf4a7cd8f558f6ce067ae63d73928ebd8f4ce0632b8f118f3cf5a63063cb3818c923c45d6f24e9d6d8f1cbd623f8d7986ece823d6a1b98f0cf0e3c28dfe75260ef2bea0ed58bd5c237d962d8efcbc20e8637b2bea3798eecb162ca8e528ba58632c587262c8872a61863b72c28b1a2fe63b3286a0818ebc11a8eac0aa07160a3023a0a1658d96240d5e5b2bf9e598e9c5be8e8c0860d9639f1fd8c058e6c11a07163973938e427525f9f23f9f9d8e4cdc23868afa394638f0e5839a0318bc1715dcc671584266c7638b1df9a5d40ccb0240c63871099b218e0de668145e471f79e450e1c38618845a308b85a21585f2b2869f298dfc8a62a263272a28c3a8c9637b2c38cb98ddceae74663730209e29275c9d62a2636f2dc8b7626c636b20588d633aa29e3cb6367235a2590dacb7a0da6363048815982dc18e82d43f70fd86718d7cb820d9600338ba0018d6dba66e184266a463571e188c98d4cd1a06988c18d3cad61dd9a5d8d2c3ea1365f272f88aa21cc9f2506fc1be01248434218841760ca222a58df676063473208b318d0ce6e7ed633f2dda19520bc77620b5d8323e87327608ac58cec66617e84d98c9cd2e20c54eb2b68e9a53a8671570cdea37b95c187acafe87a631f37d89898c6d18e0ac63171a28dee3ad631344b85164d55f9f7e78e618bfc5261469355834ca3e83462fb37b8c5e3ac4c5b3168c564305b7b6ab9db66de58a35fe988635798a18bac72625b8a0980de2b6235941d63ce0362f898f18b6cada25a8aba3a09d3d8b5d1ca0c1921d8b0c1360508049804ca2e096a0118adc8d223e94598acd2160c191c57c9ca1a7c955fb57b95f98a4e2927138d9e71662933698da271062731e1895161ec1960e19879890c54e879621f39286296f2c9d227b82b16a3da8e6e0db8210a840e6f25b83715841e6e062032bf8b0e30061e709e823986adc26) (ReplayFast.packedGroup 6 0x2508879155c5568795fbb0699f9724c9f7320788c17daccb63c45f3b37d9fdd7c9ca928c75eef2a489817b9c5161489355758cad67ce47571d589a506fcad6207892e8af9d623258c7e61541b306c81bd7a6c38a1395e534199101793c52a035992975dc81e24aa0d561ecad68af98572cc9d8e7bb47831e09125603c776847516b2fb8805451cdf67da9d7e4558e59410c9ee0a09ee53fdc4fe7dc4f8f1e08a093e0e1862fe4d770228801315cdf67a24ad32a5a3692abde568168049292cbda7eb4a4309e82560ac499f3a08f5a794496774f8161220cdde842477b7ae89b228a9dd91dccb7678a43931bb86aa86d438725281610b7d04a3fa42b72f59fd509dc9a68089eb9062cff60bf8189075c6de75d418b0e1818a1e481d630183063da914e52041d70e1818a2f88a262b482b60e48306523a15e1b48e622928a4245481d67998f2e334940a09da0f20b7876a1db816a44994590e4c3068f842b72ab83860628be228982d60c1948e38b86ce398915245a9e664178f2e334a2d68ac87721c682b6102862691942b719f939e18982b605294410adcca23a393e60ad8f120a1879220d98fe51b896a28ba29a8f28dfe8d7a02211689a604d83fa0969f222cc804a393878a0e49692282477313d850e4f0939e1b786aa0faa3391b4ce2e7ee43870bf8aae06283061b4877218a83060e194821e48c063a08be21b98e4a3d59c0e33483061b182da4f08d2e1de94591dccaae0c1818a1b483861dc46d32f88a268f39f9250293c238c9fae79386d11dccaae48692125208f1a2f88a262b49efe51b8966189940a09d8e327eba0f245491621da876e1dc903a450945a1b48c564f0944224c9e991dec76e2398f8d0adcaba2af946e5108df67c9418b91b83060ad82fe0418a321de9f8a08f8aae52393e638b86ce062946e2868df6483a0824548a3e8e0418b4dc985e3a389a22ae9f9e0d9818a4f084f6267888218a499f5238e2e5208f6a3368bda3cb919646690ea450a3fa35d8dde82a4883485894e28c81060a182b22ae9f9e804896a3a39f9a046804a52f80be200880e5a487422679d967e1a3961aa8f11062c9a22ae9f9e0d9810680493e64dc985e18a921661e86de0129e560629d727e5939e3da833a6bc477b2ab9efe1de82fe0418a32189a15e2b4948e4dc946e50293c22598a1a09d9146410903a40f8f8245491961da9fae5458bce220477b189a3e22ab9efe0bf888a189a15e6179216523937251b940a28682761de94822f69fae45481d6799a0523cb8a4a3348cd60b7945a05a9d6d1dec1062539f961de818a0659faa7e1488b095a2411dec1067e58196253814a8b08142095980d0adc2fe0c1a46e2ab82b62ab877a18a42b71de940a28c81067bf86a651b89662868ff638c82762b482b64f086d2410903a3e091521da9fae2f38bda220c80e25394810adc6be38c82763a38ad27e486ee5208bda7eba0f24549162075903a45085ee14d866e0ad8a820b7816a813945a220888a90b477b28c81063a38286189a3ce1de82b2615a26591dc3ea1355f9f28ca211615ce4a25d822a08b9ff27e7477b0a186e6392a4728388a32615a3ce2b68e8e25a89a22ae9a5e8e2a29a7fc877a7958c3a7e7855a2cc48af0a18e4a1b9a4728388ada3a3896a2ae8a2e6158a0a7958bba1e388ae2a264730cc832a188646f0bf8306509646b327894a36c60a737fa0a5919d3e61a0939d917c3b60f864531498bda917438752085264dc429b0a6838590bcbda1498d798f1c7767a6587b0a698798c4c3320cb866587ce28678a61d737fa0017cfce0e7cf611f0698d1a449608787b9e557e7ce4a1b9a0e21889d9a19e5f47138958b02f83a11b4c2761b495895c6cb762dc9eb158bcdee7f74fb363e85c67ad4f7324c97193aeccde1294c5f90b8985315cbda7c98c5e1dba3c63788c55384c0aa0124aaf82180eb57b8aae58b919275f83060bf80ea0b5a2d68ac8e1209aa451384d62e46590ea4649d4275f9372189940a82c942628c810684482b209e8e1251098fa51b8aa68474e1339b8eba8b0939d317ca267e74aaf91983060bf80ea1598ad20b595fa8b5a2b25029212486948e38c86be09d8aae51b89662868aa637aa14a64e9fde08f8062454903a42e937217c85ee029837208793c2092a2423af8fb28328f720439f212abc2fe0c18aae51082761af8e320b5a2b28b580ea28b826a63e93727af9426384a0b2454903a17c83728c493c12abc2761af8e320bf82d657e83062ab946e2868dea7d1a14a7f7942608f9152041903a4dca0ca17c8ebe0dc93c12abcaae09d86be38c82fe0b5a2b28b595fa0c180ea28b826a4dc8c5e1c686924e7a242875903a454a0b2509a1128b061d717c85ee0dc853690593c1317c2fe0c180ea0b595fa4dc826a09d86be38c904e415903a43a85f282c837250993c2041a0ca3af4aaf2ab8e320bf82d657e83061c5a1f251b8a1a37a9f46852993a875942608f872e3178a320419482276894e)))) (q (q (q (ReplayFast.packedGroup 6 0x965c1a29446593466909682e64fb34f9c5d350df420b0a41a3a68d425e0a4fa1ac658f2a08879565c26a26b4acf37d8e322b353ab4ea830e565658b09fa10d904ca1a37aa411961ce3a3cb658388fa19d91ede2691e657f1fd8961427d09e19e613b2afa13916bcdca16b5daf76b84e195ec11a74c6397016a395313ccfa313448f6cd99a21239b6595dc6065aa65730a99e5e202656f0aa829e282656b0e696aa3919db9959cb1230065632d88d8232f655f18d863a78c4fbf123809e3ef81763eb8fe5956c85e7915e930209e91955cb6a81f655328286168ef654f2e58bea8c18fbd952d0ca33c654728b9eb13fcc0623fc630b0ec8b96027a309150c21e15060ff4428f9e038560301da0f9514d4520c396011cecb5e1cea07383f83156f6dbda2a1a071950e03228265071db88ea22663e38f8978d7edca46941489328888e27ed88924239096434919a2b18a3e8145fb72888e2e2918a3a7ed4f2737a8e2e3c9588f3558d6a623653f5f58eae60263ab02a806a8ea605f8ab8cea434908e799a05e63364ff2af8cb693f653b7c19d9d94dc2c22a255df2ae8a89503d40e0c395dd94cc6ca2b44c3f30f8831893c9fe2004f83217a24d2e0cb6e3e045cf2e085cd8e5cb428e5652f0b08e9a1bc867194ace2e3cb65272f88e2e657618f1b28cea38ba18d948cab61d08879124dcce6e984926d5651f1c081c23d58a7e2a188ca28082f98c9ce2e5f15f1b2a98dea7c640eb3a980e95f1cdf68ec551b0cc832e19e550309f82e904bc12e07354ff540951a37e94fd540cdee37d950158edc0e7058d4e704562b2b697c545cc28245c55d30ca832e13755c3570963a5748dfa58a504309e90413cccada3cca325483ce2e483637f0b8a37d946c91a2f59c318ddcbaa7658c0576de37686b9db66d963776a69ade1059a71748e3767486103019a1021cd59633a099610fdc04a79583f5850cc928504cff33fa0d583dc0ee04182a283d4fe38e386123f85cef73b9b0a2d39af573bcb5e2d49ced945c47a33c651309fa029943d08e7999d9e2708f21942c06e09b586b61aa38e6d65d730b09d7159bd66e2a19bd9941c9c2227603f80f8b3175cc6ea75c63230faa3214c2c0ca0e752b74c2830e4ad650325c8a098f8e3e243464ff3a386aa3c364fb151867993dcc962cc518f46382758dbc13e0538049792e466392a2f218850f779290f526ce36e26c9eba21c8a2a81f64f33cf84d234f64ef12c8bb278564eb2da8761931c83a1e8873571acc062d982321698dca2fea18628a8e216b2c40a3305a1f27886126875abf2daa37168dd04a33c5a2b2ec9a1f44883a20318a09679c7ea931563f58f834d676cb9a0ea90e5675c152583c11e0ba4587542830e4d2457357b960e57e456f00a801a042456b15b9c6a687858615a9a2915bc57215b9ae615f9abd15bc56e1629ac915cd9d667685726795a1f71a9a1e15e9a3571ac58e160857671a64e7355853d938cd5214f64df3708dd217464db18594c1935cb5a163805e0d3574f016974e03764d30449ea605e8fae3ff64cf3fa90020df800e0f964cb893a24a20064c72da8c0192fca3252f804a03d880155ae4be55a625f068893e89764c302a8f4d92fc30e4de64bb0a081920ba5f9f0418a322ad874263e89467e78802096813a52f64b7087824992cc3ae0f09b4592be4ae92c99ea15b9acd92cc58215a9a2d92bdaea68e857671b64ab65487ae7295d3b2dfa07d16bc5ae74e64a73578d6a74964a3005802e09ba1118dee37a79c4a9f2a48a962a7943d5d3d74e0c5649f2f38e61657ca22657649b781a43f0d98b6e20263df37ba43d8b2e3de13d850e55f606b1bc82c281a9d6a28197820be5ddf2d087ae039a2ca1cd43df0f79dde0de5ce346090ea84c595b7079b5a0ee83b60ea9ce26569af2925c072924cb6e0d963a325d896a09b5cff73f9c4e3569c3d73fcd623579cfd8c6ca2e099a319897c27e65982ea08582ba7c85f332aea25e7cc8f01173c5ce8e8648f2ce8b961ec8d662fa62a32d0804e88dc7364198fdd0a4e2368a882920be5f2f28b9f2d8eac206046804a7bda3a9608e36a608648b0679f418f8d08e799a3e1921c37212a6483170a35d91fc09e11d837d56fc97e16395bd91ecbc283d52f324a92f191bc6ca84b64673928f558f8c89a22589c281763cb28082e97eecd1a7ee4f473a68f458f1cb6683b8c018e5c7ae1cd626f04483dd888cc4a1016183284a181155c2c61555eef2849eed7c7c2067c7611328ca11179dcd8e79d5e6b0ae9e6985bc96a89b428b0a2a2212b3ca1a85b46db2b386d986dcdb62168da964cc822313587b3ab993106fc81e3a39646327892e86d81be3c48b7e61e63831bba0e18dac97625c85618c7c9e622f6243207a35586dcea233f9efb2b5881e24b9efa8075f272889f25857ce4a1bea4728005eeb1b79e9a7ba60f324ea3c520bc93a20b60832fca08182ac07e90860832fb8b31816ce063c4604f7319ba21059bfd7f5cc9e) (ReplayFast.packedGroup 6 0xf0a4c63f48f9e25a8ba655da1060ca80225d1809a03787921e8a4ea5e655775938bfe5e880560f0a4c63f48f9e41b97b2829a3ae5e64bff59380560f0a4c63f48f9e2ff968e559c09607980d92ffd64e559a3f65ea8bfe36487923c7c8aa082895d2ffd64e559a3f65ea879201583c29318fc278297ba917a5065d181e62ec968e2ff8f1e35597b1559d64e0f080569318fd23e7a3ba5a38fc2782820a95d97aa958a59a3c79563364a1c53c7d7aa233964e01583c29318fc27828a7625a97ba91797465f28bb202f96ce0e78da655886068fc956655e95762a497923c7995d966cd4a87197ba9178d565d197ca5bd97b1958c34e102a56195dc3c2015a4c63f48f9e8ee968e3f590ce3f09e0a2d196e25eea2a25d1809a2e5804e037850a2fa656320d885e3a59799942da4e5ee650701583c29318fc64058fc2782834e102a45e5d18bb22ff97b235585321178486785968d2ffcb623678bfd917c47a91764d307f83c296664c70d3840a74d83422d68b4615997c240897a98fdc96a8fd646325a897616da509777c7ae77762f31ba8679408c97225aa2f10d3c96a5dfa4c60d397c216e97ca3b88e1d0d3d77e941842a5ec834e0f183aa0f097aa5d1964e0ca8bb25309672275a10618184e10d3c34e159858e38496c90d3e4622d6a4c60d38fc2408a4d238496ca15097861c4862e5e464d316685b69349785941d77e9419355947c5b638465070f183aa0f097aa5d1964e53086061c49791934c5425b264c793197aa0f1978a1099355931d78a109a4c65d183aa4d564c75e2842629e8a764d583c259394c21818671841c97225b8b62841646325a80665c797998fdc7921eb87b25e6a4625e863bb02581e603763af25a808293aa55a1e497a28e8c1fe0394e1301ea3a1275c06a25b89760468e11248c9d2275466b1cd866a24854ab2e694aa0b78cf18cecafa2bf8d35071c03200f81c57c5ca167c548b32b589e622c8a898bccb66388465b3df9119195c65a1955da33909da1498c79e3a54cf737a8cf5478d2620c391e18a8c11a08288aa02fa5b5687ca06687628f127a4d1777c05a8a85b5f0169ddd06fcabe06f593b2a999393a5c0666d74c4f3a58c4d1cec0661ce60a72d3a4c51cfcb5e1cf528710592853fcc4ca95d454315f85413e0cc2a9584e9f0828f8133fc2068eb482b20a8cfd2d5cb563fc46fb3a7a0a50a6c6fa0a658636188045845c072920582b114982904cc132845622304ca221601d806011584361080457bac4b27858b0e8bb55d35749ee9885ca5a8fd41bf61081bd876c6de8ce593b286993953ac2ca53a5f3b2869f397f5cabe7f560a7390a0a51cfc0661cf5f077c1a5057fecd7a8a3978d767c27e8a6a20d74bc06a839567b01a812259e5b5f2d7a1da0c5408702185be0d6576f00380065db9d35696c0825c78872885a0f9693c4ce8bc59eb2d49d354a1c46a0448ae149dc64230e527315d857e6ca47572ad875549ad26a49c9aa60ee9b0549cc3b20ea9c3149adb5e6cf83c6696526769399e948ccb528b9522b28c81020ac520b1639c61481d4fa5438dea54251f72c09ff92c8cd2e947404701182d60bfa2d5283c18a15c40472c89d9e09f80462b7922a481872a25b928e38b996e9629f5a8ee92621ad8a0e28b8a329798cea49d92664668f26425928682e92692c8d90e767404776780466438ade09f8a2e65ba3b9011e5ce643922a48180262c88b2a011803e2c58b0600c91f63d98e1649c830e48c920a37aa5e21178cea3519d2d978c9e297865e733a86ca3cb51f71ca896e625a5ce643927247d922a38b920694c89e20c3a5e384391e1973d90e2b7996e97360771bc82c281d8ebd943e50e7b165df81ba50f2819f01767d1ca0c39249738c6ca7c6511737a8e2e738911549ad89649a49bb2358a9626e89c22b1a09e767629f05aa5117e8c0d22f39fa13c8ca96205a29e9438f2243489ba2b1522b48a830e49f65db25f9a316dfd0e28955a8b6e79b7e1099a8969fdb926dc842669f65d70c292b5974ca3258a65cf09fa3b9972c19e54065c76e99c021059cc947dc30e47d65c325b872628b962996fca2e2ae89a596ec942329a521379cde653365b713381cd96cc5261c652730c39239481d2720c3920596bca2e269559728b959596aca7629a8a09969cc368bb58372989835968c9f627a8c4a1928a89967caba7ac6347326a345412d04a40045cb02185ca0d6659b1ec80e58f8c85e05558bf646938b07a98bd26dd8da0ed9a55260cabe758489b4eb889a1b086ca4e2a48a4e1489b260939e65b938a80293865458cda4669096944816a068939623b889a22589b62918a3a85d4ad323b8cd68f849832b493aa4e793a22608e5f65b8629260d3ae4e98c9e2afa0ae383939a2a48dde38b8a2225291d64769fb24e186261718e5e858938a4d59fbe45591620dc84f64e39d7e3fb8be226087a20f54ad34e98ad265b93897b0c2ea2a09ec12b4ce324e793ae4e4a00a4e186d62b49396)) (q (ReplayFast.packedGroup 6 0x33a8cd656b65f729f8a8219b5f0733a81727c165f339b86d13d7cd4a3d741ab87881aa0bd65ef2529fb193dcc7e93d65eb1079c59889c6aa88965e36559515973d64a6a165b71518e9a792656776984597eac13a7ea55ff28082f550fd43e0c395fd785c4c6785653704c865581cc616184a47922cc64e19281322a2412f03089e62a288b204b473f81c873d8dacaf20f94dd72b785628da8dd694d47833428781934c07e92463eb14e9a6a4d563cb01a8215448d6aa448912587be1ee207a1ad8d6c1a224f88c24498a828f260f7958a26576dca6219d5bdf7189b2a0f0997d6dece32657518f28b82a64635a7f69f9bde1069b796f7ddb66b5573b3708e515cdc2ae83d570f0488fc95c2c58e6f756c35b0970a15f97355b1d70e5b1857e5ce61cf2c0a565696da5a20161af005802a05861530268b968735baf646841a6415b9f6e784866665b5b19d8a829349e556ccce8e19d4cf31caa4d111cc4726d684666cc447311884726eb4ae72b98aea33c5db769f84126a95b7b6e4840e6fb5a878d69a868fa9c016a1e1521049ab922ec7261ca88ba0115a6b76d9b7a69a841210b9a8569adaae1089a696deddb686b84326de650b3438bee36d64df048a509154ce8e1548e029378dd97c5caa27c5659b95d8db1960cdb22e98db9934c726934804595dcd1a0119695616cca288a403b00e9859958c03600781618fde3f6674650b01a81616cbc4766cb55df25a95dd941c3c271364f36e1842a6f364eb6a49b226ae64d324f88bd931c02e005826d92dc1aa8825b6b28b9eb169dda766da59d701a9d2e67564632888ac58afc81e8af5eb32ae9e42960a59d78de5827ac5b2310384166c85b6b6da9a9d08dc01e08d9e358fdd9ce10599e1704e1863005bab00d801e0545b6b704841e6da5b630069b6169dda766bb840e6ea5a771059a7567ec41e68459cf67e99f210a99cd8f6cb6e2fe4d2b34a8e468e063af6f69a4e0bd4e933a48dc23d562f72f09671889ce8e7dacabe7da554f55392ea24192dd553c91e242954d858ce2e288a16228fa22585dc6c285d61473a68679841c40688882ca2a260bf08a86a609b5d3774f8fc94a6c30e0c49299601caba8f657cb13d871906dc2961bd81b55f0c4c202a88aa0838bc514fcd4e14f50ef35390ed2f1c12a07343e30368bc60f857bb2d183ca74d574b2be97495eccada2b58d3d182c60a2824d230118d3a3488d315eac416079846a4a1a14614c57a38929951164c24216456a75a998f5232c28691e8621071c72601198060718d12232579b2da8b667ac57935e493e64cac3064ca57930c382fe536578b4ca830e536550b0bf95095e1c0ea4d056a75a99b495dfdf220ac550b0c395095d1db361289bf928dca364d356fb0c492c55b2c3be6fc56a70f29a555a3c6ea06d511f11e911d593c48614c55ef3ab9891120c3ba120557b30a8b723b68cbd4b4c8aa365a4f14b3c606131969d447cb9a0de4e2311b96a50d3d06e447910a8b48be9008c0225be9e1a0d3496f29e896d0d3ca7a0d380225be896f29da2f50d3ca7a29d897225d867219d85f615842fb25a89e6274880a203885e828425325f95c5008c02255e96c9008c2525ea8b46008834e29e896e25d89ee01782fa5a382ea5df83c607a806a9318fc23f59e0a43384825d1832a02c804a8b0856e4b387920b696e25e48ff25ee44832e5a47d0bed2d20be97c2008834e0cd897225a95ee16e848238855ef116886689252d34b4825200889e627487fe01a802208195bf02a81094b4c0220be97c2017896a01da0be1e482525ea8b465df83c69318fd64b490ce5d196e2942486b01d87710bec2fa0d3840a01782525ea8b4616383523f4906e008886a5e68b561e782125e8486b008834e25b89764b497460ca80b28b042fb0d3840a01782525ea8b46163835221a979a0be97464b4c2525ea8b960ec802201d8fd64338fc2782896a5dfa47e5a384821d887921f88bfe35c97a1120cb0a27542fb00880760ca80b204287e25e882fa07b84810bec96e25d802201d832a02c804a0d3896a275813e78a8afa00880b229e89ee0e886060be862657b92d12ffcb460ec8b962fa486b0d3840a01782525ea8b4616383523f4906e21a8021094c0220d3840a25aa2ba5e680662d78bfe55e96ca09490225f0858e0d48fd241b886b21a8b5620d879215ba1c1408c5ba408557b0a98021094d78a008896a8ae979a2d780660d3840a16083523f38fba0b3a4b6094978625f97c216990212ffc0220d3814a084977e5e88bfe11587165e2557725f886a2d588fa51b4bff008896a8ae979a2d780660d3840a0cd97b2116883a91896ca2ff856616e83525f08fd241b88692ffc02225aa2ba5e6902256f97c1120c9d65a340235df964e015834e10283c29318fc23f58fc678290ce4058bfe5e881fe00897ba358a45e14c974611784825e4979e5ea8b461ec96e1008d64e2ff97a201583c29318fd23e7802293497a9008d64e2ff97a207f8056) (ReplayFast.packedGroup 6 0x12ace5e1a882d249e8c4e39782d2944816a8cb830a4a2904e5f2924e55b911655742d3313830a4bf8e5e4bb86a246e91b2222a32e1598e2e09f8e764b9837280a816a5a79fd21a582d20b393167bf92b6286a3b23788df212aa46e43c930d12ac37238b919646690ea40f900e7eb822212a8bd23e18ce22bd50f34bb93163288d4a46d91ba46f91b238b827e94aa5e63388ce64c090f2587911a0988c6e67b528b4239e667eda02e585a5964c5454b095854a7bd48d30b0968d165e58a0c3859656642df0df82de33b4597643931a965961a4a3928a0b0a4ba09f99663139572165888a012a29a09896267ef8aaa57d88d27ea9451165d31a65ba5125a7990e55c8c4e1a395ce56e833a16596254c6c30a643931985bc4ee14592f941ec15e2ada16d234ca1a2f887322349079493ca2e09f826a0ac9fbe659924e0ae9f1e0ba604737aa4497dbc59a7bd579b25aa38a89c8a09566c30a0c3827e643a02a566928a4a3931a0648e5e222a2c1164caaa3138a1a164562f8618eb35e68bf939de1ba94592f939cd05643a9052750904e40e8dee8c5962e3ac8e5a39d8e722899f6e2ce8b96811651714084f64b9645b2528c9e36b459337d859110dcc6610d54d3916821552dc696313911653494b61b2a4d713d9fce80b54b329294b296c5fdb7f6a0b1923c6b67d6644b7f69fdd5f1caaa09097c5756cbda1499d59911c50691b86ca7f364132f59c4d900c50691b8cda90063e385386713c8c8d63c860ff311a0fd8dfc0828f8630b2e6a5157fcca827fc5b4322e9b417ecc5b27ec62fb3a8a445154c6a615461a72bea1a514fcb3a14f51174458c4d127cd5a1274f272868f25687c9ee68762b30efa48d885e60e8ac45b31c985b122dc4c222d61233a6a6155c3c4465c357bb01597b974bc20674b557b3619579829c05a829475728b875561bc0829564cfb3418cfa34480462cc586b61b98692abe3122ab60ff9688405834caa6904405f017a0fd812c2aa95c504327e904180fcad68df5ff329ca2151d9ce121d94fbf0448fbd598cb468c2449f127966143bcb9243b45bb16e9f2d7d1d4be2035e9b74fa0d1655e5767a699555a5dd8e5a5a449220d0ea2205c1b33aa5929795be71539ef52fdd79a2fd5bd7096855506ac2861bd81a96a7cc9e25096369485a0b7bd8b055dfcbb25a44f8f2b58e4e3e354eb2ad8a2e25a8ada3a686e690698c239294ea7bea31233e8d06361855a1018b3219c8752963482b24d882a2688b3158dc82663e8742250825a92f4b2b20596352c1c27e659977d16ccb062caa121150dbe66ce85ba16c859a16d83727069a9e6f59a0a1508ed69355efb0a18fe218858073a08aba601a1d67ae55e725a8a2e58a8e4a0a19ff222bc78622b55bb09fa29a659830e0b0990e7d6a4ba4a295ba4a395ce55c95e601284f61a1825a7be9ef5462c6ba4625efb18b9b3576bc6aa0faa5f9655e57676b568b0fa9f4558dc8d281247570998755584ccde8be4d4712d8d45070c6ea07095fe22f551b0b086ea546968d578dece7ab48b703088b62f155cb763a03d56dccea964a2c526eccea26ea531542c25a879531322f804549fc32a0cb84d53d1ddee32f4cb3011a205313c30e5428cb25728f4658d927e1b286860c2996e4c495e29658e3a584a5e6468905e31355932af9ef949fc30e56da58a5424cb30c38cb12a1ca622a1968949ece8e0b0964696580469864cb332c950a655868e564927a49fa619655c626655635b334a359655c30e0c29312542a61e57886c238ea58a965a62256d995658466239628c4e56d661f3d1830e58d661b22282c2978e4ba8b065b7065a2c192dccea53c64171b286ce535634b1b086ce537632f1b286c2567612395d872a84880454bdc6ca1b092f586ec522140952d579d5e655c837256e5fb71b28cea9799fb68b161431c69957655a5e57a7c6ca1419e9d81bc30a4be5e9f97887194c2ca0a2f0930960dcfae05d518b4629db13d1d90e5424cb30c29311313d7ca55a46af32ca32d071db8a1ab8e82071a1ba328a14229698367a78c4e3d15b8b3809b897d1df468d24d431bf8e4a0a5a472151a4b69058d4175ae06e75a8e4676464b70a5a5b67d04b231c08b22878804692d4b231c08b22070a619959ce4a1bf8f5188ecba688e9df93d4cf529598f557b2d9a27b29b6575ac6f275a57475d199a1986ca060bd66171bc82c219e661327b9d3d983c30e0bf924160dd836591660b21288622a26607934845997eddfe11641c71ca81c57abcd2e0119ead975ca7a0ba5f970689f953dcc1a23dc632333798cd588ce9a53594da53286ee8c8561f0af81ba0124c4f7c283fa31355a7569830e58755ab0c39621569c30e975a5fa56a85060bf94fa944990e0688f6a34f95a6717660338ba46d97fc19203365fb0bf830e96294f9959ce823db63531bca1f9891de0a0134ff72f68ff558ce5667595607891845956cc11a08555af24fa351569d5b256b960633695a556cd5b258c55af))) (q (q (ReplayFast.packedGroup 6 0x1ed81f65e847b770092ba07a99c51c1e4aa72f469b1a68cd633693bd17cc1f207f85f11b4d3364cc87324cf469b52693d233794691a5d8f250b468f4d086870c2948517cd7a267145e73c992c1164e3f6673840e67e44ff102a06110dc3b669943d3102815d0e4de4278d438724c881e8219d610c3c22e899430b0b58a0d0bfc96a7a642d3763a3e10b3c4fe92142cb33a88de05ca135088ce0687541c70ea9ae903ec30e0bf82ce18982ce31382d252e81c603e8e2e3c694da1a197c653e830a0888aba28b896a536828652e9bd60b295063da85262f683865329eb20ce9b1a5d0962d0e1c6aa70042cb3a38aba28b896a53694ba49292420b294ca7ac850e0ce97066ae9a9a3b8a59e7ae808a0a9a20674f8386085430b3138f1a5438f662ac8e6e1a68dee8c58a2645d91825389e6643aa0268fe8e5a33495062f3830a7e392d50b3cc4e0b494ba071845e4929242491923e03e8e2e3c6a34a537862a0e4867e1a5868e54394ca7bf888a0fa94fa2868aaa15ca5b60f495063da85262f6914e6e199ae0b386d240da26e8ec8e7e39e8b8e4008df243e43d30fa8e8e3c683d10e4cc4e07182d203e83920c292d67bf94fa28694b25418566117924648f8e2e3c686a610d94ca143871a912904e4158df2378903a79990ea784a52a82c9fae39f8b9253890c243e81063f7902e399991910dce8e1a983ea0f4d85a16785c22a186750e4cc4e0b4924a49080fa5438ab27629db215c8dde48191964689f2e09a90ea4178ab682ca5b253895060419fc2844a0128b042230b48571071c2d252e81c61ed82d203ea41653582225438c4e0718286492924238b86865f197ca91194fa4139056541896a28b86fa79990ea9798e8a53c94e23e38829088cc4e1a5a4d5071c2d203e81c618a9efe313a41653594de52e94fa286835254184f63c687060c282224b5435338ba12e7c38a49088d4d653794ba0dc9b3a5aa969e448a4b670541c70b494d653794ba0dc80fa3c68706905950e3d994b628b986903ec2fe03e86861a5830a0b492d654394da7bf862631395121a5950e1a194da1a394ca071950653e8a1a5379b8a19f94ba1498a4a2f69162450822234a83920faa22e17c9631088d4ba3138a1a54486965438686536868e53281c654194de29291623fb915675f915240e8bda1498e322aa923e53586ba0dc82ce17983d60f4898a2618dbe0168b5a0d48ed608841c73d69f9207140fb0bf80f90b2cca276b859503ec2ca03e830a0b48c4e54492d63a0843690e950652e8bda16494fa45187b718994d9164d4ba3a0a43a541a3f234b94f2334924a490896a28b8aba601962a096826616494e28b694bd164c8e61ed913e90b443718982d253594ba31394da8f395062f6914653e828628b8e4a2b6896a4c2962a2ae8bda1b9a41a1888bba3aca29a5798d3a76492766e59c8e1229b490b2c2fe0b243ff6e28d2a2af9d4e82b9f368bea4050b2c2d252e8c4e03e862a7bf94fa2868566544830a4b583fe11794de3a0924a49086ee34a9b8a0b286a63388bda29291564589006450859217c9fca82b86722af83da53b843658845f349292423149d4e35f94ee23f88da538a0f253c45931a985a68bfa4050ffcc4e0b4862a7bf94fa28694de53586ba52e84f60dc94b25418f5a95a86a66cd42436f885766ae40fb09086260bf80f90b2cd2a1bb94ba1648526345950503ec2d20c292d654485f20908ebe28189de2228e9a1bb8c4e0b494de38c950e49292420ff94fa852823e0ac80fa0b243ff2228e9a1bb826a8a682b20b2df2203b82ca0ff8aae166a14517cc24218985f20bf82d231694d517cc2fe09082d254382d253794d60b4830a4b594ba0b48c4e38c86ba1c6905643aa13253e826a28b904e40e837282c85f253882727d742430c2824233c459352e968a14394c9090ce9a0908f4a18a42430bf89be0b492d65358c5a6308f6e0b494da54398c2906a41e3138dee49282423619ed61ac9bf631a9bfe53b94ea387424331382d2536950e37b924a4908e4a2b6a41e1b98e7253e8e1e1648242602853668582aa7be4e730a1896a28b9bd628294d2030a2c126fc2d231382fe53692d654394d65378ab238c97c653e89be316c4f652e49bf38c86ba37b9242491923e1c6a44a413905226f8a2640e9d4253885f27e7837253b8c5a39c4cf30b497bd338d5127e495050b4c30e0b44bd32af8c9e84e9d768308f11165c6aa3289d650b4e58a16582d265ba32e1a3840a3138f1a09f82c218a888a2f4996696584aa92e8ce2497959e012826248aa2ca54b9fda5684ce313b8e2e1c68af64159552576926e43aa0b201295f209892292f4e06e85b862a8cb868e313827e1c6904e799a02e0c292fe4c592e61a983726cd969e80a4af713ba1410b4c59639786260b444ab01181a233c98610b4ce5e0c282c222282d2478957e497a5e24be42d356082d296580460b0a4ba397888a1a884aa2bd8e8e591a2c12bdc69696580460b0a4ba4a0a2c1) (ReplayFast.packedGroup 6 0x729a48a181883a72582da4cd47837329c0272c8d6e1e08dba4dd47838a59ca620e9365124c10e89299c601a9c0273280b6057815604881266e9845a11a84921e09cb217c8d6e4ab929e4af88d68ff92b1043dc0273280b6654895673d807e6e9810e2bc9cb235b8c2672f8dba0f39375309dcca70080b6654895673d9ba601f810e2bc8b6e36283b69249b56159859e8e99c6e68e821e0148c2667192863fe8fb60924c276938c25362dcca70080b6654895673d9ba6971807e0438af272c8d6e07797aa6718c266939b56026846237885321e4901a4048f9a77380de0018ae1309dcca7009cb235b80b67338db211b94464f188d6069945d2bcc1de08299c60259286044846a3ff8fae0c18175043c156043811a67181e6025928611a8ffe3eb81760b595f9255d9527009cca6ba80560f0842a48c8fd23e789560778c260778af21e480e5309c20a671809603649576549cca7009aea10a83c248c8fd64338fd23e7906e015815e11681220558082729a0a672c89567338c2672f8d6a92a8bfe8ee9b568a899c5309cd92558896267187928ee4957654842a0f092323f190163f590ce3f09e0a2d48d569178cf26d599c693b9cbe92a8ae905bc44a6e9840a8a59ca605b9cfa733416f6129852358846e25587921f587fa05b83aa6d5a4da0a88a0905be17e3a58fc6242816d255c06a1ce83aa04280b26d5473b85f8fc27739ea67c799c5056daea700806a31488ce0848eaa72f83c6309a3620569ba66a1810e04689566719cce11a8d8a8248962331a2861e48739309c2123aa9cbe0f188ce314840a1129ba62559cce362a1c625899c61e487e211a81121cedca685f873a3a58fc22a4978e77390d60f990863098845255ceaa72f8b460f189561e487e25b89ca64408fc685f495711b8eaa72f8d5e0f18956580887e7299d5e910a17d3aacd9e95f4e8b22194a939dc05a2d0a3ba87296e136fcb6272c8ab2330a09230c9cce8358d6236f4e736ba8b46654809670083c20159ca692aa3ba5d38f923e89a8678290ce12096e2342db566389ccd335daea7008b62367986e330a0927298c367338b5e6e99a865999e392acc7920f080563528d8273393561129ba611ba2de14c800e8c347b72d183c20158fd23f58f9e433a3ba5b899c61ed9ccd2abdaea2d1995270083c201589623629cce1b69ca692a96e243f91024429e0a3f18f9e0c5a3ba1029a86671a5a69179b55206daea7008b62367881a1028cd5206d86e7298b5e36789621e488ce0f08056314a2e61ce8e963f08fd22a4978e7829dce3e790d68ee908667188461ed881a7338e229179ba66d584b2592498b1858a09256c7360189a391e0c06a6129852084a4226e9878272f83ba6d580b2210c2a204287d21fca5511e0cc1e08487f639989622559f1e02c8d4a364887e6719b567339286412a309124c49272c806a9089ba61e08dba553478372c9c02732a296729954e20e8db24b7884223c95263469545124dc0201a9cca084a4226e9a5c612487921fd895a72f99c635a811207a8ab1124c06a084a4226e99c027328962255887e1e099c6124928672f8daa3fe8d0a3468f7e59c8989124cd4a5d88e66364843e02c9cce1248aad399c06a08496ad378ddda35f9ca6016a2ce8294dbf56188d6563495b7329cbe2ce9c0235a807e046820a056843e6e98c1e34b9b568a89cce36a96e22e4846e25690fe21fa54934bc4622e58bea433a4cd33cc1e65934af37009cb235fa3a12bacd4e5b64ab38b79cce210853240690124419dce0f98aea2bc8be9210c46a1188ab267147b7362a1c5083c20e042478301c95bd075cba67fa40ff1b39c9502dc7b648794424859c0233c80b607580f203f82064dc9e561e0982a6ba83c60ea9cbe6d58bee2fc8d8253095d259c47832539cb2732a42a20ea29672941d77009952075937260a83c26ba41d76548cf21ed80b62539cb27009442732a42a36c883a4dc9ca60f083b602087e61f19aea6d5a49a73d8ff2167866502dccf2485944248787b650981d6084820601a9cb28ad8782210a0fa729879e72f8b623609d8e4499b4202da562112a3461579b59210dcb27328dba20e8d2d075d42633c995235f9cb20758d9e72fa4aa1b6cb7681f41d76549c0273286da075939e971842a73d9ae91b6dcca51087b633c94266548d7e72c893e516881672f8daa92a87ae334a07e74ea0ba8a19cd2424948a3aa8841075c7b6050942633c8d7e72c893e516876e08299c67009442611a5563649ca673387321ea848651b93c257581d6801a22a523940a4d086da28b948a920a59d35fc7b21e89cbe34be5567294cf370087b65208cf272c8d6e35c8d627329cbe7a19ccd33cdc020828cf28019342062948533cdcd65204ce3221945d335ccc230d9a85316d2aa1cc92b5313c46a6e94ba37338ab36939b552abdb5630494a92aadee690292ed2a1d17a8c54a0f1e4895526fdf1a4ad40a72e880a60df498b1209b5520ac8aa83347b74ae9c02)) (q (ReplayFast.packedGroup 6 0xc980722db80b6052821a6d584621029cca7338d560569cb236c8375056dc027338d566e9804e02d88361fd8e662179f1e5ac9ca667193c62d39ea63338159086c0b20458bb2530967204287d61fe82862828bfa390a599029daea700824a72f83c60298dba7329cb235b842a01380b620d821a6d5849267182060dd43a7307846284fa4cd0ddc2024af421b6ba9c0209280a636e9cca72c8d6e013806a10a80b20dd821a2ef8c4212d83a66308d350ddc04e02c9c0272f83c672c8d6e10a80b620d9cce07f90ee081834f1e48109092dcca70080a672c8d6e01380b601a9aea10a8b5220d824a6d583aa0d39cce12499c60dd9ba6307846231c91124469dce76f8ae200199e90ddc3765e0449335b81f211d90e614c9e1e8b4437702d814a31081220cb9c020ea804e612985202a88b61308cfe0a882ae47493767c78a0a012a0820a98dd27bd434f0ea842a2d4a4e211e91124469e0a76fa33200099e9092dcca70080a672c8d6e6ba842a2d4804e02d88362ec96720929a4e12d99c66e983433079daa4a1424b01396727329c020299cb235b9aea10a8db207f84b2086c45a4e841ff7339cb202d816f6719f7233840a77329c026ba842a2d4804e02d8836611984e2179ca601980a672f8d6a0f199ea1cf8fce3f5897a3ee8f8a433a2d231d8c722f98ea62a98c163068dea3ad9cd245d91863878a4e42c85667ca821a09240a76ba80667329c0210a8b522f381166d583aa67a8e961cf8fc23f58a167828f8a9399cce029845a4d540a723380d2611984e5f099c611d809e91f80a60dd8b9e1ee907642e85e21779c961949c6d045c0b2399404f045982a013415f1328d2103fc86602d404f73281166549c0203f840a971816e72c815e89e98e21179b565f99cbe013a3068ac415f7339dc6057416f65480b620d885e729815e733a27a638845e6d59dde5f99cbd057dca62d3995202d88365f99cbe0f3a4aa8e59e522ba40ff7329c020579cb235b80fe4e88dba5f9811503fdc02654815e72c81fe7328d6e04580b6052843e4af9ba636c816e67180964a1846a04497aa3ff929e0ed8fae3459b5605d92ca13280fd05bd9527009a4e6d583b64a5415f73281166549c0202d88362179ca62d3815e5f99cbe35a83ce92a834e8e5415f02d885e7298b4e0459952700883610f9ba6307815e72f8d6a41aa395057c11602d9c02654815e7338b6e3649df9057c85e7298b4e20da4e6444911a7739dca8e59cbe5f9843e6e9846e418411765480b60459c026ba83c20158836219887272c9ca607f8b5e1e88e961cd840a6a190723e8a3ba03799c6026a5a66d5411702d88367009cca6ba8b5210a995201583c267a8fd63e2a4e67338fc6405811672c8d6e07f8c7214c8c1e1179ba689e814a4a5411702d88367009cca6ba8b5210a995201583c267a8fd63e2a4e67338fd241b8fc23e99dce782984661388ce2179ca61cda3961e487aa1e69cbe056815e3c799c607980964a19ba6638a27a6d5845e12fa47e0dd9c962e785e21af89ce05d81824258116223415f02d88367009cca6ba8b5210a80560f099ea3f58f8a9399cce3f4906e2179ca68e59cbe2e9815a3e7845a20a9566671415b3528d9231c8c1273340b712480b5043c4525d840b7700815a72c85f26ba834204380b6892806a671816e72f8b4635c83c61ed8792255815e058882e2ab4957102844a6e9846a044853240690124419dce8da8be91eddc0272c9cbe35c834289299c604380b65809ca61e7941a50aa03636d8d1a5928c4e4ed416f0439c026ba815a72c834202d816e1ed81060d047b70d0810e2d8984a61482ae0a89c1105bc16e057415b0d0810e05680b51e0c3064d143430d0849360a810d0d0d95212487821ed87926ba9c020d09cbe2018082255840a77c9a85255c1de0f089565ee43431ed9cb27009aea0f0810e02d8b620d0840a6a1964a30d8cc26038aaf4d988d64da43431e481de6ba83c2015984a6148ab236f844a6e98aae7298af28b983422d69cd27979c6a92b4af30778fc23f49dce3e7a3ba03799c6003809a3888ba12abc1de0f08316255cfd2206cf9e03947b71e4810e7009aea0f0805608299c68ee8f923e58fa27828fc643387b672f8b465ee84825b8840a3429a851eddc026ba83c261b8cd6729840a0c547831e09cb26549c026ba83c235f93611e0c49204381de6549c026ba83c21b6820a72999c6025878272fa4aa39c840a5d3478302586da7299c026ba83c23678cd6254840a112887e0c59ba63f0811211a9675124daea700995204380b6057840a12487921e09cb217c92ae23589064ac92be1dd8ab269647836ba9c022069cbe1ed97b9124dc02654810e02d849272c85f235f92a9124d9522068aae72f41d736481d5043dcca02d9c02043a24a6718492077821272c8d6e1e09aea73d9ba69718c1e4a1811211a8ffe4008fae3e28306845817e73488d62d28c711e0dcb27009cca1e083c60ea9cbe6d5a29602c8bb20e796ce) (ReplayFast.packedGroup 5 0x343f910278290660df80021cd404f03f80a672c80a270080b66ba804e72f8d72056840a6a198e25e088725929b566719ca6117879e598415b6ba9c020139cbe0f180a672c80a202d883605b404f6ba80a203f8c2a02d984a6148b622e98d82013840a6a18f825e0885621d832e1958e8e3488f0a75e9d51013c0b601380a203f9c020569b560ea883621c9ca63a5879279b415b3608ba62d88c2a0ca9e6e59c9a4e75e815d03fc0a672c80a201380b622e80fe102815a2de9759056c40a7339c0220d984a6149aea6a1887272980662d7815a72f83c61e7873679496e1056c8762158656592815a74b84e5056cb620cb964a02c94c293b815903fc0a260a80a672c80a270080b620d9aea03f9cbe0f1816f21c926272940ff6ba80a672c9c027338d6203f99c607c816e6769b5505bdaea03f80a22d8804e2ec94c259c804e02c832a02988ba056c06a79595d103fdc0273380a201380b620d80fe6d583aa21c815a7299ba63a587921ce415b112935503fc0a622e80a201380b661298525308bb20ca8b6201a811a7c7916e1f587fa2fe8a0a31f8e4282040a703f80a30289cb2732815a72f8b3a7008d6a029804e02d883605b81fe6d583ba2e5821a102a5c65e099c61208fea4338bea1e79dc6729421b12483a66719df66e941ff7329c026938bbe671967212d9ba6971834105bc15a0288dba72c9c027329cbe35a804e7338c1207f840a971816e6d583ba11e8e8a74b99c505bdcce72c80b67ba816d07fdcca7338c1202888ba0568dba72c9c0272f8d6a01380a601c832602d883607f853e046820602a91123e2804a432901e0869b560ee847a8c290ee23a8531086c0aa733807220d984a614810a1e49d7628c827a08681ca8ef9ca61529e05028c15a029804e02d9cca72f883621780a217782122ce9c0235a88360dd9b560ee8b960e99ba610f93550ddc072612985202c96ea04282861f487f226240a37299cca72f9c02611984e7338daa0dd9b5602885df102967a97140a311e83ba0c68b92304871e2ce8d6a43b853e1e98796444911a78290ca4319106447837e33b8e3639e8be61b080a242fa0510ddc21201c9cca70080b20428792086824b102912d086cb3a14f911a77282a6256420f02a820d056c04e02997621028b6e7329c0202d883610f9ba6307815a0759cb235ba1168e982ae7349ebe68e8b4a8ae8c72729911a7729575075c7f6075415b70080a6013976210f9ba6614984a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(2,114357),(4,7172055114212445188),(8,55399466),(14,53565603),(16,14317174956040),(17,105667),(19,17617461999644),(23,6505733890464027142),(33,45173397),(40,17623910742044),(57,18151616028681),(58,32829983),(62,29),(67,31870765705),(69,31327604361),(75,2309849959943228694671),(76,27702433451),(89,4439755827360402070),(98,38072863),(106,6838367380127364),(107,3735817413582200452),(108,3735818307338051204),(109,1792636978496113550468),(111,8918235369273498),(112,14321487273631),(113,4618311958440202791),(116,14179607584911),(117,16455282543241),(131,14389251740292),(136,1206541478491545654877858),(140,64317079),(141,2310120247046205154954),(142,12252775786643),(144,9019453347225621),(146,32250028589),(148,2328115147495326378005),(157,3970782161138690180),(162,1922197201079376878724),(163,12599998097555),(164,2356470166586377715354),(166,17548075163271),(173,6633563740602405424),(175,27824827531),(178,2291985805800398353),(179,2787497856710645404174),(180,1144938178544641066222746),(183,596053197844496596880902),(186,21381065870),(187,25543128214),(188,25543128206),(189,25543126158),(190,15971291318920),(191,4511425705306069136),(194,61983),(195,28501436053),(197,20075359784997),(200,5282162786392100880),(207,93237),(209,41434129),(210,34005150367),(211,9914027673673),(212,1173551972789899779625),(214,24204364420),(215,31320004773),(216,30646815364),(217,30648912516),(218,16310720350852),(222,10351222040580135),(224,32123735686),(225,1182624552886484941218436),(228,7755433902168229),(229,24473325190),(230,30917876903),(231,30915776134),(232,30917873286),(244,53551149),(247,941758346789254090250),(248,1024624368479409277956),(249,10492233332577802),(253,1182384384254850135297156),(255,4602587379634888354),(257,16103756617354),(269,4617537900775753737),(272,15972892217385),(284,9020278815875631),(288,20217631886863),(291,3392699689545523247),(294,67494111),(295,12885122160547343),(298,17480965242513),(319,20036260909),(334,15965241806889),(336,1755707138007065452591),(340,17418690054292),(341,48048275),(344,16654588274322),(346,8597929985124405),(347,26881365641),(348,81040),(353,41480222),(356,8315216174537236),(357,17418840029357),(360,32528492181),(363,32931145365),(364,16587612308639),(366,29583833781),(370,25412323989),(371,64309909),(374,32946377446),(377,2598550401980053520),(378,7259960295104138),(383,9059252440496820),(386,4439367835580989111),(390,17694118477491),(405,7826077127376555),(406,187175),(409,25550742698),(410,529828845200978394488836),(417,25181724),(419,41467932),(421,16519545524252),(422,4584115650305515036),(427,4367838968524921506),(436,3826243861036153884),(438,31863181509),(446,34020895415),(449,4619862287038059068),(469,55941765),(470,14595962014340),(471,15695473642116),(472,15696547383940),(473,8353979338942613),(476,16315023723140),(478,8600133716494996),(480,16513910227484),(483,15833181032070),(495,5912985871642284561),(507,4439755275993715350),(513,15970888681608),(516,3500504126356786308),(518,27841062248457),(523,27835835019),(524,16108059989642),(528,2051378980898033962116),(531,156453),(538,16315023723145),(544,28963816403544),(546,92819),(547,11759150178276422),(548,2292092596138572814),(549,11759150178276366),(550,4581719879298603036),(551,11759150042745870),(555,2356525020743949184644),(556,4006951489757084331),(559,14321487285390),(560,16383207117966),(561,16383207115918),(562,1163753641891093775216306),(564,3500961729890296964),(584,17209454072986),(601,4511425704498387076),(603,14525090059429),(608,8918854247750298),(609,11969020535539732),(610,4006810751189470870),(615,17557486934716),(616,34017225417),(617,15147331848340),(618,34021157524),(619,16796599290004),(620,16799419706004),(621,1736990112672209195556),(622,8740413413935),(623,1957953422220024379408),(626,10501660),(629,28362481289),(630,52242568),(643,14390073040969),(653,33864349724),(656,29038552712),(658,13237654151786025),(673,13273114618411061),(679,28507685469),(682,23123247153),(689,24202299093072),(690,32125832847),(691,4263986234944020),(692,4476193597595150),(697,12885191690591278),(699,58531465),(701,2291985803786608173),(705,3897947000168064145),(712,17546997218948),(714,22962928652814),(725,22280832846357),(736,4331668885742373526),(752,8142874722520726),(753,7259960828305030),(756,2338025220769046174396),(765,4331669436036655816),(767,12674084645129765),(769,63034056),(770,16519559434782),(782,8425243860378778),(783,16451657373322),(785,17271987721866),(789,4476743353395732),(790,3826099264385464336),(791,1607748180564536662731284),(812,3717134510257938052),(817,17349582624940),(828,2805926620675386121737),(829,11971292707461705),(830,8988677405264034),(839,4602202692574348450),(842,66965167),(843,271300924698901486188122151),(847,17487022103726),(848,17557337500319),(849,4584082397619377831),(861,3898442266671648901),(883,74784054865502219011070316880934038),(885,3970287446398942866),(886,17212950832818),(889,300386090746824129934284834),(900,55404693),(903,33887201460),(905,33887201429),(917,1118121352194846396996),(918,50497644648),(919,92319),(921,31327588998),(925,1025688345957397175817),(929,8918925657080994),(932,17556413734078),(933,2678969353654309),(935,54889103),(940,8460291867259093),(942,2787496765994171126798),(943,34291707055),(961,17626207213756),(965,4511425704489986704),(968,4476813820862029),(969,8744182524478),(970,1173569882257803485246),(971,26267916753982),(972,1216004459163160929973386),(977,1192254240421764630403226),(979,14179603914374),(980,17556547165374),(981,17557085609150),(983,34560669809),(988,14252498304657),(989,23130349700),(990,7154040715702963204),(994,208749),(995,8142461599575702),(998,203529),(999,207625),(1001,199439),(1003,207631),(1004,28642218677),(1006,204565),(1007,1838984329988415503),(1009,201509),(1010,27425581706),(1014,5316783586016496644),(1016,7825802243693735),(1019,217897),(1020,62750375),(1021,2292093695781527081),(1026,211759),(1027,217903),(1032,32944531133),(1033,41439262),(1034,201515),(1036,16731107334316),(1038,211767),(1039,215863),(1040,8811237387873924),(1042,188203),(1054,8811377792997520),(1055,215881),(1056,3681987733367379076),(1057,213837),(1058,7659925611664938052),(1059,211791),(1061,217935),(1062,11687544483519044),(1063,2310084218940546442394),(1064,208721),(1066,196437),(1069,32930617509),(1074,199535),(1075,208745),(1080,220001),(1081,1034856863838970322959),(1082,215929),(1085,1913118077396995599),(1086,7335878509758284834),(1091,12530075127439),(1098,34288803511),(1101,30917873289),(1104,217969),(1107,17623356334633),(1110,16592585173137),(1111,1792762621681473227908),(1114,8495335842613384),(1116,8670640303837831),(1119,4439367835577029255),(1122,4477013257379369),(1123,15146926837897),(1144,51207214),(1149,63824105),(1154,9023973933206037),(1155,25855600667189),(1162,27017160837),(1172,32944540872),(1177,4620282295089391124),(1178,8177090298945577),(1180,9023988832691733),(1183,25547327118),(1185,20493046666767),(1190,23123247660),(1197,28491950096),(1203,50155151),(1204,17693038444175),(1212,8177645568496324),(1213,6415532269796880),(1218,4439367835574685334),(1220,14320815146638),(1226,12390737668124),(1237,45111336),(1250,3391712454533980680),(1258,33868019756),(1283,32260022326),(1295,28507678796),(1300,34144844876),(1323,17480428375710),(1327,7085755747341444),(1328,31320526473),(1329,8530729735642279),(1331,1145755686969908156450),(1332,3753832568408580750),(1337,17350252669107),(1343,8881051532552734),(1344,41759886),(1346,28635116691),(1349,26267915415087),(1350,4510437442844173444),(1351,13237930111316021),(1352,29980457138),(1354,16522650639912),(1356,4566244398649936060),(1357,15972892756009),(1358,8318859116306477),(1362,80936),(1366,24473325193),(1370,61480),(1374,17693851638444),(1378,30917873295),(1380,4566455509313231514),(1381,32805062837),(1385,32267872285),(1386,28485658653),(1387,16589230005905),(1388,27955369608),(1389,2292126543291644975),(1392,8882982942206576),(1394,586208347920316431466054810),(1397,34426708655),(1399,8918855859934362),(1400,4602273061310914210),(1402,114216),(1403,4403690527253647421),(1406,41492508),(1407,26759216782),(1409,4258588602668228740),(1410,17479206497820),(1411,21380013195),(1412,6633281642983350319),(1415,1912738515754624294532),(1418,17552512748727),(1421,2226676954537881322628),(1422,4295746325519301680),(1423,1025597568283200200196),(1424,31318429318),(1426,62217387),(1428,31318429321),(1430,58534024),(1434,29979927719),(1435,34426678943),(1436,30915776137),(1439,27416659985),(1442,8389711585959597),(1444,15346766516265),(1445,2236405611060827610786),(1447,24473325199),(1448,7860433902936109),(1449,2143214871364120891942),(1450,32125836455),(1452,16378768200327),(1453,4295531781314649222),(1456,4402949392941738532),(1457,4403371605406804516),(1458,4185959245774343689),(1459,31320526470),(1461,34556203750),(1464,6489096157701104168),(1466,32125832838),(1469,34556203687),(1470,17336668045852),(1474,4401779703401171477),(1475,27430049429),(1477,17622165964845),(1478,16317309628629),(1479,62236869),(1480,16247776430125),(1485,4439649722876633737),(1486,17487963212982),(1489,4294052933717221423),(1490,16524544678060),(1493,5280754788997532676),(1495,23123267204),(1496,31317904009),(1497,4263986241247817),(1499,923311602715141622283),(1500,15349720893485),(1503,8213862869438505),(1504,32123213455),(1505,10874486308892),(1506,24200636446),(1507,47270111824),(1508,47266868),(1509,2365785796453772675276),(1510,1163919770885736698555527),(1511,31322889383),(1513,23126890524),(1515,58546220),(1516,32275021486),(1518,20080191621641),(1520,16452051345033),(1524,17623919970349),(1527,17622161246253),(1529,61167781),(1531,32399263377),(1542,45700773),(1543,4403832096503683125),(1544,17620553787442),(1546,121509),(1547,1921998826287383482940),(1549,7297451941192012806),(1552,34020367043),(1557,1107159247668909791855770),(1559,52790929),(1560,17487010552974),(1563,61186757),(1565,4295746327935242320),(1566,4400306915498024968),(1568,4258729339739217965),(1571,8389851825363505),(1573,17414267180191),(1576,8390129547534956),(1578,2292234987865419836),(1583,6624438387745288),(1584,67239607),(1586,8953355323399339),(1587,11759152459977801),(1592,32123213479),(1598,28642218644),(1599,4265429349732917),(1603,130719),(1612,8812479994763946),(1614,8606205913668),(1621,1145039635637045798192270),(1622,9020280158059561),(1623,4265431905122384),(1624,9024756741427900),(1625,21380014731),(1626,4477021450435637),(1627,93855),(1653,11841130012809),(1657,31333124745),(1666,3897948100085229713),(1671,30928359063),(1674,4439755276799274151),(1677,7335808485148892206),(1683,62738063),(1687,8670639898856598),(1690,16243074091053),(1691,8315766739854381),(1693,8316591373581357),(1695,7331291516149805),(1696,8174478674655789),(1697,17617463625773),(1698,4294053211561024042),(1699,8601227446249517),(1703,2337862103750819792004),(1711,31328409797),(1714,8460567284127789),(1716,8316593789500461),(1736,9023439075826219),(1739,1737062235410834150415),(1740,17411307295898),(1751,3699591021076489),(1752,28501420683),(1754,17414663264421),(1758,4264468891607095),(1759,29495847596109),(1760,8601227433630245),(1767,2198555242800705986090),(1770,45164176),(1771,3392697615340816904),(1775,32928516757),(1778,55388296),(1781,55930515),(1782,34288004767),(1783,9023988854482985),(1785,24335165587),(1796,4205392174315573398),(1798,4476534776959535),(1813,4403829689430366253),(1818,8636695167214771),(1820,4618383303241661493),(1848,4477021452531759),(1851,8317831813843536),(1853,53565093),(1855,17623379141231),(1859,4620285322802012213),(1864,4620287254184906813),(1867,45162121),(1868,27419549834),(1869,4511425704498387093),(1870,32936923333),(1871,17209723298955),(1872,213885),(1873,49888918),(1874,4566173758381447842),(1875,4566173758384342178),(1876,16868545252552),(1877,15695473642133),(1878,2292093695785997353),(1879,6597218146119605291),(1881,17418838718652),(1882,4620674553679009439),(1883,16383071298190),(1884,34003049119),(1887,213845),(1888,4263986240721461),(1889,34558828735),(1890,4477020783278135),(1891,17279518606498),(1892,8460704180427947),(1893,4439755275991616150),(1894,16524806543015),(1895,7507628377325201),(1896,4457805617201508002),(1897,32939009701),(1900,51304528439),(1901,17209580676266),(1902,17626478013678),(1903,203557),(1904,23128776842),(1905,51730597),(1906,203589),(1908,28506688165),(1909,34556993215),(1910,27432946341),(1911,3699591022661129),(1912,24204447889481),(1913,30648916133),(1914,31325523604),(1915,8354875116201114),(1916,27425592964),(1917,32122948239),(1918,32275026660),(1919,64317605),(1920,47270445),(1921,51734693),(1923,64313509),(1925,30920232591),(1926,96933),(1928,9058839049895598),(1929,4439367835572841607),(1930,15696548432516),(1931,32273451175),(1932,8812409389685402),(1935,8599498025885717),(1936,26488166565),(1937,16039743163012),(1938,2356470166655635893391),(1939,4184133308082573841),(1941,13353362459780),(1942,63035113),(1943,32936921749),(1944,17626206411452),(1945,211839),(1946,41756302),(1948,32274502374),(1949,34558303977),(1950,31333140593),(1951,16524545202348),(1952,151333),(1954,4476745906694676),(1955,2021310365301481487),(1956,4511425704496552090),(1957,16309915047562),(1959,8742555905583),(1960,17626478009534),(1961,20493313791503),(1962,24607800974),(1963,8988677133917858),(1965,32805067465),(1966,16797136956052),(1967,16796599294612),(1968,7296999017226894),(1969,34290130079),(1970,4294053208595128367),(1971,34289608370),(1972,8989294401258658),(1974,9023992086743093),(1975,5912916810046411272),(1976,1135576492943257451977882),(1977,45113873),(1978,23130361487),(1979,23380216818244),(1980,14252499091089),(1981,23932512403),(1983,66431669),(1984,66928278),(1985,13484352505929233),(1986,8989020060222626),(1988,14041896522889),(1989,23380213668425),(1990,4477021452532796),(1991,52502153),(1992,6836920374334601),(1993,11971014608316948),(1995,32806906549),(1996,620167088555655035264271522),(1997,2356526148842069253794),(1998,25854785908277),(1999,8918857738975413),(2000,48053902),(2001,1097585026463819270525060),(2002,8918858820065980),(2003,196399),(2004,9024618898758332),(2005,9024618900871373),(2006,97439),(2008,16040145816196),(2009,17557486927023),(2010,8918858810620077),(2011,13012316268691),(2012,16383207119502),(2013,10281058111080964),(2014,23123268745),(2015,17556665624210),(2016,4402422312391178288),(2017,14321084356753),(2018,29038291080),(2021,16383072353937),(2022,32399237774),(2023,14664815953041),(2024,5916930096207273545),(2025,9023158443335721),(2026,7226149638316678),(2027,25854790905911),(2028,8493750855220881),(2030,16589230792337),(2031,27019520145),(2032,16588827089041),(2033,4566174034208326818),(2034,17418838702235),(2035,51421673520),(2037,8918235100058308),(2039,25854794051639),(2040,11758256690334734),(2041,3500504125148569220),(2043,1996074744839839223940),(2044,8986198528588988),(2045,33212975304),(2046,2039504472368259120),(2047,17350254514900),(2048,2356471999337510821538),(2049,45956750),(2050,45956753),(2051,4169151857939541654),(2052,55912072),(2053,27421125264),(2054,11759150178275854),(2055,16383207119558),(2056,16863704746628),(2058,41757838),(2059,26267918594622),(2060,6836922120737924),(2062,27425578628),(2063,2309813579994122501775),(2064,14595962014345),(2065,1155104348900730891824),(2066,8636141513575573),(2067,4403829690235648045),(2068,26267917808190),(2069,16592989691590),(2070,4566455164511300284),(2071,2291987044768715311),(2072,23124582538),(2073,612804715951486085588665498),(2074,17626456741535),(2076,4006810752267677351),(2077,34291670687),(2078,14041896525444),(2079,30655221957),(2080,4367979984651125922),(2082,13392893058259501),(2083,620166903853462719644654242),(2085,3627906667493790854),(2086,11759152459979334),(2087,181071),(2088,28507736741),(2090,27425327760),(2092,25854782762537),(2093,3735817411837107844),(2094,22967089928777),(2095,8916240075401860),(2096,32939020485),(2097,28507738309),(2098,64825480),(2100,4406376085616695),(2101,16383207118025),(2102,16383071589009),(2103,8706511870202504),(2104,34290130110),(2105,23123271300),(2106,8883743293020852),(2107,33887211188),(2109,14595956758677),(2111,4457310005081757322),(2112,1804118820303951909),(2113,2310066204542032763051),(2114,25855600683096),(2115,45956758),(2116,52766855),(2117,64309897),(2118,31452649643),(2119,16589228957329),(2120,34272269471),(2121,17626204326588),(2122,3500820990655270020),(2123,13449173378825263),(2126,17418428455620),(2129,17549014684826),(2131,4367592538999445154),(2132,529875304121149771747844),(2133,9022548977731637),(2134,16589222912648),(2135,2356471999337510821526),(2136,4476745910108752),(2137,27025025169),(2138,13628773830791),(2140,62220453),(2141,2292127782259433527),(2142,8918239379788932),(2144,23380216818196),(2145,8213862748890262),(2146,1173497824663765557310),(2147,4476744293719599),(2148,14321480180360),(2149,15696548432533),(2150,8918232810738852),(2151,16860476164740),(2152,4258307126458343469),(2153,32944007348),(2154,15969274613828),(2155,53565575),(2156,17411578356890),(2157,9023792653376197),(2159,11759150178277902),(2160,27418236041),(2161,8460701361315983),(2163,63820488),(2164,9024618890623149),(2166,16380516458154),(2167,10915891057026070),(2168,49888915),(2169,23931201683),(2170,32945055924),(2171,14321479393927),(2172,4620602260527085700),(2173,15969947823752),(2174,49888910),(2175,8847524773337796),(2176,61723336),(2177,3500961728144154244),(2178,6838846670838916),(2179,6838846670840452),(2180,29584632453),(2181,83614),(2182,16314218419850),(2183,11976529173532),(2184,27291900075),(2185,34021153453),(2186,16243075406500),(2188,17626465926319),(2189,10386271933336068),(2190,16524813638830),(2191,15147331832453),(2192,16383072345223),(2193,26745981390345),(2194,53550729),(2195,8705411282995336),(2196,24202298038857),(2197,24204447887437),(2198,24202298040397),(2199,8493684685880977),(2200,17487962428086),(2201,28501420690),(2202,31856875685),(2205,6625946055496231),(2206,32123738283),(2207,8175716446294061),(2208,32946890917),(2210,17416687291012),(2211,2002345645007969798),(2212,16589473763376),(2213,31326309001),(2214,28627772037),(2215,81423),(2216,32132910735),(2217,8495820645179025),(2218,7329771746778639),(2219,24202299088457),(2223,16592452820685),(2224,6837678436328070),(2225,13449173906783279),(2226,23399022641),(2229,51199004),(2232,14321487269511),(2233,10280714513697289),(2234,16934844335766),(2235,16103487917711),(2236,8808348621815450),(2237,4006810747964042377),(2238,16386972555951),(2240,7258857692533897),(2244,49903779),(2246,29583813765),(2247,14527781246094),(2248,6020791612624900655),(2249,4476742682307092),(2250,1035018993425958576143),(2252,10351839440555526),(2253,32140284639),(2254,17487022115502),(2255,16315023723157),(2256,1173624206928308641854),(2257,4367980190405057186),(2259,16933634019990),(2260,66928270),(2261,16383071558791),(2262,16589218718319),(2263,32930613892),(2264,14041903603844),(2265,24202298039885),(2267,7226151118906502),(2268,30657321157),(2269,4331669505022986902),(2270,17349582639820),(2271,28103221386),(2272,34290130095),(2273,4620000814746067501),(2275,7825802244218023),(2276,8954181034798260),(2278,11978433175174),(2279,32273441417),(2281,59853461),(2282,3501068108042411657),(2283,8985096188935830),(2285,63034019),(2286,4758337853920645636),(2287,4006810749037784198),(2288,1569562788739218667510346),(2289,17350252662964),(2290,27955371141),(2291,34291966647),(2292,4566454682265155757),(2293,34291674799),(2294,32273452197),(2295,4406377430949941),(2297,16524545215688),(2298,2180901767656490223752),(2299,8495682663063215),(2300,17557083483823),(2304,2291988140245406734),(2305,4566279105339288226),(2307,26327896840745),(2308,9023158443348528),(2310,66968759),(2311,34291688119),(2313,16934843552391),(2316,8809173659497611),(2317,25854790904373),(2319,1995876234059930996868),(2322,2183829662460833328),(2323,1182643179879890703420548),(2324,4265295664937001),(2325,15970888681617),(2326,8918239537109649),(2327,20218437193225),(2328,24205521631312),(2329,17557083487415),(2330,9024617691323025),(2332,16930540701334),(2333,13080234118286),(2334,2272956331818542517910),(2336,64309892),(2337,2787442124183280833038),(2338,24607800977),(2339,81471),(2340,31320001156),(2341,31320001161),(2343,25869827763288),(2344,28506941575),(2345,9023586195264049),(2347,9020142450190389),(2348,17614476954121),(2350,21381063303),(2351,1922089187256488760452),(2352,14179603914377),(2353,28501420679),(2354,3898442473245581455),(2356,61171877),(2358,33212944009),(2359,27425592969),(2362,9023439911279140),(2363,31317642895),(2364,9023439880082469),(2365,4367980190407951522),(2366,4620639369306889264),(2367,34426165933),(2368,8672084219759766),(2369,9023156142754313),(2370,9023791707558575),(2371,66968735),(2372,81550),(2374,4186667133836746769),(2375,55409301),(2377,2292092597885243945),(2378,26267917540414),(2379,34274890911),(2380,4476537193404975),(2381,4006951489757085355),(2382,13483184410630726),(2383,8599511865023024),(2384,595841864647958121852769412),(2385,32806906564),(2387,1034912703362023575055),(2389,31326310597),(2391,8353980148448957),(2392,53565587),(2393,17555741306527),(2395,16934842764437),(2398,27419549839),(2400,17624594501328),(2401,26267914632247),(2402,89759),(2403,8318658068973723),(2405,54345361),(2407,17418833472196),(2409,16309646347919),(2410,17281662946454),(2411,29583837332),(2414,8494098489643693),(2415,34013022356),(2416,34281457335),(2417,9023442328778797),(2418,23529862289),(2419,9023511049357357),(2420,17551705083063),(2421,28361698446),(2422,2180107722959275461180),(2423,67239583),(2425,26267916738095),(2426,9023423505520165),(2427,4348696192172506769),(2428,4477021457526846),(2429,27296102578),(2430,8636414238481066),(2431,3572702457211719815),(2432,26267917541935),(2433,8319548731251370),(2434,8811376986659482),(2436,17209723268747)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29309,get4 s29309 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29309 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de43f732da5fa889403f0fd803e92c84350fdc03e63b83aa640403f64da4b26ae403700f802a00680360fd46bf36586be8b883810fde3120fd501723e995d3eccf6a74242cf0b395151c9cfb21c9472b0b0827e659996e8a6a4ba012888a18a472728c87262509eb61caa0ea96e90793f5dfbe096810625397ee09fa29a28b99667679fb23f5860630e50070419fbe28c827e6598262095862630e8fd5125ddd61254fd701294be97f4fb70689ec12e0cc0628c8b81204c27e2044ce33539c3930ecade5a7a5d68e348130baa16a20444eb13aa485142c6f29438ce294b417314281711cac72a30e48931b2a4011c9d842224428b1c982891d9c5421d94ab31308ab13dec40a7b940ff0f380fd210e1ee00545b71bf85b512cc4b22104ebb7bf9b693aac5427cf49fb27e9a1d17fc54217f45d315085d11acc5421ac46db21c86d93a8d27e655423700d823530ec75658d48931d59a9d1a9c3be85446a33a8909d16ec68a462412f27c812d16cc5b297b43531b583510b3df4e0b345431a9854116dc2968eb417305c8eb9166cad67eea11e24f95ae06989e62968a7e8f28965150c6a2166854216d86a23e045b71a88eaa1a880fa5be85421a88e420b0867e97285b616ea5129659f5a30e816a38d86b622446a315086a23f086a23de80fa3ed4f7b1a880fa5218f7a96293c13dec67e1b29f1a3f5946d362c0fa48749bf03e94091a8c54226f86a23dc4b0703e93511a8c9be1a88b0603e8ccf0c193212c1c30626f80fa19f934a03e8626333931e903a02d26fc54226f80fa3de80fa48d86a24eb923a0b0867e97285b67d6996e2c193d250d86b650594a251f84ee287a04526fcd8a65b867e0c4a58a3f592f626f4d8b150867e16d9f5a965a58a65b86b616e80fa39b8a9a30e8a1e362a17623894627c69455362c0fa36294113f5c5ba09a8a2e09f86a267582b116ec27e1a8996616ea29a2ad816126fc0fa26f92c13f4cbbe36d4fcf1348dad3f0c0fa5234fb75e194853e1c0fa4d04f8303e94a512ad96612a9f213dfd96e4d24f7b0c492c93dcc0fa0c19351350c50e4dd454335080fa15086a24e94f4b0cc832e8484f4323b8cde7fe4f1f09f9ef648a961d3b5e0b22f880d64588fee0f545b716d9fbd350c54203e990e0c28d412c1ca2e09a9f6e2c14d431a89321150c542350990e3aac0fa0c1934d350c542166c0fa52245433aa859a03e867e1bc8d42943a1fa504a0762b285424f24eab16680fa1aed4860c19349166d90e3b58a2203e867e18980ea4cb95fa166932613b86ba912871a37a90564cf90ea09a9fae4c78bce2f68be24d1915a33f459b03e80ea189932e57e91c6472888a3a6867e3af86ee3aa933631aa0d24cf826a16ea0ca298859a90c9f213b5d90e3adc0fa5e14eab2228ebe04e89de2819f2216d82b13a2d78e23b9461125c1a257f8f7111fc47e1259b8539dd98266c85766624e731bba231390c0fa5274e3703e9465388c0fa5254de303e934d36fc4ee7f34d8b03e94167c6940535fc25687945431ae84ee1504d4788194d134dc0fa47c4d2303e933d342c0fa4a44cff03e933117ac0fa4aa412b04a84b217a4cef0b18679338d78287e4cd70629345333c0fa1b386c24cb4cc303e852614b929531dc6ee851460b18386092a1ce6e38b8a865474c731b3932530ec0fa30e93b5313d3ca5288cea5184c3b03e943650b94327389421309c0ea4c84aa72a98dea28698a9306c7b25d597b9013c0fa0134b5b1e48c0120ac82a2d6498b1848989305c0fa4854be703e94912f1c2069304ba303e94852e7db8e67d897e6e84b5b72a99461eb9c991c9c7261ca93112d5c0fa4744b4b3278ca277c47bb0489f110dfc7ba0df9b352cec4b61cf4af32ef84b6632454b1529ec9124c4926a6991a0f29bf1173e48202385cd127d04a1274017005975d0b7c4a230482dd2bac12210f9dc1177d8be17781e26684ae31e489612accba622a9d912abc0fa4a74a4f03e93c5285c0fa4af448f0ab82a28614463118848d054c40a05449cf8799f2126dca6296347bb0df87ba6a6495b03e9375255c0fa52048bb30e8bb63d08d3122dc792301484f03e93c1210c0be2f1482b20a9c9e1ec994120ac79e1e899491fec39a0e58afa00583611eac9de89343af5a983ae0ec83be63643af6b6994a0eb9b49009c0261ea47bb0eb99191edc21e3de47ab00f984205547a7887850213d92951e6cb6e77e47972b7a5411cfc43e89e473b7728b55118c73a6668462663473b11a9b2d1cdc7ae8ee46bf3108bbe35142df2e682dd173c5ce96fa28117ccb6e78b45e30ee98f5177c1f64e2454b6e7846e11a99c114fc42a72d453302c806a0848841124c49263683ce6b644930f183c265243a71b89d450dfc9b60f083aa63d43770809cad0d0c47a8cc421b3f1901607a853107fc1ea4ba416f12b979d057d45e2389481056c7921d740ff1eb8e7502dc32e76340a72138cf1028cb5e01983ae02687a288da331013c04e60a80a1) (ReplayFast.packedGroup 6 0x328cca20a44a872a68a222a14caf36f8cae30580fa0cb833248b8e2a33d923538ac68a2a680fa885996e47a9d8a37b922536fce2a03e8c160cb833248991c60c491a696591fe3d2923638b82c29629f5a6cc91de1ad867e1aaa5e636f8291393c2861884e2b0c18c15362c0fa4714d3b0cb833233de1228854ce303e9225333c0fa48d49a349c9265116c45a2684caf03e91e5309e2260a44c1303e93e92fdca5e87f4bc3011832e84a4b5703e93b12d4c786066a1692c5cf5a36e47fb03e93290e5c3961fe80be86b9a6a2198215268da6a0a448cb03e93e522bd0aa33d489b1b2a02d011c0fa011a2d5224c6ca8144047362804603e831296591ad1e0c59269b857e6a34753287a2511c8c4326ae46fb6a59ab615f99d1180c6029719b861089c59183c44a77c44730b68fbd0a4c0fa5e9a48e4e793a6183875218393aa3a386fa0c1932222486f20b093a27d9a3ce3d693860a49c1e81a8471183c60e4eb990e309460f1c891da47583064c8a58a1ca93861e0860d224c72223b890624493964e49ef24e346fb1be93ae0c1990e4c8475322487211beccce1be889a1d4878d226cf1a2268721224c89a333478f2a6a3411e0c6ca3c9475328893a51c8d29a4e746fb38b93a5183c0fa4e640e303883dd180e5c6104842e6f340273928286009a4721bfa215009c6e6009429b03e9441088c0fa50e40273928ada009a4260a1a34e268a5c2001a3ce3a0906e2ae896a91986fa795a15e7b8402728b906e25a962a22b896a28b962a001878e00a8286630a5c22ae8e8200982220a6a5463a0a3f22ae896a1bea15e5c687523c486423cc40273928a2e2b6896a58a80061e3917e0a1a47a8f38aba2fd9efe90686e634e9d927b888ca0098c2a19090368fa43f765b87810e2caba8f442ff0c491a500cc0fa48840277bf8aba40d80060a18a2e3a386fa1aa8026116a19a0fd838a1808cae3228eb229ba2ea0bf8b320ca89f214e810646340271aa86fa3a380062ae832e009878a752a059009c3ea0f69efe2ae9036001828628b80321c88046970839e95189a62b582a68ba8e2a1838026617925214e8b55183c0320e791e23ac986214e816a4958892496460318386021994a6b032898927cc0fa473478b0cba14d0e2c67217d9b310ded74262783ca5a0400728b896a0a18f8e3938b1a2c58afa41b9efe2ae800640d837a803a1862f08a0a2ee878a0e289aa951825a0a99d56012853a2098a6a27c95b22168e8e3c04a6b2c68b162ae896a3b2a44d27ce1b6257895a196dcfe7179d1e35c9d090e2c28625a8a2e393837a2828bba2f0a1867bf8aba40d80063b88ef636a838a6ae9c5e6d19c4e71683b235389590e2c28625a8a2e393837a2828bba0018ee28618ef636a878a2f0a00e7bf8aba40d906e0e2895a9299d1a3559d1d0e2ca2e2c68b1614e82a6042838a68285f6767438b36a80fa0e2830a173c306521438b4d2914e4d1437b7bf8aba40d80062e385d63a985ce3b88ef60e289f22e998ae60597425de98b22d48d56304842a11e83aa31b865a0de49f354d95e90e2cbbe2ec8daa605838a5d045cf7bf8aba40d89aa0a9906a57a4277111a11908ec0fa4d640070a18a2e25a80062f0860617e9521001c0063ae8a2e2ae823a09d85ce27c969254d82a61fa89a527ccb122c58b1a0018eba08e82762b68afa41b93565dc971659281223da9bd61b78ea2881a179173ceba2ae85ce4d597161b6905d173caba5a495364638c9e30142775c897ad08ece8e41b896a28b82863938a0a1e28b1a2c58aba74f9bd601240073938b1a2c58afa0a18a2e2ae896a001823a26aa5463c4825a29aa5aa803878a8db9d5508ec0062c4906e7bf8276173823a17ea5fa04882866f589f108ee5fa0488a6e0a1966a08e89f32c68b1601289f22bb969257a49f327c8ade0339f2215c427741b896a28b82868038e4e282878a0018b1a2c58aba338845a048804a0968276052810a2764ce37bf8aba40d4bcb2f29c327108d527114bcb2f28d663569c512f2cce270d43df61d8d6235b9d11038cd5e35c9d01001defe2ae903632d8ca241b828628b8aba25a844a001a54641c9081001ccb63288e4e2c68b1641b828628b8aba25a8eda3b3800674fa00e28282761e2825a8b09d31001c44a1028b8e175974260597ce0f798b211b8c220e28bb25de83aa0de90f63f78fe65af8fc640a8f9e2bb83160f9968261f800600390821e480e10e2d8b227c8e4e2f2989e0e283c654a43df5d08b8e5eca3362ef845e62795365de8b465db83dd41ce00e29a849a3c2506f2ae82868c6506b5df8441419dc26683897e7124dfb32c84e137acdea37e93ed418c96a2ad81469134f773dd9a69417ceda9514cb30698cb1415caba823505303e93f5412c0fa4ab503728b9e0688fa35e951502f03e92c13c8cf2253d455f3599bf10b4dd8e795804a19b855e0b4423b0968239407df1e13942cf1b58cda0b34ed764d81ea63144fb0dc84fa3b5477b2ae918d10dc5be)) (q (ReplayFast.packedGroup 6 0x68553a315d97094e7c7fa3bd8eea268539b6a499fe1639bd14e5c54218ba1e265b856108cc232190862e0bb520b6ae920a686538f1fe85424e398214e4daba718857a6f8538f5cf857a62d538b609974215e98b94e1c5fa17d84d9090c2426864af72bd84e14d3c54218a46233928621268c9a26b3934e722535b73a9af21639a3d4cfd33e6c39ac215f99dd4cfd33e71e857669053576c49a4615d9c7d4d3c58e68b533f15e858e68853371a193394c8d09e8e0505324188ee08843df03e83dd2d5cbe60c291b92bdc6061374aa709680491a1c30603e8685232c4de18c84e51fec54223287fa03e85424fb47fb15087fa03e85422bd93f232b867e64390520c48aa64a8872a4f84af74c8854209f80fa0c492a24cd905238b867e96593de1aa9d4696286b62bd8b554cdd90e4c8c3064c8532b1418f414c8c5425e2469f03e869d4c6cb7a32f5317446a5fe012448b7029b3e1229b714c4e3a60ac52bf1a89279239c6c22394bcb0b086ea86c48e77d089bd0f7c3de51688e650943df24488ee50740e32f280e235a83dd430cb0e20890c1472c14a04e894a0c991ca01f911a0ba982a47489b502bde6a085a02a02b8f31472d1ca064832646b8f31472de0205251c746b9e0546dd25221e51af16f859e7bd505f2d087ae1a94c1338a83060a64a1719f86824af43f746b8a1625580fa00c83064d191c603e91ae0fd89560c193462858c1200ca58a96593c6401905d0fdc0fa0fd8955304c95603e83064d1996e03e91ae25583064d1949230491ca2858032503a58a4f191b646590ea7ce91c71ca9471102c40a471450b1029e0d0e5c40a0e5438b10285090a4c38a0a4505741582911e2c78a0a4439310283913ddc40a3dd42d30b4829145fd17e0a4530f581829100dc0360a44aab1028aa94c0c40a81e459b10285994bfc40a7de4d4735182914bec40a937401710280151eec40a1ee4597165829145dd1760a452ef5a282914b9e4760a446af1ab82913d1c40a3d152df1029e954b5e6060a452bf8748291259c40a259529f102a0394a6c40a83d5293102a56100ec40a00e484310288414a3c40a86b528b1029fc14a0c40a5d2527f1029d353c5c40a3c550b710290b549ec40a84152771029d2d49cc40a6ea4237102823549bc40a67552671029579498c40a7ba40871028085497c40a83f513f44f8291172c40a172435f102835d496c40a96952571029e91494c40a790524f8f08291492e4fe0a452471029de5490dd720a4523f102a2c948ec40a8885237102a19d48ce22a0a4508342082910dac40a0da50331029031489c40a8d850c74318291488c40a79f521f1029761485c40a5f95207102a27947cc40a8bb51eb1029781479c40a83951e3102a269477c40a6ef51db1029f85443c40a4434fcb1028fc9475c40a63851d31029dc5311c40a311506f41b8291323cc8e0a44c8b3228291114c4520a444571158291113c44e0a446ab1aa829110fc43e0a444471118291112c44a0a4414f053829110ec43a0a443f30fc82910fec3fa0a443ef0fb829104fc13e0a4436310283610d6c40a0d64c833208291329cca60a44cc71028cc5332c40a33241631028161101c40a1014c9b32682910d5c3560a44cbf1028cbd1acc40a1ac43eb0fa829104dc1360a441430508291473df6a0a44cb732d8291052c14a0a451cb03e9499471e0629479b622ad9d3d46fc6c287751bb03e91ba526990e4d151af03e91ad46ecf1a3da51b738e80fa979a59651751b3583804946bc31252051a300891a2104840e5c451a35f5841a5c04b9f7e08b9e105a5da72849af16f85c226b518f468918e71051a3104842e6f1518f1089b7542ec14642e518b03e9295461dcae6b5842a6fb51833108b31011c0467f950630119061415c046415478b01187890b4c0460b441b301181b145fc0468db41af01181ad204c046204500701190051cac0461ca4f1f0118f1d351c04635140b701180b50e1c0460e1479701187950ffc0460ff517b01195c945dc04653441ab01181a945bc0465a5515f01195191abc0461ab515b011a4f506dc04606d48d301188d1451c046768513f011a34544bc04689751270119fc5448c04682d511f011a405446c04680c50430119041445c0468ea5113011a4bd441c0467cc5103011a08143fc04680050f30119f3543bc04661550c7011a2c1430c04681950bf0119e5542ec04688350b3011a209347c0463474e870118e8542ac0467c8509f0119f09424c0467b4507b0119d8d373c0463735077011915d41cc046753506f0119d492ccc0462cc404b011804941acf7e504505f50a9482524949a5178a92582a05d3e3cb6a2fd453f3e39ada14f9bf13e3cf8e10984327104f8f6c5842e6aa4f4b10498d13ccc0467ea4ebb1089b6d3acc42210b9b710e7c4ae0e7439755683953a8dae66c7842e6ad49cf01182a62734c6b3788c6a38ac0fa4cd49cb272931d36fd7e278f96d135dc0fa5094cf7878862e7bd406f01b8d75) (ReplayFast.packedGroup 6 0x8591ea7a883f64f09c5a7178d5270f43bf1b78ee219ea46a25284c2085437b171862a1718cae1b78ee23818dfe25aa58a0aa82a61aa91de3b487fa0018b32100867a79685721a190260de83be30f8a6a2089061089c02e25d82268ef46df1718e1e25aa0ee4e98cae0a7825a09988d21b786b23db857205281364318d462328daa2548ad62d48e725e68a6a5ce4dab1718cae52fa049232e0ee17646df1718e1e0998cae096829e234a0ee1ac84560fa88ca3458daa3d98ebe36e973a18585721b7820a4b94ebf9628dde1ac8ebe1158f662328dba3348d1a233857205286863048f862c18de28588e6e3c84dab343807a1718cae3648b66387907a096829e4578d4615c48cb01e85c632b8f8a41388ca32c820a08a8db231d8f65232c5c695e88ca36a8dae3d9a41e18a48cb8be85c632b8b664c88f6636c89428f1467b1718ed23bd8ee219e8db2232904e0828ffd413caf618a4fff32b862a2bd800695e993244148cb3b88ef619e8daa2d98db21719b62931a1a62329d322508c01232c20a2bd96ce232467b3b88ef63b485c632b8d0e34091060a986aa899822a6d8830e4a684fe19e894a13482153e2d38616b4f1f03e93713c2c63218f864a4af4e4f32b8049384c3260cb845931cc8663314c6f461944610b84266c24c2b3c48f0a4498f6906cc1b28d580490d9c3120d94c1f01f93010efc33a0ef4b370cb84024c84a5727789fe2009ff5274ca327d143674b183664b243bf6c69a660ef98ed25bce4e18a42fb0be92c91c6da626c583be63a467f72d9dde72846770488161179cc4230a8459172c0fa48b458b02a80490d9c306342858a0d980fa4a99db246590ea1b0827e4698a9a39b8ea63c685ca4ad826a28b82b24b0945e0408a227f798fa85d8dde4ab9eba2358a624ac82ea6f981ad172c0fa4a986c2179458b189836703e858a13a42fb03e82fa1fe83664b1858b2a192c10d9c2fa0c18d0a65b82fa0c18d0a09fa10e1fe80fa4a986c238e86aa3a382fa0c18d0a0b0867e3c68aae13b9e9e1c683f6413905a79990e23cba5e633492b256492ae1d485ea462833a0dc8a3209f82c21508cae7d6950218b8f1e1728c3a69442fb03e92b9094c0fa46a410f094854204392521134253043808e29e8a76094a49216791d210f8675094c10e474810e25aa0a20be832625d80f645f41b711a9286079809660d8ffd043c10e09481b5043c10e73d4253150896d06dce1201f89e6274a43e27989d292587fe084810e01f83d2113a0aa0088326275a1721e48a7a25d9dfe0d98afa31b825244d967206d8571094e1721139dfe094807e0d98b3629d8a563c493d231c8d4a13a8f8a16296e630796853e2d83a307969931cc96a3e24c6f29d8a563c4896a5b497d65fea53e36f8c6d094ca762958f1229e896a60c96de624987231c858a09453d36298d6a30796b93e2ccc25704c6f602858a5714c1f3078a7a29592864008f8a31b93d231c83ba953410f5269e020438866150949a2518aea51c549b0c9896a25d917e84485be928410f29c89e629589d221e880204387fd49bca7a27b85720ba926e6f2811a13f549303e94a1519d73e5d08a89242c90a50689164ab490b24288fa4aa4f4b51f84263d253f75cf8426604456b174856a13a4f4b3d298d54f9c02210497e946dd7ce10498150dac36a46d53df09aa5ad356cd723569a8a4f79bf93d1d3da77b8f466b28ec678c53df1069ab14f6cee621d8cc520cc1a22c788314f5c9ee279897651953b30f4815221d811e74f8ec63d152a348e8655491c1224bf514b4919a853d0c132886845913ad7920b080fa65b93d664393f61b08e3a4f98f42972a59694493b24f7816a33aa53297993da466814a40384ea4d74f4303e92a1317ca122a4978e3d090d62f39d7e317513b44e914a42390e28c88a3a77852a34a883124f950c32bf90c1417c05a417540f0ca940d460c32e4604b5303b8b512accd922ac43330cc8dca2cc44ab09f84a934bc3ba34b423725d82351a6c69a0fd548f02f8215297ca5e76d54830208151507c0fa507547f6eb98d551cc02251c841210897f951cd7d61059839505d416648542f03e942d519c0ce0124fd32ec8fd14fcd3f25c0972a10b97114fcd3f210984325fe53f360e842a5f553d35da97763ab975131cca7629c93f257b983122bc8ae80b46c703e86c631c93d11b1c6c61b28b05517c5ea4a592c24b292c62898be297c54475119c35510d45e5199442635546710a842e636545f64b98ea109994d511c4326a9544310c991950ec4266be541710998dd504c4266bd540f04680be0124fdb0268fda917540b42f86754eec0fa4ee54071b98f654fcd88a6218a894fbd7f25fd8a894fad50215c53c715090b5460cba64604c3f4f1927d102c40a0f448a32288c3d4f8d70e192864e78c4f033c09f564f1caba4a653c34f08d6235b9d254f0dd063559d0911fc47e667846666b53af15686294eae41a3d953a72648e1d1bec6fa4e8d3a2680857a))) (q (q (ReplayFast.packedGroup 6 0x15c89ca13d82265fa973608586e67929a4e18f8489089c8d60528c1104ac02209f9f023d9402300886a901bc7fa03e86860cf932d008c542780857e00882263ba8eca3bb8ee201b829e9478b8204a864218f830e15e925504ac29e01ea51e1508cae131864a5c3838604a82a61648216475a60a25297322b6972635383f504ad27604a8591131c5420a7807a947857a30f82a616486361bd821650384c633b46f7947807a982885e09b46370aa8fe1164c53a552429f1fe829e2b7a00a33d85621e096c23c2456365b854232b862e375856287e90ba04988310a7c9aa18d9276082965a6f2a0ca1bd864218f92561649a8e0a7897e19146f71fe86fa1e0933e18c91ea35ba0e236b83f518dc54232b87fa18d87825b096c6048864a3c292562738b8a085897a9828c1222c8c6616683f518dc54232b864218f862e15e85926a3863603b8106191897e0a7925683189763cc46471a18d2118dda760859bca832a60a74f8a8a228a0e213886c5175c18a33f457f3b283a618d926e0f4801615c86ea2608f4e540457b5bf841654e433718b83a5008cee23ba822615e8eee3b2842a10783361fe85d618f802254e9a8e3c5857d175c42a0cd87fa175812213f86f915fc58e164457b089842a10787fa0cd8eea3b28eee3b8857e1fe8eea3b8857a191822610a87fa3bb8ee201b812218c9206497a0e23daa45a3f293a1191c7fa0ce85ff8029549175c7fa15ec33669b857a6a3457f190863e008953a6a39256163830e67c457703e93250e9df5a15c42270e98eea3b8822615f87fa15d862e6bb87126ab457f3b88eea0e987fa089857615f858e18f859115fcee23ba87fa08983a615d863e6e0457715f85d6721857669245d7163857a689457f6c799e215f9ac5089c3a601b8ee23bb8eca3ba864694787fa6078f16077927e20d9d3e01e854232b86f609ba60a08989ce0ce85fe15e9c821759c7517fdd1617f9cf109be54682f42276bf9b16077854232b838620d87fa607887a2a0a54609b82aa27398ea2019b5e1c6a07208946f73bba51e3b287fa3ba83a63b8806e191981e3c5807a1508cae49f925621782c242fa0be03b9f9e1bd98ea6c59b0a1ec86d11bdc7fa0ce95491b4c68633f4647947830e18f864249597b65cb840e5ff430f150a5460c344f302687ae016905e03784f28918f91188cd5e73945ff6d79975175db5e64f43a71509e010cfc5d60cf435f0998aa50a7daa26bf841669e406f01b862e0a78d9a363806e0d7864618f934e4eaa4664e186aa69d996e1b142fb03e82f90a7cf6e1aa8f6e3bb85423da849a01b83a6190862e0a79dfa32ba0e238f8e467df917a4a4429f18b89ea77e8f5101bc06e0a784032348f690a7c06e15c8b5217f83a6150829e1888f663b284022ec8baa18a86f625b44031508cae2cc82c2100a2f1188cf5a1ac8d2a1e2a1210a7c27e2b78d9a363806e2d485fe0d783a61508cae1fe990e3d980fa3bb8eca1e986fa0aaa51e74f9c1244087fa15086fa102896101bc3a62d486223da849a3db8a720a782aa1508e9a32b8bce2fe9dfa301862a2eca18643f8026959897601b86d129cc5421888f6a3a68f6e2d485fe0e98cae2f389aa2fe8c0618a8bae7ef90fe9748a721b49dfa83646231508d8e1888f5a315d3aa18a46230d785fe3698f663bb8eca2e0854232b8bce1aa8c5608f82a601ea51e56c8216058838603e8686188934a4cd8b063e1825a2888cb28639325315c6aa1fe86fa1a1850e409462303e86861884b831508e5d2d4c5fe0e9854232b8b1e7b38f663b28dda451862917fc54217f90223b88e1e3728dc23db8f663698d8e2b68e927b186365428a2e15c86b21508cae431828228280c245d4623188934925ed5e22cd412f04b82e9258c44664c9d311e2c78a18f9ecd20bcf862418e2901bc82e1dd893a32b806e2d480491bfc95e26089611b4c0fa1a193424c993364d1932a348435f150862a0a186d236393aa0d786a91b4cc06043849a2e0435f150835d188c7fa4d48f863158d210e9d34e2da8b022bf854232b8bce39c862236391024ea80fa0a187fa1a186fe90d91564599d7e43886d20e98f851b4c7fa37d868625e8a927bb86d28ab996e4cc46d31a1996e1b4a13a4cd46ff1a18f7d188ce7203e934e2da8b662c08f6a3018b561a18f7e2f386860a187fa90d915675f8cc23e186fe4e585b61884cc328c87fa1509f2608fa16677a8cc236f96293afd5aa51d4e734d38b6a2d98ebe36393aa3bba54639c4ebf3da8f6e0098e731a1996e3484e0703e93ce1419495302cc0a381818a2f94e07302818a50b8bde55a4dff03e944936ac68213a4d4303e851a3504c7712f92052b3ca8a519858e5bb48d36438571232cb7211292664c846df3818dfe0018b3119ed486130c31240b43bf1fe8f86348934a2b3932d0dec5c60de9b6296282a61b786aa4778dde08fa51e01e830e4a684fe82f83be1308c761a18f862c18d227a28585130cee23bd86aa3b486325f4a60a) (ReplayFast.packedGroup 6 0x501862911fc0ae95544570088d4a077905e1e89cb61079cad113c02201680560149ca26b79a322e1a3a5037c0220268d4a07780de3e890ce1139cb64178bfe1a99ca26b78b3e78185c2731444f00881de73280223639cc23f69bf510ec712724441f008840f3699cc9102c0221e487ae1d79ca10cec0fe73040af008840a6b780ae6539bf60f0954a008840a02b9cca60e83390e2c0220159cae3529cb636b87b22d186a64759b4d0cec022052894a1168216067923a625838a3d940af008814a252833a49d8e1202b433b008840a0529ade6fd954a0f183aa0ce9cb66d384ea18994c1102c14a0088836077840a65391d2728921672d9b5e0f39bf5102c0224879cb6472894a72b91d272892761e79f9a1b443370089cc9097c0220e2423318984e902dc0224778b7201e823202d8ece3bc83364a09aca0978c365dc89650cdc0b63b391de0cd839213f43bf00897724688f150e4c022048811e5dc91a278c433702d8ece3b691de008830e592832e04e88660cd897608a971678c433701e8cb20ccd0aa085430f0089a8502dc02208c91de02d8f6e6a142330c3802247782326a1430f01e8b4a02d425f0088972468832e30d8b3108cc0223b691de02d9772468830e08c825d0c3ceda2dc8b1e30b8c7e49f899a385425f09785c632b425f0088eda2dc8cca21d885647780b64689772368807a2cc8dc63709d3e3c58a8a08a804a17193a645ca56e030821508cc5c683b40b72dc832e30d86fa5928cca219885621d80b62328f6502dc32e048807a13f825e45b80b63898dc225c91de26480225c5812213f832e418819608c425f0cb8b123438fd2385a0ee25a800a097865632c84e50aac0222ae95de248800a0e4977109bdca670099c672f9cce03f9951099c0223d99a85000cb960008be9091c0222d980b60cc866d090c022116423345c8215089ca2e884904106ddd3e4bf40232e0802104bc11206d402309086aa091824203e86ba1fe86861a3812e08c854232b80223788a862c198c24cb8e328f7a01228b88ce7e2826608995b208593360668049091c24203e86ba1fe86861a3845604b81de08c80221508d2237d826e3788e1e2a1997e74a8b0663083be4cb824638ca3de64e8226718883a1e88b4e35b866909de09e1d4426f1aa8243786824209b8276008854285c82aa5f787650aac2aa1ac854285c939e3bd8efe26c826e4a4812e1fe85621a1864637d85850aac6b2150a1723bd82761fe80224e69b2a103920909bc6b23a380221fe85422af833685c88563bd826e4e786420aa9e322b398b509bc33621c86b23bd854285c812e0518abe3a380221fea51e0c3826e4e29e310cdc6b23a385420089f5642d82410bed11a80a412f10e8022150833611385720e98ade09fa5de65ba58a0b0863a0be841e947840a1aa8e1e8e48a2e2ad812d107c63a18b823209d80221fe85426f282b2957a60a28b935638781fa1aa991663b841e65e444f0cd823215083d21aa8e1e28b857209f82c2540a57a0ac433711f844e0cd843a00887fa268a01695e93e911fc63a0e9444f10e80221fe85722b7827e751a5de65b82c218b82fa4e3a60a74382024e4443b008854211390b685c86b20f48e8e7d5424309d802293a843a93c423309082a608c820611f9ef64d3854232b802259b9eaa12a447f1fe824208482a60089e1a08c93561508cae04180ee18a86863e18cfe23e8e2a1558f3108cc242081858e150823218b862a17e82761358022150954a1a1995a11f8575127c06a0468589090c58e786806a0a9854232b80221fe862a15c81aa08c966e44582fa12781ea0904633878a301163c0221fe82a678689a2150862a17d935a1c49209127c02239d87f9111c49e7a9443b09d802293a9b2297a427709d84450dec8a27479d1a3559c4d0aac0221fe98ba519858e5bc42770aa8632150843a87a837a09d463318c80224f1863e1fe9c721c4824110ec6b210e93c60088ef63be97d225a864e192925696b443b25a93c619380221ac863e2668ef618c864a5f486a20de92790aac8b215082aa10e864e00889624789f55258c2aa1ac843922cdcf60aac63e18c88b21aa83ea00887fa4e289a215082a60aa9f5a5529bde00f868653f896a3f848b300887fa18c9f5a552833a5cf863e00887fa4e289a219386b24f880221508f01228e4a67168d4e35a9c5d04bc12e28248332c48b023a191cd1e2c0563064783277a0dd10cda126818432674471b217808248946fb2dc8c3632f417f5698d220c1946d003c17e00381811bdd8a262397f23539801198caba75946373109e21188db721089bed164c412644457f04691e60648049157c57e35b855d15fdcaa35a9bed15edbf672d8d5e73044f701f8b7a4ec44c702fa399122c66278c433f7158ea210c842a6ff429f58e829e35a8d56737429f1889cd904ac6863e1402303e802101bcd1a8a9402304a806e1a1802204a8f663a68ada3db93421ac82864ea8e4a8f5a41e44a8d064c99336)) (q (ReplayFast.packedGroup 6 0x89cae004a4ee6d3847a08092da029c4ba10e405b0089ade6fd845a0f183aa72da4ee6d340570089ade66f9bf6121805a65383c20159cae2218d620298cf2406901276f90ca2b9a2e5029c0226fd9cae66f88860798cd200492e27dc83d1015c02266f9bf6016994e0799ade0f0805602580da3e58fc602480226fd99be016994e004845a1c69ca203f9cb60799ade0f080a610392e9029c0123528249024c0225ee831672d986e728405b0089ade6fd80a602c9b4e0ea80920d08fde3f1805a01a845a048801203740a7008805a0298d4a01a845a04899be6fd84863849ade004804a3999cb60f1a37e7289272045405b008845a6fd99be334801272b81f222181767dc805905dc122004a1c1029c02211681226fd99be33480120299cae07c888635893067dca1c1045c21a0c540a7008806a11681226fd99be6b780120299b4e02783aa0d08fde3f180df03783168df9ca1037c0220048f75029c0226fd99be6b78cd2004811672d857a0f181fd018c5326d3405b03e92b1004c02201880a666f9bf60169cc21218012037857a29340df008806202999be6fd805a730848600480de6d3817a6538176293417b00880a666f80626fd805a73084860ed8239037c02201880a666f9bf60169cc212180122ec967217c994e6b783c208e40630089bf6018845a03780220189ade0169cc26fd817a3589cae084994e01583c215e801207788b63f6417b05e8012256417b00880621169ade6fd83aa037db4e12b8439018c0220299bf601680626d384de03783ba0399cb505dc022358a39e72b40df008805a037857a039d21610f40df0089bf602999be0169cc20778b9a43980123504063008805a6fd806272d857a03783ce653833600880b202999be004983a60f91ba0ab82a20b6821e8ef40df008805a018857a72d80a666f9bf673080de039817665380fe093417700880120849cae54f91d21e79ca1039c022016806215e80de72d9cc26fd80a666f801275b91d25559ca222180fe72b821265340df008805a7309bf602999be077843e8ca9b99018c01217c405b00880120379b4e05d85f20089cb600880de6d38bbe6fd805a0189671016c0220379b4e6fd80620089bf605d80120379b4e2ce9b9a65380a6085805a0398d3d016c0220f380a666f8096044846a077887e24e893205e9dda3ea9ca23e6805a1cd417700880de6d3845a0048af26fd80e71c4817672440df0089bf603780e611680221c49cca72484be18d40e703780121e640df00880a666f9bf611d809e72d84823f98fae07780de6e6811205e887e0ee8b96116807e3e78fde40a801211c9c9206082126539cca3cf82d205283e630380e634c8afa10242d300882126539bf672d83ba07784f2093d1d272841830089bf60048181037c0226fd9cb600480de6538212060dcae0cd8d722d541773cf9cc9037c0223109bf602999be1208fde3f181221c49c9212f84061cf97ba6b740a708280a5026c3b6026847a0f840a70089cae0299bf63589cc20cd80127758439029c3362d580130089bf600880de65380a6728832272b87a20c6805a00481de0b499be05d81827324177008994e0259ca272b87a20169cb62018dae0f383828ee845e13284b63458f927249b9a5508fa604486ce05d418300880963528d8e5909cc21178886093a3ba3e48fa23e990a2060830624942d300883220c680120ca9a4e36b8bb293b9e16046845a2db921601f82d10c8c0220299ca2037994e077841e7329cb636587ae2d09bf673083ce5b8881a442431b00880a672880de653801202f99be0c6841e7329cb6365833a6fd40af00883ce0f09cb64859add029c0220c8801202980ae36b83825ba8ff212d85fa19940af00880a6037994e0c89cb66fd83ce02080120ca80ae253820a776a07e1168afa552839e27e9075029c022037994e0c89cb66fd83ce00480ae35281de02480be03280c666f838a2539cca7768d966b79cc2015928e0299f750e2c0226539cb66fd83ce60f9cae1139ade116838a1e2444f776a0a21e09a5d0c8c022004983a60f847e1f987c60c8898a5b34323107831b037948e004424f00883c26b7921610fa28e6e640df08480dd087c60672440df008801202c80de36b96425308bb26fd82062bd839e10e40df0089bf600480b20e080631328439004c02202b8d4a0779b4e037994e0049ca28a59cb66fd821236b820666f9e8e47487121168c7672440130089b4e004802272d80de6539bf6018820666f406300883ba2d08b96037994e35284823fa90ce2fa879e0849cad004c0226d380de65380ae35281de0049ade6fd845a0ea820666f92fa11d83220c540130089b4e037994e0c6921e925820610f99be6e681120278022159871e16785be1139c6668c821e01880123ee80fa093444f008a11616fa5da73140df00880de0ed9bf5037c02202b844e03787921159ca27769ade11f9cb61ec8b4672b9cca3659bf68319cc274e820a66f871258f9c921988566) (ReplayFast.packedGroup 6 0x164992d05ec42210b9905042cc6200040ff10b8721037c02246d9851027d9aa108999500cc24205e81c62198872915809e037810a0908caa03f8eda3b1818205e886607181e600c8c0a07c403300c8f3221083de2f980fa335418300289760608f4500cc0323388c16062891233f41e721981fe07984967e5420f25d82ba3d141ff0089a7d07cc02272a9bba1069b05079c3de2d541c709080fe3b1817a04280de02781120e48c063b681468ed8ec621c81c5060c00a08a8181071c00a4448256060c236174417b04280fe0908ec632a80de0278abe008886600291a269f83be0e485724ec92fe0088b5609f922a1468c0651fa27e03e87b21a5417700882c21ba8671029deae029411709e8049037c0fe0908c9e03741130088866116410b0088c9e11640df0378f6903fc0226a1809d037c62a01885720088cae027845a3a08392051806221c91a22b69e32219899e1b9a41a19982c615690722e9a27e4448c0902de1e20ca940e42c40af7bf86de18a40a74278f51028cc1603e82fd027ccb6090405f008805e0289a864be803e0f485fe973409722290a9017c0226a18c360cb8122028805e2d88bb202b8b324eb809d017c0226a1925a47580a236d80a6025805e09b40971b6894e1c6405f00880a26a191d636d80a649680b60089a8649691d604897160288d4a3149c2e8a498126ae99ae7178b5e14c8b9264d83ca1eb80962fa805e3f29a1902dc4266c098ee6c69b2603f998902bccca2cc8fca15440a708487b9028c02202b8ca66a1971603680a6028809d02bc022329887621988569738c9631f80226a1832e5c580da195812202b90ee4bf82c642a40af343a50a3f4901d029c65e12240a30088ca66a18856002887621988729738c9631f80ae008800a6a1832e04880a20b180a632c8151028c0221179a860cb812220d90ee3438fd202d810a0379cb26ba99527299cce0289b55042dc2e64d9aba70f9b460289c5d037c4261c29af1036c0224fd984902dc32e19584ba4f540af051926e19583a5029c0226a181220858151027c02213a91e27b680b692b4093024809a1e899161049935026dc2e1049bb5024dc3e1049bc101cce864248f65019d11a7c04063008a52d016c05a00880620f385e1018c02201883b66d58d8e6d2406300899523639949016c0227009b366468d8e5b2405700881c67004053008a2766fc83aa6b64017008837d004c09e0b740030089cca005800273080120149c9201584d213284be6fd99be6d39b9a7758d4a3639cb60ee8b967a38fbe0c18aa9015c0220049bf603e87a5014c0221c49bf5005c0226fd8052008800273080567328d9600488aa871895e20d87920169ade116a2a22ac97c247a885e0eb8015016c0220009cc277d802201580120009cc27328d96871885e8a89b4e0469bf64b49c926e6846622a8836384805a19f994e18c849d016c02201580027309bf607581f6653405700883766fd405307a99bd005ce96728400301580226fd837600880026539bf6014801207d9189000c0220199b4e01880aa6fd805a6e6846e308801601c805233480120838e661e487e272d857a7288b420008d2e20d8c1d019c02260e983e14c4063008805a60e983e018802266f9bf66e6846e308805233480120db8b9a137806643d405b005805a10f40673de92d9016c0226fd805607a927666f405701480124624053008805666f80160049bf6016994e02581e60f380ae0949cb610f92d62dba3a66e6859e68c831e0449ea67198052019405b00580122ba80220ab82a26fd8056334983a60f9b9a0169cb60ee9b4e02ca2f62bda3bd016c0220a99a320ab801601f82a29209cc601599be60e983e2db92161239ea66799c123fe9ca21e48739015c0220058056016994d019c7b63fe405b0089bf6008807e046801260e983e0f383b672d9b4e2dba4d202f96ce5038bb28e98616184828e30087ee76589b6055405700880160c9801202a8072042811a1279bf60169cb61fd80220059bf60468326127805a72d80e6015405b008801201c827a02a810a28c983a60f83ba6d392ce8efa1e226287768c04057008801600480720c9849e09e80aa0428a32334983a60f8b6e93487d61faa1860958a0a93289b62fda1e664c8dd22cc40170089ade015805a005806665380aa008983a60f8e6672d83b2018406700883c26fd4017008845a6fd8e120168056004983a60f801601980926d380be131809a127917e503994e020807a07d9ca209f82b203e904a48a8a2e316409b12c88a6131a1e219486567bd886295e40930088016024809a65340930089bf60169ade9179e82024409b00880660159bf61c49c92046845a016801260e983e2f188a6195886287040670089232005c022015845a6fd80a60089ade004805601680da7288066046845a6fd983a60f8c46005a39a0b0996e982910e1ee9b4e65381f602640db21780824c0405b008805672b8cd20169bf6358845a0368dae00482024ba40db)))) (q (q (q (ReplayFast.packedGroup 6 0x128c4a213745cf0ca8326130c53a08e433321c91d2130863a090864211e823a0cc820649885cd0ccc4c2217863a14c811e0b18331190c2422a08a6e29e8a62195463b130811e52045cf1c3801514cc8721b444c313091d21c844c321c84c21aa896a0439dd1130c872214886e2a2800a494848d11dc10609c42d71ac82b72018271018ca5a29f8419009c06219e80fa2e883120c192c29659349001c0260018f6a18e406311d85ce03e80624d2887e6438c4d018c0fa4d282b601886422f9406301886ba2e885ce03e93ca0b5894637f89ba14c94a1018c6ba2e8887e17380fa4f286422f9806252489ba37f8946130464319086b9018c5ce3528f6e75a80610adcba203e934a21f85ce0ad8be623b990e34f8fb114cc6f20b08e8223b8ade21f883614c95de3af978e434908e8a7a1bd0adc0fa4d2990e03e934a1ae85ce4f294920ada5e638e90690add19e4389e662e885ce03e93ca52489ba37f8ade1c988f24b08ba22b78ce21b0827e3af8a120ad4727338978e3af86c37e787251aecba217380fa4f2827264388e228794921b286ba6338a4628e8f291aed08e42590d2466a2ae28fa2c5151c2c21b885460dd467b03e9461190cba225384c117be0d609c45cf03e85cd17acd2a1bba41a4bb45cf96286b911dc0fa17343bf11d83bd175c64a36886dd128e2028738bb22db8b3111ac2d21288469129cbd6141913a58442d703e867909cc27217a831235d427350b85d609c80fa643943509cc0fa35d83124aa8d760c180fa33f827247b872a944a596508816a2b4941d09cc0fa50a8d760c18cfe64380fa35d82720c492a909cd42e09ca5961e0427335d942e28880fa50787820b584a61e28e2e50c879a50689ba8d993b6434a48a190903a84393fa14d82721b085ed1e6ce8e03e8636377879a65b93f91e6ce2e35d8a2203e9fde4549e66962a5e64ed478b03e94351e0c30a33f44a733f80fa509990e12993fa03e94362a18231129c0fa643943650991ee3a986c23c983661ca94210add0d20ad8be625380fa52190a633883064d29fbe7ec8fb63f5823e40194623afa1828d98a923778dea5128986390872e11b42b703e9486338a25651283064d29f9e3ed8e8a3af423b55280fa3c783124a5878a1e0938227c937a2888e2e1e6919646790ea438823a4dd87a6129936a4df8a9a547a2ae13a90064d8423b1e6919e438919a450919643a8f1e28880fa0c492961e2823a1e0938227c8cda141a2560ad93664d890067e7935e483936d129c0fa4de879a466900e3c783124a587824e0878a08e86ca1e9936a33a89ba4d991ca00c814a0f684ee8a784a51e9c0fa3c783124a589f244b479b03e87824e08e2e3c783124a5878a08e86ca980a5e63cb93768d693691e2e58a55247833c780fa0c1990e4c747673668d9e1c2475f0c782de1e884291cfc20a152473b3db804d1cdd87a0b7432301483220f184691c8ce9a3a3871b3d981811acc1fe11f87b21ac86dd0eed9ae67283ba664470b113821a1e882290f7c282789415f0f780fa05794291c1dc0e64787ae70146fb0c9832e00c467319c80fd060c05e03fc6fa03f81820ec40ff03fa3851bec1e603f9c59008c02220c46e700897451b7c02220a455f008855d10cc02210c462300886210cfc0220cf46d30088e111b3c02235646b30088f491aac0224fc46a7008a1f11a8c02230a456b0088569179c022179469700894711a3c0223d0467f008944119cc022973466f0088a5d19ac02250246670089149198c0227d4464f00891a1192c0221c146470088c6d190c0222f2463f0088b9d0e5c0220e5453f008853d180c0221804293008829118ec02241546370089f4918cc0223dd462f008930d00dc02200d404f008804d124c022124454b0088549177c02217746170088bd117fc0227f245e3008a5f5171c0224b545930089b31163c02285544630088461162c02249345870089d6515ec0227984563008a04d06fc02206f455b0089231155c0222674543008a31114cc0227fc44ff008908113cc02265844d3008a1d9132c02286a44c7008a1a112fc0225a844b3008977112ac02260b44970089881123c0225c84483008966911fc02289f447b0089ad111cc022849446f008953111ac02269544670089b49116c0226b644570089c8d113c022729443b0089b8d10ac0226fa44230088f11107c0223c1441b0088f0d103c02266d440b0089bf90f9c02272e43e30089ccd0f3c02267043bf0089b510edc0225c443b30089ae90ebc0226b843a70089a710e7c0225f5439300897d90e2c022614437f008965d0ddc02219b436f0089ca90d0c022652433b0089bf10cdc0226ff43230089b350c7c0226fb431b0089ad50c5c02265142ff008998d0b7c02264642db00899b90b4c022661428f0089b9109bc0226e542530089ba5093c0226d9424b008990908dc022668422b0089cb1087c0226d5421b008995107cc02267141e70089c01071c022725418310a800105ec17a) (ReplayFast.packedGroup 6 0x16c2de0f18339014c5c210d402b0ec87166ae40174278f65003c02a093800e1b4823a0f0805a005820608480ee01180a201b80863638382014981a118408736b840a0f396420ef406f3348dae152964203986e611a83aa12182fd011c27e1514017016802a08e83c200386d20938016606804601b802e09ea012021814a82886560828d961cf8546028c84e0c18575021d1d24a4894a195406f00a823a0f0800e0938016011a482016981a1b4806e0d691d21588086189959619589da18f8396009820a204818a348406f00a823a0f0800e0938016011805a60686d2000814a04d806e09c84fe195820a055406f25389d1011c05a003824e00a823a005981a0f086d2369921617195b2085814a222804601291220308026062843a01b8a327fb826a844406f38a827213f84aa3488a2e26b401709084923698015016c05a003855a00a805a052823a0f0800e1b4824e10f806e3698d8e1719fb2351802606280a2081810612840a338aa15a290a01210e8a328318d2212a827101bc05a10f802a052823a0f0800e1b4824e000806e028820a2538272055c0260628be20ce826e0b6812e0d040a33518656804a0a101bc24e00a800e01b823a1b482120419fb209c80260628be210e8f86238836d016c02a08e83c200386d2093800201692160d691d2028821204182721ac84161818249028c02a08e83c201683622be91d20d6921609386560828d9625286264a39cf65ad405b00a823a0f0824e00382420488162252805a005824e003823a00a83c20908122058894a0168d8e0cc89b61b486aa123859a08180a213990aa09e82ae273a1861869735028cbb29369735016c24201491d636b402b15c827e2b7805a01a823a06f824e00386d200aa1c2028849e2759f1e8788a32250815608d8d8e86187d61faa01e1e58bc63ce81aa3d9973a11b42370db82020ce41577c789421b4849e2f38dae3f39a4e2f1832247192f1028c27e08e81be15180f609c80a2369837e02dcbe200940a302882d20c740a308081ee08d405b08e81be093805a020807a028827e15c40a348a827203580262f883423698365016c1be0938572028827e00a81560a5805a3698315016c24e08e800e02d805a36b885e148839d02dd2ce02d402b00a811a15143170c583910f9d11a1514017005a4ee08543c3093800e01a807e12480160908da693ba3c90edc676090439f0b7842a07e831e2508da609c87ae0ce437f0ce81ea0b6424f09384010a5c5de06f424f08e800e00083f609380260628bda0a58342124855e0ce820a14482da10f812e09b4297084855d093c24e2f383f608e800e8ed9e5a0098f6a1ce8e820a584223779e762d9909e3d486b691442970628f862888a8e2af8aba38a882e348a25a03e90da6de90ea4cba4361899791093cc06041a3b6093807e485a4d28f685f204d8bae46b9315093c23a003824e2788f6a1ce80162ec85b6176958a17f82e9093c27e08e829647d800e090801693b824e0bd861e3cea2610a5c3b60df83c20e7424f2b79a2a0a5a48a4c2400f003824d0f1c7ae10a43af2f68025014c0520c884650c6c60e05893da33184b21938ec674f400f0038b560c6821204186da08e827230185261ac43a76438f690c6c31a94485710c6c00e60a823a0c692768928cb63db431b0c684910e4c31e07e82dd0d9c75e0c5c20207d8315093d82a093823a0c6d6f6005424f60a8319003d82a366800e09382060c6c49208e424f003811a366982a06f824e08081fa0e783920ce82de01a80aa7c78a3208e83220ca82a28efa2f606aa096262424f368824e0c742d307a840d003cd863668da2003824f0b48239003d82a0e783920c782360ce81ee06fa3ca085823a0c8832a02c800e11281224be90be12289cd003c23607b81be1028886352824e1529d5e44c8fae0d9800d0b4cda23668d8660a84920b483c60db82020f981bd0b4cd9a60a84923688d860c683ae116820206f82060b4850e11284460e943e760a823a0148d4a08182120f183e60db82da119888602c8455181c1220254457121850e1c4844a115826e1819ea630883a24008b8e68d46b30c7833a1e78429175c766175467b10a8eba70a465720186de09c46432538271151de6a46c436706280250d4c77609c4057015821d06fc8d203e92ba0d980fa4ae830634288d20d484ea06f8f6a0fd80fa4b2802638b92ba2888e8e65ba58a4a98aae4bd9e9e84b8a164679b7e4ab435300981be23480fa4ae83f64b28a2215192a60c18d0a9628aae0d48239151ce8e03e92ba151864106fc02619e88d203e92ca1ac8aae4ae91a67bf92b62a4830634286560b092b206f827e22280fa80a81ae098922a08e8272242a5251acc0fa4ae83069628d0919ec62a65b8571195c8d203e92ca38b92ba2888e8e26ea5e64ab91962208635190c30634245ef23388fe17b443b03e9339092c43a0a387a21e7824a09b921e36682410fdc0fa190934664383f5190c306255463b03e9469)) (q (ReplayFast.packedGroup 6 0x34892161469065037c3f602680e608d81624a0807e09c80268f98bd66a0409b006813a026982a0c6409b56c813a03986da09c82360178c9236880260378666026818a4f7812634887323044127017996627b8e8e74f40e703988725c780822dd803a058860e049811e56c894e0aa40e70db8b620e4812230d92de039821647c91ea2cd982a08e803e3668f690e4c36e485830e00c8d9a488436f2018866253928287d85ce0e4836e3b18e862de830d0dbc8660178396043836d0e5c05e12c864e259927e48a4393201886687d81221838fca48a438b6c1842670c438321687710dfc85e78a436f01fa17200289650d6c5aa48d434301785850cfc982207a31d08bc00a36a405f017822d098c9162408299017d82a09888ce2af8a5a01780fe1b482420f492924a392fa048804a08d821619f80820d0833e1e88b564a28271017c2622338abe3b9805e19c830e0f492fa0fda1920b4433f0b491ea06885ee304424f093864673d836e10b8495098cabe0f4833e0fd851a2af822e3b98ef2079870e1a09c1e13a826273d8359098c30e183865209885d108bc3622af9cf608b835a13a436f18884950d6c59e19b433f2af835a060833e73d8ef2180435b2ae8abe3b9835a0d9dcf60d8c2360258da90d6c242828835a1258eb2093435b084894e369823605e82720ce918d0cfc18260a841d07fc0fa52283060c48de206f81fe513833e4f3990e9658f8226e8e350cfc3069628de107fc306378a58a0c18de20c481be07fa59638d41ff07f93ce388833e09c84a6009433f07f8e2223b8e064f3831206f830637885ca0419fbe7e7894608f8c5e51e41ff0c481be0c18de2172912e38d833e25291ca16c814a07f88e209c900609941ff07f964a191433f0c18de2172831206f912e38d944e6438f8226ea58a4f3426736a8235007c3f2007422f1a0823508ac1f607899ad06cc1de15c419728c827105dc3563268241032dc3e1c58229007c2422bf8b0e2c98b1e05d80ca007819644f86ae41b81b20848f6e08b41b317981b21378b0e0cf913605d821606ccafe2c38b260078196090835a2c7913e41b86ae03281b208be0ca5e541b32c98b1e0908b0e41b913e3db419700781762c78b262c3824206c811a0d6820a065915a05880825758d9a0b5419706c817608281fe1798196007833e0fd86ce11f96ce1bb84d906cc01e179802f1bb84e1007c1b20fd802e179822e00781fe1b3847d007c17600b801e1798b2643181965ac821508bc1b22c39e7209041b306c824100bc24200b81b33208c7a099402f0908c2e2c78b262c3802e41b830e090906e3b693da1a8402f05d85e6090886600780ca30c8b2631c90c6050813606ca112254401f032824230b8c322c78b262c3802e007897608b836219a90be153836677b8f625bc94660e2858213a436700b8b0e0cf85e65ad824221d8b262c38b1e08b835a8048ac10d8cb1e2c98b0e320915a4a4422f41b90724a440cb0908c2e2c9807a032802e08b8669032c07a05d85e62c98dfa1bb807a0908b1e2c98b0e0328c7a41b90720c6c31a0c340cb179807a2c9817632c84de0cf8b1e2c382420098e520998f6644f90c60fd96b2032823a79c8bda110989a95b41770908c2e05d85710d6e24a49d8c8d0cfc5e6134431f65ca5066c6424b09080960fc417f03e932d025c17e19f824204892fe1b4809505fc17e092817e1c6823605f990e03e831d092cf6e03f41ab0b0857105fc2361aa82420028e8e3aa83620d6827209283421eb87a214f864605f8e0a3809d524608baa0e0417f09081223a38eaa1aa85fe0cf81aa1bf8fca0fd820a174865287e817d092c24a83081a90d6c36209081221b48366020863205883f6251835a0ff92061019e5a03843670d8824204880d208d86aa00283663f285520db88060df8e0a46087aa0e0c35a76e8b363d48ede4a8437f03482360d8836609081223f283f60d08e8e3aa841e0cf8f6a097817f05f897e08e851210c436f09081223f283d224e837e17486520db437f03f86aa090800a3b7a5360dbc70e11e43673a386aa00281aa3828e020d9884a251836b62585710d9c2423a386622af86aa1b489b621e8806430917a48e8ba64c88f690d8c2423a380d208d86d20d8833215e86360d08e0a380836609c9fd6250916a45b92390d9c7ae1e8853e36986450d8c24204882360f4816202083420d88236090812205880820d083d219187a247682710d8c94e09c87ae14f8da603f435b3da80fd0d0c4c610b84c61099afd0cec7ae19e841210b9bb10c8ca22286946d0c7c69228d431770887ae70c42ff03e93bd029d1f63da9e5a02942df03e86990aaccc64a08e860aa42db2028271083d3da083857e085886631c928e0588ec698485450b4d0520a688da0a5c0fa516428f299800a0da426f3a181a9093c0020c786461059cf60a3424b0209dda0ed4237003804d06acabe10841570c18e29039cb6236789466b240c32af8585021c94209c406f3a08421) (ReplayFast.packedGroup 6 0x4c484a20e5a4828e99ebd131c91e23d829512fc23a07f80262f69d2112dc73664b412304881510c8c3f63db865903ec0fa0c844b303e945512bc0fa51b434703e92190cdc0fa484410b0d183f6039833607f8daa04243370d183f6052823a14a80e607f84ea83b802637b868a0cd43472c48afa0398cae96083460388cfa3d9434796080e63638c5503fc29603f89bd039c03a052802618a830a65b8345008cabe008806e8ce80e505cce5a454900a0c4829605c884d12ac19628b8395107c06e3da841d129d7ea5fe8d5260044a304084a106bc1ae11944a303d8049126c0f601144972968a7e108442f0a0842d123c76a0b6448b23a89160a5448721681590dcc84e0dc89bd11fc142056447b06881bd11dc872090446f36e83f5100c12259f438b10083f5038c0e236b83f5017c38a017827111ae52a0094467207834d02cc0b207740ff7c180fd118c00e07942f345c8a0a07782f1116c3520ce88c5115c40a0fd423f38b8a968c998fe08f8425112c1360124447290804910dc03a052443332983f510bc18a282442706584060ac441b10181bd105c5560fd434306a8342269441309c9f620e1434f0d488bd077c1de0d3440f0778a0d0e7c1de2b84217077839d054c1de05441cb07781c9073c1de07341d307781d106fc21606f433f0cf81bd0cec33a06f440b19081bd03cc0f206f440711d81bd052c14a06f440324f81bd082c20a06f421308481bd069c1a606f419f06781bd081c20606f419306481bd066c19a06f41a306881bd061c18606f413704d81bd050c14206f40ef03b81bd063c18e06f411f12d811d03fc6d603f428f294828d09bc3b209b43ff00e8c690fcc3aa2c5437f020837d008c03a00843d300e85950f3c03a4c643c72dba3a50f0c03a30943bf00e92410edc03a49243b300e8cb50eac03a328439f1e4895d0e5c7921d843931e4875909cc80e09c438b1ff82710e1c80209c436f1d382710dac92a09c436724d82710d8c7de09c435b1f882710d0c74209c433f25182710cec93a09c431b1f982710c5c7d209c42f31f282710b5c7c609c42c71f082710aacbee09c42931d28271091c74609c42372fc827108bc7ce09c420f1fa827107dc7f609c41e31f6827106dc7f209c40f303c827103dc0f609c4103040827106aca2a09c418b1df827105ec0fa4ff416303e9401057c0fa470414703e91f904ec0fa47f412703e9201047c6be2bc410f1a48235001c03a3a3829200141073528f6d03fccea961406f00e8abe32d806d039c03a3a1906e10840c3157800101dc05e023a0a2776807628a832600ea11280482b2012827e04d8571027cada3918a0901dc08e2e1a28a797803a1148585017c0760178b86828a28a7bf9035017c07600e805e2dfa02278a9efe32b809e32280ad027c03a027405f017886a0a989a9017c07600e805e027c10618b405f1dea04100ec05e048809e00e92fd017c09e030806a00e824201783d205491d22099fd615b405f0308696039809e00e805e12680fe3a081b503fcf6a039c0c20178125037cd9a06040c3027803a49180de03040db487810e09c851629e8a765f897ea1e793ed027c09e00e80e603f80da0f488560da40e702780e600e805e0478eda04e83d21be803232a88565928f6a2b68d2a25e865e43b413b00e8c860f4411f3a3809e00e805e1aa8242123811e31281aa2a2411f027824212386aa01785863a380e600e927a047824215c84c20b086ea47c82f1047c48e1aa824249e8f6a34a86ee06a8245027c03a0f4807e05180e608d803a04e8162002809e3b1886605491e613d811e0cf810e05793e5027c13a08d817a00e81be07d813a08d817a01f803a06f81e2479809d058e17242d8341051c03a2ba982a18040e700e81620f48aea05880e608d805e05e81461428421058c0e60d84147485918e29f91d27f5833a09c413b00e8ae9049ce8e106409b026964a0b540e732780c300e83d1024c80609c8092030831664940c31e787b26484093201809209c409b201827208d809a0e280c21e8992a10998e5030d43a709409b201827208d809a03087b25048315030d41608d409b1e787ae010409370c992a1e89c2500ec03a024809a090807e4a382421b4805e3a385860d68669026c03a0d9809300e826602585c2030403b017803a024821201a809a3278e8e60a80e625d82c60e19e3212f810605740e704e803a42a40df60a8031026c09201a8162183982a01784b21939d3e3b1830d024c03a01780e609c809204892de802809a3f29cf6037859a00981820628eda3e1843a38a89b25d98d21037c03a024809a73d81223f28e8e4b78c360179aca4a090322d88b7213084ae12da0ca83886a1026c03a02481223a392de08d8866051821632c89760b1822e78c403b1be8039024c0e61b6809a0248c9e058807e0608d9a36882d5024c0e61b6827208d80de219809203982720fd80de00c80262f5814601788660a3a17232a86da3b6820e16f802606289b2))) (q (q (ReplayFast.packedGroup 6 0x858196107818a10283960e083a20ca838e531842e3a08362410a1864f583a6074442f03382de717441f06c8bc612640ff0c48fc203f884d0fdc0ae00a41f707d83f50c6cd4a0c642c735282c50a7cd4a0a743233528321029c0a60fd440b352841d06ecd4a06e440335284bd0fcc4da0fd40233528021085cd4a085400735280050fbe2be0fd42df35282dd0f7cd4a22d423708d83f5021c0860fd43a735283a50f4e3ee0fd417705d83f50f3c5d60fd43330cc83f5060c1820fd40df03783f50f2cd4a17c43bf0f483f50eecd4a0f343ab0ea83f50ebc3f20fd43a33529e590e7c6160fd4397352a2390e4e5820fd438f35285d90e0cd4a47d437f3529c690decd4a8de436f81583f50d9cd4a8ed436335284f10d6cd4a7ff433f24b83f50cbcd4a34f43173d683f50aecda60fd42ab36483f509ecd8e0fd422f36083f5083cd120fd41eb34083f506dcd0e0fd411336683f5033cd4a3da409f05281b607a818a027808636980d61489935027c1b607a818a22d81b607a818a039800a02b88661b4814e218813e065822e1079e5a0ca85da0278bb2920811200f80ce3b09042282418b039820e0fd83ae05280ae21986d2053813e00a9e4e06582da0628445083c14a02180d602d852264a41eb05281b607a808602d81f7035852264d8da664a41eb02b81fe0528866218802a0fd852a0098f6e2f681d67138b6647d9ffe4f78e19075c04e7168eae71841b706d81fe05283be06c41b702b81b60fa811106dcea606d80ae053814a10f81f602c84de13581d60838d960ee80262f881ea713420f3a983f614a8bde7138f3e3d841f73a981cb052808607d83f614a820d06dc8661b480ae053886204f814a1278aee27580aa09e81de39980860da81b60c583f60728a0a0ae82aa3db88ba0de432b38280e50c9c3120dc431b3d88319073d90e06c40bb7c0a35202e81cd0c7c1b2052431b0b7a4f90bcd17207742ab27a82a90b5e58a06c42c70fd80263dba4110aac9f6982429f0fd80263db914d090dc2e64d87ae71342271a481fd083c0263db9fa5059c03a07f869211840af00e80ad052c14a10d80ad045c19e801410f06584060e140af04381fd029cca636c409f2ea8bf901cc78606688bd007c23a00a81e2014801e020809e8a59e2a056896a0c682d602980720ca8b3204289fa0ca896a059a5aa2b6800a13a862a17e8dda16380ae3d9410b4518dd2370856a2659f2e18a40730b5831a014801e5a4803e5b586d20908b3201c83ee0428a0a0058dc28a28421042d692281842e04540a7020802a078809e78a896a056a29608e80522c68bb20aa969200f8f6a8dd80a63db8f368a28225027c08208e802a078809e2d688b60e58baa8af8ca625a810a052800a12280d601084aa0a882f1027c05211d83ee14c808208e802a078801e0c6820e0b580ce0278bfa2cc8ca636c814a214886e01c90420a78ade06c429f2828a8a0058dc217f409f0b5820e0c685320148476020823a00a81e22ec82aa00f8f6a0298f6e3cd8abe02740cf27b897625c804a2cc838e03382aa00f84ba02942930aa83f5027c3ee12e93d6410809d08ae01201241e32dd8b6a038402b00a8239022d71e090402b00683620d6805214e801a0d6802a0228e9e08a408b022802a3688325022c052006836200a83f614a808a0eb9aa9022c01a0d6836200a83f614a808a0eb9929022c05200681e20b1835a0d8844200a83f614a82920cb801e217849202283ca68385820c984ea2dd8cba7bf837d0a4d7f25c083ca595408b022802a00683620b1835a07880521308326110838225a829d031c312305402b00a801a0d6836201484c100ac01a031836e0a4896a00a823a0ce833e10283620b1835a07880520d9801e0c79eba8a28cba12043670cb8ade2b697b20b786c652b98650c7c96a110829f262826a18a40c700a801a102833e0d880c60a7a33e12f429f006833e031808a865a33e1a98afa27e823a006840a0fd833a0d882c60d681e20148442124824276686f62829d861c3829d031c01a0df831e2be83a2031842500ac01a0cf8b7e00aa3710c7c612109402b006833e797840a0d8835a0788052112823a0fd8f6e149802a64d83ca0c7432f262a38d006c85e020839e006840201483660c9839225a9e460cb82121308a2e596a0ca80483de012448326a84bd112ce0e7e2439f01480820d9824106ec39e08581ba890401b0068449100c402022844b04d83660c9440302283660c9808a217815a2c09e460d9805208484c2100848217e85a1100c052130808a0568b0a09083ea0e4898e25a835e29aa38d0c9c05221783250d9cb7612143270908082100422b08a8ed5014c052781408f0d983f5014c052134a0a209a8b86023815a01d832600981fe3ad831210184268048282112405317084d28289f2e298827e134a0a209a8b86023815a06a82b254080f646b8bc2167866e01444bf0fd8f6e12f8739136d11e18d44d3222813e2e1808e12a83260128282) (ReplayFast.packedGroup 6 0xcc38a00881be01a8031011c28a15140330028d3630480ee01140232a5803200883062c1804223e823a9498025008c0323dc803200881a61b1838a028a21602187524349e6601b4087002819a063835210181960438272020822a6af406f11a8cd243690ea0098a2238b889a07f83aa92780e1008c032008830610e403304580320e281a2007806a01b87524349e6609f950203b82f62a080461ad88c23338cd211a406f068804100cc02204e863a00c8042046819209f842601e835e01284b209584ea08f802500cc0220bf863a944800a1d490d279988fa1b2811a082996e058803276c8a5a2a08132886868e07f83be164824e01485ae96b9da500cce3a05181262b78a9623e8a1e1d4a176862878e43590da2918e6a39e82c207f908643a95de00e84b200987327eb94ce20f40232358a9600c816a00884560188ac62888025018c0222358a9643490d642390867f8909a1da872e043403323588162a5804228787521db90d243590da423908643a888e00c909a211871e1cc82120c1a5120028c521b4815e2c18d220ffa01228b814204d804a0a082b209a84ea0098a8638b8e62379a10900cca1e00c4043115841900cc752436907e4359086434908e23e8a96205802282e884605a8cd231481be7e880e1008c2762ca401f0e28479005c0de025400b01b8016007800a10c806211b400b002801e04f814e0c785424469d45002c022002806e052804200c84c614b9c3d00cc31e052852e00c40433cf8f5d00cc81e002801e005806e05288361bc8f5e7139c3e359891a2479c5a3f0845221c81c21b884662139aba70b89be05a82ce3a5402301b8016038801e10c800a0c8401f008806e007833200582b603d814a04080c606c92760114023008801e0cc801601b80321a486b100cc516052402300281fd007c06e005801e030800a089401f01b814a147801621c809201a8122007830e0028105007c06e052851e0058872024806a21588760ee828e0368c2e74f8151005c00a07f814a008801600780620c780422b7820207b8ba608b981266b81d6679806a02a81de00c40630028f66643831d010c01e005802201b814a08081ee029927666b401f01b814a002801e3d9823a1489c3d007c14a00881b2007966e09e9bd9007c016530814a03181b208e801e01a8b21007c06e05285220c99b3d005c022002801e3d9827a0c79bda18a81121b4823a07f814a14882c23a686f20dd8016169823603584b5005c06e7b18016295401f08e806e052801e14881fa70f403308d806e2fd89b600c8ab61d583424f79d3e0968e4d00cc00a5398e1e3858d7e1708b2e060917d007c23a0079935008c14a08e852a0028106079806e002831e00883de0408366052823a14a81fe1a284ea962990e22281ae0c6402308e800a0f78106065831e09f996e96282b230e83c600f401f1488149005c00a01b833201480a611d83fa3d980167b1400b0ec804210283b201b801e038800a0108abe1be80e643c802221e80ce0184023039800a383803a13483ea022401f01086fa039801e2e980220e8911d008c3b22af86fa01b84223e3826d007c00a010803a01b83b20538abe052801e21e8496207a48208e83de14a84c603985660ec803a01b883673b9aa68409c21002c3c2039806e00e83b2053804200880862ea8ba6009a4820ed8ec200c83da377814a14b84a62eba01e2f3800a0df81721ad8f5617898961b140870ec8abe16180420e3802301083b22af86fa039803a01b80e20218022447882217984d221e40870ec806e0388042052852e02780869468025027c04234980ce0ed40872ee8bb600e806e010814a14b813e05386fa13181b25fa81961e5404305280421488239010c03a01b83b2039814e00286fa021809e02c824a01083f23e38e85010c06e0528baa0a483ee08e80d612280425fa82ae0bc40b300e806e0ec80e60538abe02c409f00e806e0ec80e60538abe02780b3134887a9208495027c0860ec84162af86fa039814a0ed858609e8e0e3b0839e027911e0a481b20d280fd027c03a0fe8031021c06e0ec846e038841600e86fa039814a08e80860f481ea06d911e0fc8e861258bf60d58176091811e1229269021c14a00e806e0ec823a03886fa03986265aa808602484d214e408706c82a60a8a02a6f9849d01bc14a02b823a01b8086035833e027852205380b206280b664a418b052823a027806e0cf81b22f1a51102cc23a1488bce0ae81f606c80b22f19b467d0832501bc14a08e852221988620fd806e07f818a04181d60e3835a4f7a0ed062c0ae052823a027852201b818a0c68ada0858196219814e0fd81ba0b68a0227f89e64c2853a920840106ec14a062821608e806e072418b01b814a08e85220da83de0b1406f074836a0f7806e08e81d20da8bde05285220339c4d01bc1d20da80e621986d202b823a053814a01b83de380832a0628d1e06c81ba07741d3039800a05280ae08e809e14888661b48862053813e)) (q (ReplayFast.packedGroup 6 0x34043826800d00fdd82003403b86f800d00cc81600340232a5800d002c03600880320d38a82540803e1a18f8600c845a334835200240331a181a23628086008c23a022800e010804a02d9c31002c196003803a2a58026008a46207f90de00291422f3801900ac27200a82d9003c03600881fe00c800e7bf8629003c07e01881a201e8032020800e011978e43690ea0098a120168239018e51201f403365b807d008cea6000c00207f8032008803e0754003018800100fc04a08e40330008b66022803208e803683b8bb21708406008803d000c00208e40370c4800e00d80260738fc20b5884e1b2806608e40030a78001001c006000405f0b78001002c00a017408b0f7800101dc00a01d4083002817901fc00a304407b000800a0b440730f2800101bc002002882d01add5a00040673fd8001018c0020028379016ca4a00040530cb8001012c5260004047002943d010c8fe000403b241800100dc90e000403379e8001008c106000401f3378001006cd7a00040171418001004c0ce000400f0028299000c00e08e800a000801e0988012005850270f8002035845e09e992670e965201aa2aa07780aa669400f000801e06c8016006800e3f086ca140823a0098be213e9c0e1b889bd007c00a0048016006800e3f0829a305800200788de0a58352065802226f8032017827207f823a0c085ba3e184ea09f82be22284a100cc00a006802226f81960a6800200788de0a58352004836e2b58c160058502117800e08d829208e8b320c0837225c8f8609f8a0a5ce803600c862900dc00a0068c160a6800200788de0a58352004836e08d82922cc819625c8ad600883023e1827e2828dd2003973a02b8386014810a865856900cc23a0098bce03499e60f595963fb80fa4589fad008c00a065801a0a6800200788de0a58352004836e2b58c160a1802208d8292451a5022cc40230028012006829a000801e237829606580260d480160038fc21b2805e07f996a08c401f002801a00782960d480120db800206c8ade3058016140845e0039c3e5fa8f66065827e0178a0a08d8292451823a0e683726cf401f0028016006800e3f086ca0a6801e00040130028016006800e3f086ca0a6800223380120238296007ccea0b289c200c4013009800a000840e005801a0038fc21b28a2600784ae25a801280b889207f8e6a2ae83023e1827e7d6a03e80a401300288ce005801a0038fc21b2829a46491964219d4243a801200a8a2e8428dde967959607f996a13a401f007800a006800e3f0829a00586ca22b81fe00e87322a888ce0d183360008502224846a2918e7e39e8ce60089f1639590ae5339089008c03a00a8df237d90fa411869e10a401f002801a0a68002465907e1ef8239005c016006884d005c2d6000401300ea08a07f400f0048016003401b0c48001005c002943820e09786f23a6803602e401300081b20b0827e1c082ed003c1b2000c00a007800200380120c5802607f8eb603a8a9a38a8a2203484061d488fa08e90da2f8907e7b7995d004c00e000801207f80160848001005c00a0328c12101802623e8eb5004c00a000801e0ea821289283ae0e4804211c8b59003c00200782068d440030078d3a02b8002115814206f811a0078066000845600981be05a800e002830a3e18c1210e8a22018a365003c002115808606f400300080ae0088012005800e11340170028b6a11f401300280222f3800202b80120068b6a0058159004c7161c3801e7019c2e3cf8011008c00200884ca0158025008c0ae0078052130801a00881be1338aca083811a02f996e07640031cb8002011800e1924047000872e011801e1c587060908f3e009804a015cbe208e40030078bce01680021c599361e880ca0aa80130128025000c00a016872e011801e3c6870a07983ce071821a0aa80020f88026082830a07c812e0949cf605b8056004821d016c01e09e80262f3804b002830a906a50e05f8e2a3e18e322a59015011c70e1c481e61d782ba016402300281e211f401f008801e04a4017050807e02082660258016026401f0088c1600781860678192213806e050804a011a1e101bc4ee05940470028022007819e3f0884e1b281a20a58cea11a919640f816a0a6919a4258b2a205889e1da89c60b981920618c16012897622588ce4a782e2892804601b8196104406f0028ade06a87960e182722ea8b6a01489961a3860a37340477bd853646f85f626f401f0088fc2008806e801800a305801e0a588e60a6884e01e81fe39b95b6022923e059401f0e2801e01a828a01182ea2a0807101ec00a305829a00e802638b808a706807a0a5408b11581be01a813603c83e501ec01e01a81360be406f008812900ce53a11a40230028022304a512002802200c82225148d3605a806e061819e06493ba1b28cea11a919a4679096438827e65b807a0d78426238a01901ec00a09f8a9e8ab842601e804a095862901bc00a008815500cc00a00880320688c11) (ReplayFast.packedGroup 3 0x68600080123e18d8a002800e28790da43a80260159fae05f8006348803e08c400b0048f8601b8036065840602b8036002843a008802691890d243590de4239086450804a2c1802e15d8016007801a0108bce1da802900bc0ae00c80220fa804600b816a00e8cd217a402f02b800201d86ee0fa802e1358cd201c848e010404b00c806a08e401300d827e80aa10e64381a20178052004804e1c59c5d002c33a002402f02b83ea00b400f1d4800d011c58a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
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
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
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
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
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
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  intro h16 h32 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29309 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u93 Z1083 93),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1885,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z1885,Z1885⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z182 76),(zb 51 1 (by decide)),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u32 Z1209 32),(zp true [14,41,61] [] 0 0 (by decide)),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2062,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2062,Z2062⟩,⟨Z2817,(zp false [39,53,54] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1390 92),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1618,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1618,Z1618⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1128,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1128,Z1128⟩,⟨(R Z1965 u6 6),(zp false [29,54] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z285 70),(zb 55 3 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1279 u29 29),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2087,(zp false [3,29,33] [] 0 0 (by decide)),Z2087,Z2087⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z478,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z478,Z478⟩,⟨(R u93 Z1498 93),(zp false [3,9] [46] 0 1 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z904,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z904,Z904⟩,⟨Z1768,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 62 1 [60,58,54] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 35 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1157,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1157,Z1157⟩,⟨Z2003,(zp false [39,53] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨Z2764,(zp false [24,51,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z325,(zb 61 2 (by decide)),Z325,Z325⟩,⟨Z1324,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨Z2176,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),Z2176,Z2176⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u32 Z1530 32),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.1.2.1.1.2,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z960,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z960,Z960⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1190,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1190,Z1190⟩,⟨Z2046,(zp false [3,6,39] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2783,(zp false [29,53,54] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z346,(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),Z346,Z346⟩,⟨(R u92 Z1348 92),(zp true [25,41,55] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 Z1579 32),(zp false [9,17] [40] 1 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [17,24,39] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z1001,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1001,Z1001⟩,⟨Z1864,(zp false [20,57] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1097,Z1097⟩,⟨Z1889,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),Z1889,Z1889⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1214,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1214,Z1214⟩,⟨Z2066,(zp false [3,20,53] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2821,(zp false [51,53,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u70 Z392 70),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u92 Z1394 92),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp false [17,29] [40] 1 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u70 Z1140 70),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1976 70),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2734,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(zb 59 0 (by decide)),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u93 Z1287 93),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2096 u112 112),(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R Z485 u12 12),(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1503 93),(zp false [3,20] [46] 0 1 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z908,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1774,(zp false [18,29] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 38 1 (by decide)),Z88,Z88⟩,⟨Z1161,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1161,Z1161⟩,⟨Z2018,(zp false [51,57] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2771,(zp false [29,30,53] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z331,(zb 62 1 (by decide)),Z331,Z331⟩,⟨(R Z1330 u28 28),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1534 32),(zp false [6,20] [46] 0 1 (by decide)),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z982,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1837,(zp false [20,30] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 47 0 (by decide)),Z141,Z141⟩,⟨Z1194,(zp true [14,22,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2050,(zp false [3,17,20] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2787,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z350,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z350,Z350⟩,⟨Z1358,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1358,Z1358⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z687 16),(zp true [7,14,25] [] 0 0 (by decide)),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1589,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R Z1011 u28 28),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1870,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1870,Z1870⟩,⟨Z2637,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z2637,Z2637⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1104,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨bk109.1.1.2.2.1,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 53 5 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u32 Z1218 32),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2072,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z2072,Z2072⟩,⟨Z2828,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2828,Z2828⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1412,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1412,Z1412⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 11 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1149,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1149,Z1149⟩,⟨(R u70 Z1984 70),(zp false [30,53] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2749,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(zb 59 3 (by decide)),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1304,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1304,Z1304⟩,⟨(R Z2101 u112 112),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨(R u76 Z499 76),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1510 93),(zp false [3,29] [46] 0 1 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.2.1.2,(zp false [17,18,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R Z932 u84 84),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1781,(zp false [18,39] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u124 124)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 39 5 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1167,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1167,Z1167⟩,⟨Z2025,(zp false [53,54] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2775,(zp false [29,33,53] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨Z335,(zb 62 5 (by decide)),Z335,Z335⟩,⟨(R u92 Z1336 92),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2202,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2202,Z2202⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u93 Z1550 93),(zp false [6,30] [46] 0 1 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z986 u84 84),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1850,(zp false [20,39] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.1.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 47 4 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,(zp false [3,17,39] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2802,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1377,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1377,Z1377⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z764,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z764,Z764⟩,⟨(R u93 Z1610 93),(zp false [9,51] [46] 0 1 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2456 u64 64),(zp false [17,29,54] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R Z1064 u29 29),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1876,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1876,Z1876⟩,⟨Z2648,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z2648,Z2648⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 25 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1113,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z1939,(zp false [29,51] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1224,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1224,Z1224⟩,⟨Z2079,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z2079,Z2079⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u93 Z1494 93),(zp true [41,55,62] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(zp false [9,29,53] [] 0 0 (by decide)),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1742,(zp false [17,54] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1153,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨(R u70 Z1988 70),(zp false [33,51] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2757,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z310,(m.conC 1 (by decide)),Z310,Z310⟩,⟨Z1314,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z512,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨(R u93 Z1516 93),(zp false [3,39] [46] 0 1 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk45.2.2.2.1.2.2⟩,⟨⟨Z941,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Z941,Z941⟩,⟨bk43.1.1.2.2.1.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1186,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1186,Z1186⟩,⟨Z2035,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2035,Z2035⟩,⟨Z2779,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2779,Z2779⟩⟩,⟨⟨Z342,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),Z342,Z342⟩,⟨(R u92 Z1344 92),(zp true [22,41,62] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2206,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),Z2206,Z2206⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [6,53] [46] 0 1 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.2.2.1.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨Z993,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1856,(zp false [20,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.1,(zp false [20,33,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 48 2 (by decide)),Z174,Z174⟩,⟨Z1205,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1205,Z1205⟩,⟨Z2058,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2058,Z2058⟩,⟨Z2810,(zp false [33,53,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z363,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z363,Z363⟩,⟨(R Z1385 u28 28),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [7,21,55] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1614 93),(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z1072,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨Z1881,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z1881,Z1881⟩,⟨Z2666,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2666,Z2666⟩,(zb 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 21 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1091,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1886,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1886,Z1886⟩,⟨(R (R Z2679 u84 84) u124 124),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z185 76),(zb 51 2 (by decide)),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u32 Z1210 32),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2063,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2063,Z2063⟩,⟨Z2818,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u92 Z1391 92),(zp true [38,41,55] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [7,38,55] [] 0 0 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R Z1623 u96 96),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 29 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u70 Z1129 70),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1967 u6 6),(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z286 70),(m.conC 9 (by decide)),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u93 Z1281 93),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2088,(zp false [3,29,39] [] 0 0 (by decide)),Z2088,Z2088⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z479,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),Z479,Z479⟩,⟨(R u93 Z1499 93),(zp false [3,17] [46] 0 1 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z905,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1769,(zp false [18,20] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1158,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),Z1158,Z1158⟩,⟨Z2006,(zp false [51,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2768,(zp false [24,53,57] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z328,(zb 61 4 (by decide)),Z328,Z328⟩,⟨Z1325,(zp true [21,37,55] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2177,(zp false [6,17,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u32 Z1531 32),(zp false [6,9] [40] 1 0 (by decide)),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.2.1.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z979,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1191,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1191,Z1191⟩,⟨Z2047,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2047,Z2047⟩,⟨Z2784,(zp false [29,53,57] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨Z347,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z347,Z347⟩,⟨(R u92 Z1349 92),(zp true [25,41,61] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1580 32),(zp false [9,17] [46] 0 1 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨Z1002,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1866,(zp false [20,57] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1099,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.1,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 53 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u32 Z1215 32),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2067,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2067,Z2067⟩,⟨Z2822,(zp false [51,53,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1395 92),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp false [17,29] [46] 0 1 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u70 Z1141 70),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1979 70),(zp false [30,33] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2737,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(zb 59 1 (by decide)),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u93 Z1292 93),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2097 u112 112),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R u76 Z488 76),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1506 93),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z927,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),Z927,Z927⟩,⟨Z1775,(zp false [18,29] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1162,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2020,(zp false [51,57] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2772,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z2772,Z2772⟩⟩,⟨⟨Z332,(zb 62 2 (by decide)),Z332,Z332⟩,⟨(R Z1333 u28 28),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2199,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2199,Z2199⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1535 32),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z983 u84 84),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1840,(zp false [20,30] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 47 1 (by decide)),Z160,Z160⟩,⟨(R Z1195 u88 88),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2795,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z2795,Z2795⟩⟩,⟨⟨Z351,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z351,Z351⟩,⟨Z1360,(zp true [25,55,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z724,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨Z1590,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R Z1014 u28 28),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1873,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1873,Z1873⟩,⟨Z2645,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z2645,Z2645⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1106,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1106,Z1106⟩,⟨bk109.1.1.2.1.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.1,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 54 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u32 Z1219 32),(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2074,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2074,Z2074⟩,⟨Z2830,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1150,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨(R u70 Z1985 70),(zp false [30,54] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2750,(zp false [24,29,53] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(zb 59 4 (by decide)),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1307,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1307,Z1307⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R u76 Z500 76),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1513 93),(zp false [3,30] [46] 0 1 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R Z933 u84 84),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1782,(zp false [18,51] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1172,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2026,(zp false [53,57] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2776,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2776,Z2776⟩⟩,⟨⟨Z336,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z336,Z336⟩,⟨(R u92 Z1337 92),(zp true [22,38,41] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2203,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2203,Z2203⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u93 Z1552 93),(zp false [6,33] [46] 0 1 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z988,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z988,Z988⟩,⟨Z1851,(zp false [20,39] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u12 12),(m.conC 10 (by decide)),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1199 u88 88),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(zp false [3,17,51] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2805,(zp false [30,53,54] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨Z359,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z359,Z359⟩,⟨(R Z1381 u28 28),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨Z767,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z767,Z767⟩,⟨(R u93 Z1611 93),(zp false [9,53] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z1065,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1065,Z1065⟩,⟨Z1877,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1877,Z1877⟩,⟨Z2650,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2650,Z2650⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1119 u6 6),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1943,(zp false [29,51] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 54 5 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1254,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1254,Z1254⟩,⟨Z2081,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2081,Z2081⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u93 Z1495 93),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk45.1.2.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z883,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1754,(zp false [17,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨Z2522,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1154,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1154,Z1154⟩,⟨(R u70 Z1989 70),(zp false [33,53] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2760,(zp false [24,33,53] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z321,(zb 61 0 (by decide)),Z321,Z321⟩,⟨Z1315,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,53,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 55 0 [54,53,51,63,23] (by decide)) u64 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1517 93),(zp false [3,51] [46] 0 1 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.1.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨Z957,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Z957,Z957⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1187,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1187,Z1187⟩,⟨Z2041,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2041,Z2041⟩,⟨Z2780,(zp false [29,51,53] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z343,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),Z343,Z343⟩,⟨(R u92 Z1345 92),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z618,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1572,(zp false [6,54] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z995,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1858,(zp false [20,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(zb 48 3 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u32 Z1206 32),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2059,(zp false [3,18,29] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2813,(zp false [39,51,53] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1387 92),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R Z775 u80 80),(zp true [7,22,26] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1615,(zp false [17,18] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨(R u49 Z2505 49),(zp false [17,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u93 Z1076 93),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1882,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1882,Z1882⟩,⟨(R Z2675 u124 124),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 22 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1095,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1095,Z1095⟩,⟨Z1887,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z1887,Z1887⟩,⟨(R (R Z2680 u84 84) u124 124),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),(zb 51 4 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1211,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1211,Z1211⟩,⟨Z2064,(zp false [3,20,29] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2819,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u92 Z1392 92),(zp true [38,41,62] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2241 107),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 Z1627 32),(zp false [17,24] [40] 1 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1131 70),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1973 70),(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z289 70),(zb 55 4 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1283,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1283,Z1283⟩,⟨Z2091,(zp false [3,29,51] [] 0 0 (by decide)),Z2091,Z2091⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R Z480 u12 12),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1500 93),(zp false [3,18] [46] 0 1 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z906,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z906,Z906⟩,⟨Z1771,(zp false [18,20] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1159,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1159,Z1159⟩,⟨Z2015,(zp false [51,53] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨Z2769,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩⟩,⟨⟨Z329,(zb 62 0 (by decide)),Z329,Z329⟩,⟨Z1326,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1326,Z1326⟩,⟨Z2178,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u32 Z1532 32),(zp false [6,18] [46] 0 1 (by decide)),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2328 109),(zp false [17,20,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk109.2.2.2.1.1⟩,⟨⟨Z980,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨bk107.1.2.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2574,(zp false [20,24,53] [] 0 0 (by decide)),Z2574,Z2574⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1192,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1192,Z1192⟩,⟨Z2048,(zp false [3,9,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2785,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z2785,Z2785⟩⟩,⟨⟨Z348,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z348,Z348⟩,⟨Z1350,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1350,Z1350⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 Z1581 32),(zp false [9,20] [40] 1 0 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1005,Z1005⟩,⟨Z1867,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1867,Z1867⟩,⟨Z2626,(zp false [20,53,57] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1100,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨bk45.1.1.2.2.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.1,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 53 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u32 Z1216 32),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2068,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2068,Z2068⟩,⟨Z2823,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2823,Z2823⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1399,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1399,Z1399⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R u32 (R Z1647 u28 28) 32) u64 64),(zp false [17,30] [46] 0 1 (by decide)),(R (R u32 (R Z1647 u28 28) 32) u64 64),(R (R u32 (R Z1647 u28 28) 32) u64 64)⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,(zp false [30,39] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2746,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R u70 Z296 70),(zb 59 2 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u93 Z1293 93),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2099 u112 112),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u76 Z489 76),(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1507 93),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R Z930 u84 84),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1779,(zp false [18,30] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1163,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2021,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2021,Z2021⟩,⟨Z2773,(zp false [29,33,39] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z333,(zb 62 3 (by decide)),Z333,Z333⟩,⟨(R u92 Z1334 92),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2200,(zp false [6,20,29] [] 0 0 (by decide)),Z2200,Z2200⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1538,(zp false [6,29] [40] 1 0 (by decide)),Z1538,Z1538⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z984 u84 84),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1841,(zp false [20,33] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u12 12),(zb 47 2 (by decide)),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1196 u88 88),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(zp false [3,17,29] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2796,(zp false [30,51,53] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z352,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z352,Z352⟩,⟨Z1371,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1591,(zp false [9,33] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z1042,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1874,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1874,Z1874⟩,⟨Z2646,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2646,Z2646⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1108,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨bk109.1.1.2.2.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1220,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1220,Z1220⟩,⟨Z2076,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2076,Z2076⟩,⟨Z2831,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 33 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1151,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1986,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z1986,Z1986⟩,⟨Z2754,(zp false [24,29,57] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,⟨Z1312,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R u76 Z501 76),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1514 93),(zp false [3,33] [46] 0 1 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z934,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z934,Z934⟩,⟨Z1784,(zp false [18,53] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1173,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨Z2032,(zp false [53,57] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2777,(zp false [29,39,51] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z340,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z340,Z340⟩,⟨Z1342,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1342,Z1342⟩,⟨Z2204,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2204,Z2204⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u93 Z1554 93),(zp false [6,39] [46] 0 1 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 61 0 [57,53,45] (by decide))⟩,⟨⟨Z990,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1852,(zp false [20,51] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u12 12),(zb 48 0 (by decide)),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1202,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1202,Z1202⟩,⟨Z2056,(zp false [3,17,53] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2807,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1382 u28 28),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1612 93),(zp false [9,53] [46] 0 1 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u93 Z1070 93),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1879,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z1879,Z1879⟩,⟨Z2651,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2651,Z2651⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1126,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1955,(zp false [29,53] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z277 70),(zb 55 0 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1275 u29 29),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2082,(zp false [3,24,39] [] 0 0 (by decide)),Z2082,Z2082⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z455,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨(R u93 Z1496 93),(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z894,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1755,(zp false [17,57] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 35 1 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1155,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1990,(zp false [33,57] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2762,(zp false [24,39,57] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z323,(zb 61 1 (by decide)),Z323,Z323⟩,⟨Z1316,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1316,Z1316⟩,⟨Z2155,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2155,Z2155⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1518 93),(zp false [3,53] [46] 0 1 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z958,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84) u124 124),Z958,Z958⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1188,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1188,Z1188⟩,⟨Z2043,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2043,Z2043⟩,⟨Z2781,(zp false [29,51,54] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨Z344,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),Z344,Z344⟩,⟨(R u92 Z1346 92),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.1.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1577 32),(zp false [6,57] [40] 1 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z996,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1862,(zp false [20,54] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R u76 Z178 76),(zb 48 5 (by decide)),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1207,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1207,Z1207⟩,⟨Z2060,(zp false [3,18,39] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2815,(zp false [39,51,54] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1388 92),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z776,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z776,Z776⟩,⟨Z1616,(zp false [17,20] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R u93 Z1077 93),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1883,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1883,Z1883⟩,⟨(R (R Z2676 u84 84) u124 124),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(zb 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 22 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1096,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1888,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z1888,Z1888⟩,⟨Z2681,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z194,(zb 51 5 (by decide)),Z194,Z194⟩,⟨(R u32 Z1212 32),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2065,(zp false [3,20,39] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2820,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2820,Z2820⟩⟩,⟨⟨Z386,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨(R u92 Z1393 92),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2242,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp false [17,24] [46] 0 1 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 31 0 (by decide)),Z35,Z35⟩,⟨(R u70 Z1138 70),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1975,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z1975,Z1975⟩,⟨Z2731,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u70 Z292 70),(m.conC 2 (by decide)),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u93 Z1286 93),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2094,(zp false [3,29,53] [] 0 0 (by decide)),Z2094,Z2094⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z484,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),Z484,Z484⟩,⟨(R u93 Z1501 93),(zp false [3,20] [40] 1 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2312 45),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z907,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1772,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1160,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1160,Z1160⟩,⟨Z2017,(zp false [51,54] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2770,(zp false [29,30,51] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z330,(m.conC 6 (by decide)),Z330,Z330⟩,⟨Z1327,(zp true [21,38,55] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2196,(zp false [6,18,29] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1533 32),(zp false [6,20] [40] 1 0 (by decide)),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,(zp false [17,20,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨Z981,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z1833,(zp false [20,29] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2575,(zp false [20,29,33] [] 0 0 (by decide)),Z2575,Z2575⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 4 (by decide)),Z139,Z139⟩,⟨Z1193,(zp true [14,22,25] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2049,(zp false [3,17,18] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2786,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z2786,Z2786⟩⟩,⟨⟨Z349,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z349,Z349⟩,⟨Z1353,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1353,Z1353⟩,⟨(R u43 Z2225 43),(zp false [9,17,20] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1582 32),(zp false [9,20] [46] 0 1 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z1008,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1869,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1869,Z1869⟩,⟨Z2628,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1102,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨bk109.1.1.2.1.1,(zp false [24,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 53 4 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1217,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1217,Z1217⟩,⟨Z2069,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2069,Z2069⟩,⟨Z2827,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1404,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,33] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1148,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨(R u70 Z1982 70),(zp false [30,51] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2748,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(m.conC 8 (by decide)),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u93 Z1299 93),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2100 u112 112),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z495,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),Z495,Z495⟩,⟨(R u93 Z1509 93),(zp false [3,29] [40] 1 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.2.1.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R Z931 u84 84),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1780,(zp false [18,33] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1164,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),Z1164,Z1164⟩,⟨Z2022,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2022,Z2022⟩,⟨Z2774,(zp false [29,33,51] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z334,(zb 62 4 (by decide)),Z334,Z334⟩,⟨(R u92 Z1335 92),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2201,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),Z2201,Z2201⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1544 u29 29),(zp false [6,29] [46] 0 1 (by decide)),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z985 u84 84),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1849,(zp false [20,33] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 47 3 (by decide)),Z164,Z164⟩,⟨(R Z1197 u88 88),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(zp false [3,17,33] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2797,(zp false [30,51,54] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z353,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1374,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1374,Z1374⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z750,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z750,Z750⟩,⟨(R u93 Z1609 93),(zp false [9,51] [40] 1 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R Z1063 u29 29),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1875,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1875,Z1875⟩,⟨Z2647,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2647,Z2647⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1110,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u32 Z1221 32),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2078,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2078,Z2078⟩,⟨Z2833,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u93 Z1493 93),(zp true [41,55,61] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1731,(zp false [17,53] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1152,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1152,Z1152⟩,⟨(R u70 Z1987 70),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2756,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z2756,Z2756⟩⟩,⟨⟨Z309,(m.conC 0 (by decide)),Z309,Z309⟩,⟨Z1313,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1515 93),(zp false [3,39] [40] 1 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk109.2.1.1.1.2,(zp false [17,20,24] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z936,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z936,Z936⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1185,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1185,Z1185⟩,⟨Z2034,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2034,Z2034⟩,⟨Z2778,(zp false [29,39,53] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z341,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z341,Z341⟩,⟨Z1343,(zp true [22,41,55] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2205,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2205,Z2205⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1563,(zp false [6,51] [46] 0 1 (by decide)),Z1563,Z1563⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z992,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1853,(zp false [20,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z172 76),(zb 48 1 (by decide)),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u32 Z1203 32),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2057,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2057,Z2057⟩,⟨Z2809,(zp false [33,39,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1383 u28 28),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.2.1.1,(zp false [9,18,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1613 93),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z1071,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1071,Z1071⟩,⟨Z1880,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z1880,Z1880⟩,⟨Z2660,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2660,Z2660⟩,(zb 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u70 Z1127 70),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1964,(zp false [29,53] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u70 Z283 70),(zb 55 2 (by decide)),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R Z1276 u29 29),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2085,(zp false [3,24,53] [] 0 0 (by decide)),Z2085,Z2085⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z459,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),Z459,Z459⟩,⟨(R u93 Z1497 93),(zp false [3,6] [46] 0 1 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z898,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z898,Z898⟩,⟨Z1756,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 35 2 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1156,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1996,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z1996,Z1996⟩,⟨Z2763,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2763,Z2763⟩⟩,⟨⟨Z324,(m.conC 7 (by decide)),Z324,Z324⟩,⟨Z1317,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1317,Z1317⟩,⟨Z2175,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2175,Z2175⟩,(R (zl 55 0 [53,51,63,39,23] (by decide)) u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1519,(zp false [3,57] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z959,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z959,Z959⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1189,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1189,Z1189⟩,⟨Z2044,(zp false [3,6,29] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2782,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z2782,Z2782⟩⟩,⟨⟨Z345,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z345,Z345⟩,⟨(R u92 Z1347 92),(zp true [25,37,41] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk49.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1578 32),(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.1.2.1.2,(zp false [17,24,29] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z999,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1863,(zp false [20,54] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 51 0 (by decide)),Z180,Z180⟩,⟨Z1208,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1208,Z1208⟩,⟨Z2061,(zp false [3,18,51] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2816,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2816,Z2816⟩⟩,⟨⟨Z372,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z372,Z372⟩,⟨(R u92 Z1389 92),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1617,(zp false [17,20] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R u93 Z1082 93),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1884,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z1884,Z1884⟩,⟨(R Z2677 u84 84),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 20 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
