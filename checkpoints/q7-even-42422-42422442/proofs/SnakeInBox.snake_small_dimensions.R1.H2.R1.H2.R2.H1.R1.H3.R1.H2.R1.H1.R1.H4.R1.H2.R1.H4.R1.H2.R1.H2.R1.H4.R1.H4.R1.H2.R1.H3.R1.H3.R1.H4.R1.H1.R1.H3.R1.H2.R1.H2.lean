import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s27567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1008889885857480728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 950357387037261832) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7010609502809062080526) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803498022609030) (lf 3441021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879678096) (lf 1144008871808172060) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395921) (lf 1062965521677123622) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153052362330144944) (lf 7231970447087142141994) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 114358941237384) (lf 138546787147822) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064487979) (lf 9297933719155262193694) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 1044951125986181200) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 9445804925813288452156) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878293) (lf 1143993478645350416) (lf 4093878293) (lf 4093878293)) (node (lf 69823216705583) (lf 9371900847131911159852) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564942040) (lf 8560226073697495678984) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 7822257240352062128152) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 116011093688332) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590572) (lf 6936768486617095995412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81000834017446539126980612) (lf 918841536031588368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 954862082686615580) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 1098994318964588586) (lf 14027432081) (lf 14027432081)) (node (lf 16443662549) (lf 9445831937515448074282) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 927853686511222860) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 8265096195010743402526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 792708304429219848) (lf 614427) (lf 614427)) (node (lf 9445872513900345000124) (lf 9445795942803289505896) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253981) (lf 7600869285471334072336) (lf 253981) (lf 253981)) (node (lf 4228358193) (lf 1135030259721961518) (lf 4228358193) (lf 4228358193)) (node (lf 1990891) (lf 846758097832804364) (lf 1990891) (lf 1990891)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 810734797835190300) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 1004407180038225934) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 6567833615037838524454) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 1135014318682636312) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482901) (lf 1008908577555300380) (lf 1482901) (lf 1482901)) (node (lf 134704470204565) (lf 1062965522482430002) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 9445615768031868780592) (lf 8523800691) (lf 8523800691))) (node (node (lf 954862087049461892) (lf 7526956208386795044880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 954873077803057192) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 417827) (lf 9298077826646756917264) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1044931877552914444) (lf 15906676933) (lf 15906676933)) (lf 3211569))) (node (node (node (lf 79790579942186610048679940) (lf 3260781) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 112155286634524) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 950367283447365652) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040927441) (lf 9002857875967457067046) (lf 16040927441) (lf 16040927441))) (node (node (lf 44531361898505) (lf 123158389325852) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292327) (lf 1135020364117164060) (lf 12819292327) (lf 12819292327)) (node (lf 1777863) (lf 1153044112770859068) (lf 1777863) (lf 1777863)) (node (lf 16443580633) (lf 8781505966376422457404) (lf 16443580633) (lf 16443580633))) (node (node (lf 10268893321) (lf 954842291477118992) (lf 10268893321) (lf 10268893321)) (node (lf 1135011022429913260) (lf 8264952087519248678956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353237) (lf 7010564463514253410312) (lf 16980353237) (lf 16980353237)) (lf 17249050849)) (node (node (lf 12215181446) (lf 837753097467166744) (lf 12215181446) (lf 12215181446)) (node (lf 15503794375) (lf 9371954907919625748556) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 936856480001851404) (lf 16577781927) (lf 16577781927)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508746) (lf 8264916047727113371672) (lf 102266125508746) (lf 102266125508746)) (node (lf 128106595131529) (lf 950367282642059272) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 8707709957593427836942) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 92487031301390908245950482) (lf 109955994992668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644407632368042000) (lf 1099000915765919782) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153051262549885104) (lf 8781496949281563050026) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 114361021636744) (lf 918841538581725238) (lf 114361021636744) (lf 114361021636744)) (node (lf 94905178124558541550665754) (lf 1008893184392413214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777877) (lf 1071984268823871592) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 9445615775728450175038) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 8264916043329066860560) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1008905279020367918) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 9445669789237164769288) (lf 876645) (lf 876645)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672508940) (lf 7822320290746845429784) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1679437) (lf 116011630624780) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 7231970434992514236436) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 83565232750616) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785684) (lf 837769590141796380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101206673) (lf 950363986791481392) (lf 15101206673) (lf 15101206673)) (node (lf 134706483601589) (lf 7231970450385677025328) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371454885892) (lf 954876383787122766) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227823600260169882) (lf 819749693805658152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 936823494652559368) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 253969) (lf 9371756716550672252944) (lf 253969) (lf 253969)) (node (lf 1056831) (lf 8264961099116549947444) (lf 1056831) (lf 1056831)) (node (lf 1876069) (lf 846767993437601804) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 918821190502694940) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 1071979316391034894) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 7674638259462424887334) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 711647915559436422) (lf 13086605340) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443220149) (lf 927851479636181020) (lf 16443220149) (lf 16443220149)) (node (lf 9002984002601856041108) (lf 950367286131720252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089207) (lf 9445795912016963928112) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 9297843639466133225488) (lf 10268893331) (lf 10268893331)) (node (lf 8389107741) (lf 1008922871206674472) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 7231889363602151653384) (lf 8389402717) (lf 8389402717)) (lf 2105473)) (node (node (lf 15369412741) (lf 9371873810140984098832) (lf 15369412741) (lf 15369412741)) (node (lf 125907840344261) (lf 8265096210403906191418) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 1044932977064558604) (lf 1876165) (lf 1876165)) (lf 3195187))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91277957943850287122137102) (lf 138546786926620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 1071972719723921428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040730801) (lf 9445615762534310641702) (lf 16040730801) (lf 16040730801))) (node (node (lf 44531361882121) (lf 107212987285534) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642841255) (lf 1144030862041055260) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 1044957721847988286) (lf 2023635) (lf 2023635)) (node (lf 2105561) (lf 8707746011679214305340) (lf 2105561) (lf 2105561))) (node (node (lf 1269787) (lf 711647909048991760) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9297978762848117375020) (lf 4228341807) (lf 4228341807)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 126456052375686) (lf 954846689523630104) (lf 126456052375686) (lf 126456052375686)) (node (lf 8486430125394151096454) (lf 9298167936022699835476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 1071971067906097164) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 128655344099466) (lf 837753097467314200) (lf 128655344099466) (lf 128655344099466)) (node (lf 7969930299079227113608) (lf 1062965519663857672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 8707800029585975410702) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 123151745138716) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858284177) (lf 950357389318963242) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 8707718980185845383210) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 1144021519950659638) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 8264952079822667284510) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272217) (lf 1099008066416705644) (lf 15101272217) (lf 15101272217)) (node (lf 68727329366077) (lf 9445795919713545322558) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014031999119) (lf 837748699420803088) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 927843783054671918) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 9445804897225986129928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077))) (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (node (lf 12684992683) (lf 9298077831044803428376) (lf 12684992683) (lf 12684992683)) (node (lf 44535388872717) (lf 129756532932620) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8560145015501272629268) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863553039) (lf 83567380381720) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170901) (lf 954863182198259740) (lf 12148170901) (lf 12148170901)) (node (lf 1728707) (lf 1062965522348212272) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 8781496952580097933360) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 1135001672419213352) (lf 4094124061) (lf 4094124061)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (lf 115457138711701987074490430)) (node (node (lf 237585) (lf 8264979093723850162192) (lf 237585) (lf 237585)) (node (lf 1056817) (lf 7822338320538517733428) (lf 1056817) (lf 1056817)) (node (lf 7852630117) (lf 846770192460890124) (lf 7852630117) (lf 7852630117)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743847) (lf 1134993975837704220) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815684) (lf 950350790772703252) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718439) (lf 6936777503711955402790) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394254614662) (lf 109964249595932) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437260579116744491030) (lf 1144024264971190300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729111) (lf 1062965523153518652) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 8707709977384637136946) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 774698303697944592) (lf 10671546515) (lf 10671546515)) (node (lf 103916399665325) (lf 900814488306303020) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820701) (lf 6936768480020026228744) (lf 6241820701) (lf 6241820701)) (lf 8658067553)) (node (node (lf 15302295684) (lf 9298167898639304491024) (lf 15302295684) (lf 15302295684)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 936852081955274764) (lf 7449927719) (lf 7449927719)) (lf 3375413))) (node (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719401) (lf 819749693805658140) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 1004399485067329574) (lf 1712209) (lf 1712209)) (node (lf 17248919761) (lf 6936768498711723900970) (lf 17248919761) (lf 17248919761))) (node (node (lf 3288473609) (lf 918841537910636588) (lf 3288473609) (lf 3288473609)) (node (lf 12282405017) (lf 774706000279437342) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 1153037515835310142) (lf 2023623) (lf 2023623)) (node (lf 8523849851) (lf 8781587031169715273788) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579283) (lf 8264852992934283558928) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 9298059827641410191404) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 9445579717244617195528) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 57727649128457) (lf 711652306692849688) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 116007603634184) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353596925313064) (lf 1153049056546455564) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 116008409006092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 878288798419763216) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177462849682) (lf 837768490630152220) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027432137) (lf 950367284923760682) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300565) (lf 8560226092389193351210) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801122323) (lf 918844288233209928) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 8264979101420431556638) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 1153055659991761012) (lf 761931) (lf 761931)) (node (lf 141304224522429) (lf 9445804930211334963268) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552427150) (lf 1143993478645399568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1144019321196298398) (lf 918844280247222318) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876163) (lf 936826793187459084) (lf 1876163) (lf 1876163)) (lf 3522845))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 9371954879332323426328) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 1004399483456716814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 6936741474914936373286) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 918841536568459288) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16443154611) (lf 900822184887795740) (lf 16443154611) (lf 16443154611)) (node (lf 64327135043605) (lf 950362887414054962) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 8560145030894435418160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810731505810817156) (lf 684626310076760080) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064438813) (lf 1008905279020367912) (lf 33539064438813) (lf 33539064438813)) (node (lf 1728667) (lf 6272640657369000624136) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 794649) (lf 9298059812248247402512) (lf 794649) (lf 794649)) (node (lf 1630403) (lf 9371954894725486215220) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1062942977795899404) (lf 16443580645) (lf 16443580645)) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (node (lf 61027123585067) (lf 98959536488476) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 950362885400789012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960233) (lf 7674692302657953431590) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854093) (lf 113262784528412) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819292339) (lf 1135019264605519900) (lf 12819292339) (lf 12819292339)) (node (lf 974871) (lf 1099000917242314812) (lf 974871) (lf 974871)) (node (lf 17249001717) (lf 8560145031993947045938) (lf 17249001717) (lf 17249001717))) (node (node (lf 12282159239) (lf 837748699420655632) (lf 12282159239) (lf 12282159239)) (node (lf 103916332548268) (lf 1008900880973807660) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305045) (lf 8560081958509419560968) (lf 15101305045) (lf 15101305045)) (lf 17249067233)) (node (node (lf 88859811120685952419553314) (lf 774702701744455704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 9371954905720602493000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1153024867290284044) (lf 15638257831) (lf 15638257831)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 927836086473162780) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 950363986120392742) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886961) (lf 6936777505910978658346) (lf 17248886961) (lf 17248886961))) (node (node (lf 114908697059465) (lf 102259078152238) (lf 114908697059465) (lf 114908697059465)) (node (lf 12215287960) (lf 927828389891735582) (lf 12215287960) (lf 12215287960)) (node (lf 6510288981) (lf 1062965523690389572) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 9445777904215524180028) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 79167924535312) (lf 12550627467) (lf 12550627467)) (node (lf 8523341855) (lf 8265069181109560524844) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 8707718961494147710984) (lf 8657838161) (lf 8657838161)) (lf 3211529)) (node (node (lf 32438747504683) (lf 7526983234382605828120) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 950350789967396872) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 6936723447322287325198) (lf 1908965) (lf 1908965)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 1143997876691861528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 950362884595482632) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 7231970431693979353102) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1466419) (lf 98959536537628) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 1062972118746890278) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469257216176) (lf 7674692304856976687146) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 936845489248256136) (lf 138551552344110) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638576115755) (lf 819741997224280094) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1062965524495695952) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 9445831947411052724284) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878285) (lf 774698303832293392) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705567) (lf 9298167914032467279916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564942032) (lf 8707800026287440527368) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 8264979098121896673304) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 122608163454988) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 7231916391796985692180) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000834017453136398098442) (lf 1008913528579162128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64324987412501) (lf 1008905279020367900) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206729) (lf 950357389721616432) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 6936777509209513541680) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 1008918479804039244) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 9298167906335885885470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 846751500762972168) (lf 1007643) (lf 1007643)) (node (lf 9445872513899808129212) (lf 9445804950002544263272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509813789) (lf 7822230214356251344912) (lf 6509813789) (lf 6509813789)) (node (lf 516157) (lf 1144037459110920238) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 1044916484389896204) (lf 1925315) (lf 1925315)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 819741997224149020) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 950367283044712462) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324303) (lf 6936768496512700645414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 113810124972175) (lf 113810124972175)) (node (lf 2007221) (lf 1135009369000722460) (lf 2007221) (lf 2007221)) (node (lf 9003002018649834406084) (lf 1098994319501459506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 8560226095687728234544) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087250813060) (lf 7600743184681767469072) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107765) (lf 1008916274136809512) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 6494019600652427411464) (lf 1810525) (lf 1810525)) (lf 9445881521099197104318)) (node (node (lf 12148121733) (lf 9371864802941729341456) (lf 12148121733) (lf 12148121733)) (node (lf 97926681115941660810297348) (lf 9298167919530025418806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 1062946276330831884) (lf 1941733) (lf 1941733)) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61027123585039) (lf 113254932480028) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 950373880517230612) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040927409) (lf 9445579733737291612198) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288473615) (lf 138546787147804) (lf 3288473615) (lf 3288473615)) (node (lf 12819292311) (lf 1144027563506122780) (lf 12819292311) (lf 12819292311)) (node (lf 2023641) (lf 1004410481794383934) (lf 2023641) (lf 2023641)) (node (lf 2007273) (lf 9445588753031174275132) (lf 2007273) (lf 2007273))) (node (node (lf 10268876937) (lf 1008885487810871312) (lf 10268876937) (lf 10268876937)) (node (lf 138551150149804) (lf 9297969755648862617644) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 7674647250169005228040) (lf 16980353229) (lf 16980353229)) (lf 2105569)) (node (node (lf 15436529831) (lf 900803493189877784) (lf 15436529831) (lf 15436529831)) (node (lf 13490512007) (lf 9372081008709192351820) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1044942872669356044) (lf 15503777959) (lf 15503777959)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 128655344107691) (lf 9297933715856727310360) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311039013001) (lf 950373879711924232) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 8781496933888400261134) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 112155286683676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448525) (lf 1153037514224697382) (lf 14027448525) (lf 14027448525)) (node (lf 7852679219) (lf 9445579735936314867754) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 1134993975837835294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 1099005866588143720) (lf 14564368537) (lf 14564368537)) (node (lf 70926889558125) (lf 8560226103384309628990) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4228112399) (lf 9297933711458680799248) (lf 4228112399) (lf 4228112399)) (node (lf 69823216607263) (lf 837769590141796398) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 8707908112678497615880) (lf 876647) (lf 876647)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865974057410572) (lf 8265042148516679974936) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388921869) (lf 116012436029452) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 8707709960891962720276) (lf 15906726061) (lf 15906726061))) (node (node (lf 25839664226315) (lf 83567380234264) (lf 25839664226315) (lf 25839664226315)) (node (lf 1387172460931489812) (lf 900819985864507420) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 8265082710607389065360) (lf 1004407182319927344) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 7674692308155511570480) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371656237060) (lf 1008919579315667022) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1548349) (lf 918828887084204072) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1044909887320064008) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747998)) (node (node (lf 794655) (lf 7822239221555506102288) (lf 794655) (lf 794655)) (node (lf 499761) (lf 7527109350565335220276) (lf 499761) (lf 499761)) (node (lf 7315726437) (lf 936839987327189004) (lf 7315726437) (lf 7315726437)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 927828389891653660) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 1098994317085540366) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503516619794991923246) (lf 8707655927592038826022) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927820697673220230) (lf 107214463729692) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16443154581) (lf 954873077803057180) (lf 16443154581) (lf 16443154581)) (node (lf 9003002017000365523092) (lf 1004410481660166204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 9445831940813982957616) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 9371630615761105649680) (lf 10671562903) (lf 10671562903)) (node (lf 33538661785629) (lf 1135030259721961512) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321693) (lf 7674611221371986198536) (lf 6510321693) (lf 6510321693)) (lf 70927023841377)) (node (node (lf 12081004676) (lf 8265096187314162008080) (lf 12081004676) (lf 12081004676)) (node (lf 125908377215173) (lf 9298113878533520130106) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1153019369732063244) (lf 1892455) (lf 1892455)) (lf 3227955))) (node (node (node (lf 79791760605869320014209028) (lf 3342703) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1450033) (lf 139646432772124) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 1098994317488193556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919785) (lf 8707800042780114944038) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288473613) (lf 927848736225869854) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1135030259721961500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 1062972120357503038) (lf 1728663) (lf 1728663)) (node (lf 1908953) (lf 9445615774628938547260) (lf 1908953) (lf 1908953))) (node (node (lf 3959660571) (lf 6641539514444890226704) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 8264979109117012951084) (lf 4228341791) (lf 4228341791)) (node (lf 1040479) (lf 8707709954294892953608) (lf 1040479) (lf 1040479)) (lf 3219847)) (node (node (lf 26940786663433) (lf 1008889885857382424) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 9371954912317672259668) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760168) (lf 1062977062656868364) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1008889885857529880) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1071972718918615048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 8707908115977032499214) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 138546786975772) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101206735) (lf 950362886877184042) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 9445588743135569625130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 918841538850160698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 6863008537417445982238) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777865) (lf 1153051261139943532) (lf 1777865) (lf 1777865)) (node (lf 114852675792889672658288700) (lf 8707800059272789360708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999886538786652302) (lf 954842291477266448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551833759) (lf 1008908577555300398) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 9445831918823750402056) (lf 1892581) (lf 1892581)) (lf 3293461))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 8265069170114444247064) (lf 15906218155) (lf 15906218155)) (node (lf 51132727140365) (lf 134154579509260) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676909) (lf 9445615752638705991700) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863536651) (lf 107212584632344) (lf 43433863536651) (lf 43433863536651)) (node (lf 16443154611) (lf 1008906378532012060) (lf 16443154611) (lf 16443154611)) (node (lf 1990867) (lf 1071979318672736304) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 9002857881465015205936) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108257235077) (lf 1135030264486920288) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389107771) (lf 1144008871808172072) (lf 8389107771) (lf 8389107771)) (node (lf 1826971) (lf 6936642379230459625480) (lf 1826971) (lf 1826971)) (lf 115457101795695841518534718)) (node (node (lf 6509797393) (lf 7527172381168909221904) (lf 6509797393) (lf 6509797393)) (node (lf 1441222253663977520) (lf 8265060178308352278580) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 7315693637) (lf 855777391849848844) (lf 7315693637) (lf 7315693637)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 1144001175226662940) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 950352989795991572) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7010564480006927826982) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 112163272884252) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 927853678659469340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679959) (lf 1062972120223285308) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 8781496953679609561138) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 79167924437008) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021045) (lf 918828887084220460) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369933) (lf 7010555456314998652936) (lf 8389369933) (lf 8389369933)) (lf 17249067261)) (node (node (lf 125356406571140) (lf 9371954874934276915216) (lf 125356406571140) (lf 125356406571140)) (node (lf 7822338331541218279556) (lf 9298077857433082495048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1044938474622779404) (lf 16040927463) (lf 16040927463)) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189333009) (lf 837764092583575580) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523156041) (lf 1004400584578973734) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919729) (lf 8560081977201117233194) (lf 17248919729) (lf 17248919729))) (node (node (lf 5435957257) (lf 1008913530458210348) (lf 5435957257) (lf 5435957257)) (node (lf 1499317) (lf 810734797835272222) (lf 1499317) (lf 1499317)) (node (lf 1630359) (lf 1153044112905076798) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 9445669817824467091516) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 9297870661063897497616) (lf 10671579275) (lf 10671579275)) (node (lf 8523341879) (lf 9371846803936382615596) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 7231979435594699227144) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 1333091880732508168) (lf 6346391613663047041048) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 57729796874249) (lf 122604673400840) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 1153051255569743884) (lf 1908967) (lf 1908967)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 6863008534118911098904) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 116009617113100) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6494019607249497178132) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 107212047761424) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376486105234) (lf 900818886352863260) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 114912724066449) (lf 1044951123436044330) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 8707800044979138199594) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 927851487487967304) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 9371783745845017919518) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 639585914816921608) (lf 1007709) (lf 1007709)) (node (lf 139104664527037) (lf 8707908152260916215888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140077751713934) (lf 6715425569931664982032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650796044446) (lf 927851479636181038) (lf 139650796044446) (lf 139650796044446)) (node (lf 1925351) (lf 1044913185854963724) (lf 1925351) (lf 1925351)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025450) (lf 86864103194652) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100344237589254090412032012) (lf 950362884998135822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 7010528451209908797478) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81605370723237347941498886) (lf 927848735823216664) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548469) (lf 918836583665713180) (lf 1548469) (lf 1548469)) (node (lf 102762974726248130400632900) (lf 1004407182454145074) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 9445588746434104508464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954846693886673028) (lf 5829855753602429288464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860077) (lf 1008908577555300392) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (lf 140204578824383)) (node (node (lf 794641) (lf 9371846788543219826704) (lf 794641) (lf 794641)) (node (lf 1663171) (lf 8264979114614571089974) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1153014971685486604) (lf 15638241477) (lf 15638241477)) (lf 3506479))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810447) (lf 100059182333980) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1004406080929234964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960209) (lf 8560136018197622521894) (lf 16040960209) (lf 16040960209))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388647) (lf 1144026463994478620) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038938879508502) (lf 1153024867290472508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023669) (lf 8707718984583891894322) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 900799095143366672) (lf 1253401) (lf 1253401)) (node (lf 1135011022429913260) (lf 1135001672419229740) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305037) (lf 8707655911099364409352) (lf 15101305037) (lf 15101305037)) (lf 17249067233)) (node (node (lf 88859811084653856798556166) (lf 83565970948120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9372081006510169096264) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1044939574134423564) (lf 16577847527) (lf 16577847527)) (lf 3408183))) (node (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670225) (lf 954857684640038940) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 1004407181648838694) (lf 44535523123217) (lf 44535523123217)) (node (lf 15638077617) (lf 8707664936990316838954) (lf 15638077617) (lf 15638077617))) (node (node (lf 114910844559503) (lf 109964249595950) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 1008893184392364062) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1071972722945146948) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 8781713131959281877052) (lf 16980599019) (lf 16980599019))) (node (node (lf 837756402512576650) (lf 810727101253877776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 9298086849239174463532) (lf 34638576148527) (lf 34638576148527)) (node (lf 106390194929471084095537232) (lf 8781505937789120135176) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3227913)) (node (node (lf 90067113590792198824411146) (lf 7600770210677578252312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 950352988990685192) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 6936741461720796839950) (lf 15638241481) (lf 15638241481)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 774702701878804504) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 1004406080123928584) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 7674692289463813898254) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 100059182383132) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396576851988690042896) (lf 1071972720931880998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362329948336) (lf 8560136020396645777450) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 114361021636750) (lf 927848737702264884) (lf 114361021636750) (lf 114361021636750)) (node (lf 94902964506261946789871642) (lf 837756396002197534) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272277) (lf 1153037517043269712) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 7674728344649111994430) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 7379472327789397770256) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638307647519) (lf 9371954890327439704108) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 8781587002582412951560) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 9297996766251510611992) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 116011227922444) (lf 13893197963) (lf 13893197963)) (node (lf 110016824868412175078228012) (lf 8707655917696434176020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 1135014318145765392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325524299797) (lf 1135006070465789980) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085524113) (lf 950362887279837232) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664576213) (lf 9445534703238575964208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980732527781374738436) (lf 1135019269370642508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 9371954882630858309662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 855758700151930888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 9445831973799331790956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253977) (lf 8264952072126085890064) (lf 253977) (lf 253977)) (node (lf 8657559613) (lf 1144052852273938478) (lf 8657559613) (lf 8657559613)) (node (lf 1990851) (lf 1153002877057400844) (lf 1990851) (lf 1990851)) (lf 3424553))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 837756396002066460) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 1062965520066510862) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 7010555472807673069606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113810124955787) (lf 107212987154460) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154581) (lf 1144016568389681180) (lf 16443154581) (lf 16443154581)) (node (lf 8117540287063797563540) (lf 950363987596787772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 8707800048277673082928) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 7822104113566684741648) (lf 3691192343) (lf 3691192343)) (node (lf 4094009373) (lf 1144024264971190312) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 6936741458422261956616) (lf 6510321749) (lf 6510321749)) (lf 9445881518900173848766)) (node (node (lf 15369412781) (lf 7822347307946563190800) (lf 15369412781) (lf 15369412781)) (node (lf 97926681115943859833552900) (lf 9371954895824997842998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1153018270220419084) (lf 16443547845) (lf 16443547845)) (lf 3326257))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91276186993368266130636814) (lf 116553870016540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405532684431) (lf 1044951121959649300) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936145) (lf 8560145025396877279270) (lf 17248936145) (lf 17248936145))) (node (node (lf 1140957193) (lf 138551552344092) (lf 1140957193) (lf 1140957193)) (node (lf 12282290327) (lf 1008922871206674460) (lf 12282290327) (lf 12282290327)) (node (lf 1777815) (lf 1004417078864248894) (lf 1777815) (lf 1777815)) (node (lf 2007257) (lf 7674728343549600366652) (lf 2007257) (lf 2007257))) (node (node (lf 14563877001) (lf 1134986279256293392) (lf 14563877001) (lf 14563877001)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 7231970428395444469768) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 15436406918) (lf 918817891967795224) (lf 15436406918) (lf 15436406918)) (node (lf 15503843527) (lf 8265096221399022469198) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 1044949469739221004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 128654404575370) (lf 9371720692151699734552) (lf 128654404575370) (lf 128654404575370)) (node (lf 128107132035209) (lf 1044951121154342920) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 9445579720543152078862) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 113254932529180) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573321) (lf 950356289807319082) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 7231979454286396899370) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 1144001175226794014) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 1071986467847127148) (lf 15101272265) (lf 15101272265)) (node (lf 70926889558077) (lf 9445669818923978719294) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 86441664369572064459407374) (lf 9371720687753653223440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 1008906378532012078) (lf 105015911309471) (lf 105015911309471)) (node (lf 942187) (lf 9003074032256896827400) (lf 942187) (lf 942187)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 11879686315) (lf 7822338305145354944536) (lf 11879686315) (lf 11879686315)) (node (lf 59928551710733) (lf 127557509644300) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 9002857866071852417044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 107212584484888) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058227) (lf 918834384642424860) (lf 12685058227) (lf 12685058227)) (node (lf 696403) (lf 950367285326413872) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 8560136023695180660784) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 1135020368882270286) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124085) (lf 954857684640038952) (lf 4094124085) (lf 4094124085)) (node (lf 2056413) (lf 6493893499862860808200) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 237593) (lf 8264961079325340647440) (lf 237593) (lf 237593)) (node (lf 8657543217) (lf 8264979113515059462196) (lf 8657543217) (lf 8657543217)) (node (lf 7852597349) (lf 1044926379994693644) (lf 7852597349) (lf 7852597349)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 61027123601455) (lf 954849988058529820) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062970472298815690) (lf 1099000914155307022) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114718443) (lf 9002803832771928522790) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394321764490) (lf 107214597963804) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 1008916274136809500) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 950373883201585212) (lf 729159) (lf 729159)) (node (lf 2023607) (lf 7010609522600271380530) (lf 2023607) (lf 2023607))) (node (node (lf 10268893319) (lf 711647907975233552) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1144037459110920232) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820749) (lf 8560054936911655288840) (lf 6241820749) (lf 6241820749)) (lf 8658083965)) (node (node (lf 15302295724) (lf 9298113855443775946768) (lf 15302295724) (lf 15302295724)) (node (lf 125908377247941) (lf 9298167921729048674362) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 855787287454646284) (lf 7449944167) (lf 7449944167)) (lf 3309875))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189365801) (lf 94561087356956) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125265038) (lf 1153037513016737812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709713) (lf 8707908129171172032550) (lf 15906709713) (lf 15906709713))) (node (node (lf 5435957261) (lf 1008913529518686238) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 1144037459110920220) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023647) (lf 1071979319612260414) (lf 2023647) (lf 2023647)) (node (lf 1153056760913527000) (lf 8560226102284798001212) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3959676955) (lf 6715326490739862650896) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 778271) (lf 8781496930589865377800) (lf 778271) (lf 778271)) (lf 3227907)) (node (node (lf 57727649128487) (lf 1134990677302804504) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9372081013107238862932) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1071984262045827084) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 1134990677302951960) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 1098994316682887176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 6494001592850987663380) (lf 16846250155) (lf 16846250155))) (node (node (lf 909820593553129611) (lf 79169333723152) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 837769598330101906) (lf 139646432821276) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448465) (lf 1004406082405629994) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 7674728333653995716650) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1008913531397734458) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 8264961087021922041886) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 1153051261945249900) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 9445669822222513602628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 1008885487811018768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015844192414) (lf 1135009369000722478) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925349) (lf 792711602964119564) (lf 1925349) (lf 1925349)) (lf 3408153))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 12685025453) (lf 8265096191712208519192) (lf 12685025453) (lf 12685025453)) (node (lf 59928820162573) (lf 140751649374220) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 9445795896623801139220) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863536647) (lf 878301993096364056) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685058227) (lf 1135007169977434140) (lf 12685058227) (lf 12685058227)) (node (lf 1728659) (lf 1098994319367241776) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 9445579739234849751088) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 1144037463741677664) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504349) (lf 112155286683688) (lf 33539064504349) (lf 33539064504349)) (node (lf 1728715) (lf 7231790284410349322248) (lf 1728715) (lf 1728715)) (lf 141304358985967)) (node (node (lf 794653) (lf 7822320286348798918672) (lf 794653) (lf 794653)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 936842186350477324) (lf 7852564549) (lf 7852564549)) (lf 3457325))) (node (node (node (lf 22541129293831) (lf 3228009) (lf 22541129293831) (lf 22541129293831)) (node (lf 61026049810471) (lf 94560953106460) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 950356288330924052) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 7010609516003201613862) (lf 17114718415) (lf 17114718415))) (node (node (lf 9346855575561) (lf 113254932439068) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578646) (lf 954875276826345500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974919) (lf 1071972722408276028) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 9445579740334361378866) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 810727101253779472) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021037) (lf 927836086473179180) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241755165) (lf 7231916385199915925512) (lf 6241755165) (lf 6241755165)) (lf 17249067261)) (node (node (lf 30239724216359) (lf 711652306021744664) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1062952873400696844) (lf 16577798375) (lf 16577798375)) (lf 3506485))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719377) (lf 900814488306286620) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412365) (lf 950362886608748582) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 8707655929791062081578) (lf 15906513073) (lf 15906513073))) (node (node (lf 44533509398537) (lf 1135014320024813612) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499289) (lf 900806791724859422) (lf 1499289) (lf 1499289)) (node (lf 2023575) (lf 950373883738456132) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 8707908141265799938108) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550660251) (lf 9371657637358869921808) (lf 12550660251) (lf 12550660251)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 7674701293364533772296) (lf 1826975) (lf 1826975)) (lf 3514795)) (node (node (lf 1333122667527872550) (lf 6641539518842936737816) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 99135754527527676485877828) (lf 950337595827666952) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 1153055653616320524) (lf 15638257865) (lf 15638257865)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 8264961083723387158552) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 116009885581324) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 6936741465019331723284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 80999653353768227677749252) (lf 878301992559493136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 918833285130780700) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1062965521945559082) (lf 15101206733) (lf 15101206733)) (node (lf 112434676543674628493180980) (lf 8707908131370195288106) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 954873085252239432) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610987) (lf 8265042151815214858270) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 666607512983797768) (lf 1007699) (lf 1007699)) (node (lf 9445872513900345131228) (lf 8781713142954398154832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080612377) (lf 7379508356586416799760) (lf 2080612377) (lf 2080612377)) (node (lf 139650796011678) (lf 927853678659469358) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990887) (lf 747678904554258444) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 774706000279355420) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1004406080526581774) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 7674611237864660615206) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058197) (lf 927843783054671900) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 950367285460631602) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 7674728336952530599984) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813074) (lf 684626311284719632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860061) (lf 918844280247222312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1663131) (lf 6936723444023752441864) (lf 1663131) (lf 1663131)) (lf 140204310388927)) (node (node (lf 319523) (lf 7822338300747308433424) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9371783759039157452854) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 846773490995822604) (lf 1908965) (lf 1908965)) (lf 3522863))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 102258474024988) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 950363984912433172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960177) (lf 8707709970787567370278) (lf 16040960177) (lf 16040960177))) (node (node (lf 1140973577) (lf 123151745048604) (lf 1140973577) (lf 1140973577)) (node (lf 12282388631) (lf 954876376337989660) (lf 12282388631) (lf 12282388631)) (node (lf 1777875) (lf 1153037515701092412) (lf 1777875) (lf 1777875)) (node (lf 2023657) (lf 9445795913116475555890) (lf 2023657) (lf 2023657))) (node (node (lf 1677893641) (lf 918813493921284112) (lf 1677893641) (lf 1677893641)) (node (lf 138551150198964) (lf 6862999537914772619308) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980386013) (lf 8781442887394336833544) (lf 16980386013) (lf 16980386013)) (lf 2105597)) (node (node (lf 88859811120682653817520134) (lf 810731499300290584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 8265096220299510841420) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 1062953972912341004) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 1008900880973791260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 950367284655325222) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248690353) (lf 9445534699940041080874) (lf 17248690353) (lf 17248690353))) (node (node (lf 114910844559497) (lf 112163272884270) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638710399027) (lf 6862963501421172195358) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 1098994320709419076) (lf 5973385241) (lf 5973385241)) (node (lf 16980598971) (lf 9003074060844199149628) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 1008885487810969616) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 9371873825534146887724) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746397716005191888) (lf 7674728314962298044424) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293449)) (node (node (lf 90068884532267570048622626) (lf 8264852997332330070040) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614601) (lf 950356287525617672) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908937) (lf 6936768483318561112078) (lf 1908937) (lf 1908937)) (lf 3178821))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 6715389545532692463640) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 1004407179635572744) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 8560136005003482988558) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 102258474074140) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396644407632502259728) (lf 1098994318696153126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153052362061512880) (lf 8707709972986590625834) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 936845489248256136) (lf 1008913530995081268) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 94905178124558541550665770) (lf 954849988058660894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1062977069569114216) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 8560172060188781084734) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 7600833256674315042832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672815) (lf 9372080991117006307372) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 7527172385566955733016) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634004080183119200394) (lf 122608297689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484331) (lf 9445525680646158417940) (lf 16980484331) (lf 16980484331))) (node (node (lf 81000834017453136398098436) (lf 1144021517400522768) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1387141674136125460) (lf 1144013269854748700) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 14027399313) (lf 1004406082808283184) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 7010609521500759752752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 1144026468625399884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 810742494416699432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 882780298318807048) (lf 1827037) (lf 1827037)) (lf 9445872510601273245884)) (node (node (lf 6509813785) (lf 9297969740255699828752) (lf 6509813785) (lf 6509813785)) (node (lf 516145) (lf 6863008549512073887796) (lf 516145) (lf 516145)) (node (lf 1089999768121016514) (lf 792724797103849484) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 900806791724777500) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1062972117136277518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 7231916401692590342182) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955783) (lf 107213926793244) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058197) (lf 918844280247222300) (lf 12685058197) (lf 12685058197)) (node (lf 9003002018649834406036) (lf 1004407183125233724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023667) (lf 8707908134668730171440) (lf 2023667) (lf 2023667))) (node (node (lf 3691241495) (lf 8264825971336519286800) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 954875276826345512) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 7010528434717234380808) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054)) (node (node (lf 15369347205) (lf 9298086833846011674640) (lf 15369347205) (lf 15369347205)) (node (lf 117111747322053) (lf 9298059835337991585850) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007269) (lf 855781789896425484) (lf 2007269) (lf 2007269)) (lf 3162419))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169870) (lf 123151745089564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 1062965520469164052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 9445588740936546369574) (lf 17248936113) (lf 17248936113))) (node (node (lf 26939175837705) (lf 139651063988252) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388711) (lf 1135023662652096540) (lf 16577388711) (lf 16577388711)) (node (lf 1728711) (lf 1044951124778221630) (lf 1728711) (lf 1728711)) (node (lf 2105577) (lf 8560172059089269456956) (lf 2105577) (lf 2105577))) (node (node (lf 972861642219094152) (lf 1143993478645252112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341815) (lf 8264961094718503436332) (lf 4228341815) (lf 4228341815)) (node (lf 794719) (lf 7674692286165279014920) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 126456052375686) (lf 927825091356753944) (lf 126456052375686) (lf 126456052375686)) (node (lf 13893165191) (lf 9298167932724164952142) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1062963868517138444) (lf 1908841) (lf 1908841)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204810) (lf 819738698689396760) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769540) (lf 1044957718224109576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 9445615749340171108366) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 116553870065692) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448521) (lf 1004399485335765034) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 8560145027595900534826) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 6862999530218191224862) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843417) (lf 1099008065611399276) (lf 1843417) (lf 1843417)) (node (lf 70926889492541) (lf 9003056047545201262654) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87421577519247) (lf 810727101253926928) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866551) (lf 1144014369366392878) (lf 140200551866551) (lf 140200551866551)) (node (lf 942147) (lf 9445795890026731372552) (lf 942147) (lf 942147)) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 8265060162915189489688) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 127558314950668) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 9445579723841686962196) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789811215) (lf 878296495538143256) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482931) (lf 927841584031383580) (lf 1482931) (lf 1482931)) (node (lf 1745107) (lf 1044957720908464176) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 8707709976285125509168) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235091) (lf 1144027568137027662) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124077) (lf 1008900880973791272) (lf 4094124077) (lf 4094124077)) (node (lf 1810587) (lf 6936615357632695353352) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982)) (node (node (lf 6509797401) (lf 7822257235954015617040) (lf 6509797401) (lf 6509797401)) (node (lf 1056829) (lf 9297996781644673400884) (lf 1056829) (lf 1056829)) (node (lf 7047258181) (lf 792726996127137804) (lf 7047258181) (lf 7047258181)) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 1008893184392282140) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 1153044109683851278) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 9445525690541763067942) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394321764486) (lf 107214866432028) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638307680295) (lf 1135017065582231580) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 1044951124644003900) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 7674692309255023198258) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282175639) (lf 79167521783824) (lf 12282175639) (lf 12282175639)) (node (lf 95509714816837451367415836) (lf 1144052852273938472) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8389369941) (lf 8781415865796572561416) (lf 8389369941) (lf 8389369941)) (lf 8658083937)) (node (node (lf 15302230148) (lf 9371900831738748370960) (lf 15302230148) (lf 15302230148)) (node (lf 117111747289221) (lf 9371954898024021098554) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 882808885621522444) (lf 7047274535) (lf 7047274535)) (lf 3326259))) (node (node (node (lf 110510650499207) (lf 3178869) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719405) (lf 810742494416699420) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 950352991003951142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906709681) (lf 9445795906519405789222) (lf 15906709681) (lf 15906709681))) (node (node (lf 44533509398541) (lf 4496670760) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 1144052852273938460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 1099000917376532542) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 8707800054874742849596) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 7822131135164449013776) (lf 3959644179) (lf 3959644179)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 9002857859474782650376) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 57727112241161) (lf 1143997876691763224) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 9372081019704308629600) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059530792) (lf 1099005860212703244) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 6862999526919656341528) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 1153037512211431432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 6936723450620822208532) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 107212047613968) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620331187) (lf 819754091852234780) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709085556937) (lf 1004407181917274154) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 8560172049193664806954) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074131) (lf 1144021520219095098) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393267) (lf 9371765731446508404766) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777817) (lf 1099009165123027054) (lf 1777817) (lf 1777817)) (node (lf 141304224719037) (lf 8707908145663846449220) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459918) (lf 1134986279256440848) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139650796044470) (lf 1144016568389681198) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990885) (lf 846754799297871884) (lf 1990885) (lf 1990885)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 9298167903037351002136) (lf 15906250925) (lf 15906250925)) (node (lf 59928551661581) (lf 950340894765252622) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 6494019617145101828134) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 878304192119652376) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170901) (lf 1144014369366392860) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 1153044111965552688) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7231979457584931782704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 1144052856904466556) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570860085) (lf 123151745138728) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (lf 141304358985919)) (node (node (lf 204817) (lf 8265042144118633463824) (lf 204817) (lf 204817)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1044928579017981964) (lf 15906709733) (lf 15906709733)) (lf 3440943))) (node (node (node (lf 40134925950983) (lf 3309929) (lf 40134925950983) (lf 40134925950983)) (node (lf 34637770743823) (lf 3087335452) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 950357387842568212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 7231970444888118886438) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1140973581) (lf 113254932701212) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544503480342) (lf 1008918473160097820) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 581655) (lf 1098994320172548156) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 7231979458684443410482) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 819734300642738192) (lf 12282224791) (lf 12282224791)) (node (lf 139100905971885) (lf 954857684640055340) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369885) (lf 7674638242969750470664) (lf 8389369885) (lf 8389369885)) (lf 2105599)) (node (node (lf 88858040197222780681601030) (lf 83565568294936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1071960072789655564) (lf 15638257863) (lf 15638257863)) (lf 3522869))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703017) (lf 918828887084204060) (lf 3288703017) (lf 3288703017)) (node (lf 44535523155985) (lf 1004406082137194534) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248886993) (lf 9445525692740786323498) (lf 17248886993) (lf 17248886993))) (node (node (lf 97316511015049) (lf 107214597963822) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482905) (lf 918821190502776862) (lf 1482905) (lf 1482905)) (node (lf 9076798002143725928598) (lf 1044951125180874820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 8781695117560772362300) (lf 17114833147) (lf 17114833147))) (node (node (lf 12550627475) (lf 774698303698042896) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 8560145008904202862600) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 1400875) (lf 7379409281792660979736) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 950340894362599432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 6494001589552452780046) (lf 15638257865) (lf 15638257865)) (lf 3506497)))) (node (node (node (node (lf 873778601320824964) (lf 3539279) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59926403964941) (lf 9297978751853001097240) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 116010422517772) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590604) (lf 9445498659048394145812) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 81000833945388945089052676) (lf 878304191582781456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661834773) (lf 927840484519739420) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556881) (lf 1071979318270083114) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549875) (lf 9445795908718429044778) (lf 16980549875) (lf 16980549875))) (node (node (lf 46730922074117) (lf 1135017070347386952) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010609527555859234970) (lf 8265060166213724373022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 747672307484426248) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345131196) (lf 8781713156148537688168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080612369) (lf 7527082309176361648144) (lf 2080612369) (lf 2080612369)) (node (lf 1144019321196298398) (lf 1008922871206674478) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892547) (lf 792714901499052044) (lf 1892547) (lf 1892547)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994347) (lf 86864505847836) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871749) (lf 950363984509779982) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 8560054953404329705510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 1008913529116033048) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 954865381221548060) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632852) (lf 1044951123972915250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8560172052492199690288) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 7379382255796850196496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 927851479636181032) (lf 4094074925) (lf 4094074925)) (node (lf 2056347) (lf 7010510420318724866056) (lf 2056347) (lf 2056347)) (lf 9445881521099734106334)) (node (node (lf 352291) (lf 8265060158517142978576) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 7527172402059630149686) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 936845484885409804) (lf 16443613413) (lf 16443613413)) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585063) (lf 109955994943516) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 1004407180440879124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248936169) (lf 8781496947082539794470) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175854089) (lf 123151745310748) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388723) (lf 1008919572671741980) (lf 16577388723) (lf 16577388723)) (node (lf 1827033) (lf 1153024867290570812) (lf 1827033) (lf 1827033)) (node (lf 2105589) (lf 8707718990081450033212) (lf 2105589) (lf 2105589))) (node (node (lf 10330573011789929414664) (lf 927820693310242832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138551150198956) (lf 7527082324569524437036) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832804045) (lf 9002803816279254106120) (lf 14832804045) (lf 14832804045)) (lf 17249050849)) (node (node (lf 88859811120685952352403462) (lf 819738698689249304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 9298167931624653324364) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1153025966801928204) (lf 16040911015) (lf 16040911015)) (lf 3473719))) (node (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879686289) (lf 1135001672419213340) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 1044951123167608870) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153052362330144976) (lf 7010609518202224869418) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 96766755192968) (lf 123158389325870) (lf 96766755192968) (lf 96766755192968)) (node (lf 34638710399019) (lf 8264916051025648255006) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 1153037516237963332) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 9445795918614033694780) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946329101) (lf 1134986279256391696) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705591) (lf 8265096202707324796972) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764496) (lf 8707745983091911983112) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326217)) (node (node (lf 90068884478223274941366282) (lf 774702701744554008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1004399483054063624) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 6936777490517815869454) (lf 1925227) (lf 1925227)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p27567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360c694844b086e2d7c1188d4b0ece1dbe30181bf011610dc3b747a98ed6361c7bd8d7d0b6a0ed40e681d1046208e401080351a961d9c6948d831a6e06fc0458603086e12e40ff83c50f5221dc3fe476b8b8e1dac5958d67059208c40e64d318096079259ac1e103c6004c2cd821096571dac43285c704662cac6948d8303b200e40e180351afa112c69b8437030a2a72432c5c710c91dae2e3876b10cb0b0c0e6476b83921dac432823a96570b0c0e848659a961dac6c186030ece06fc1648f7b1a5235f404584370b661dbe7a781fe8ecf352c0e48d571e8a09043b3804b1a611dae11c8d670392355c1d686df1b111d9e6a581c91aae3d1412181e50bbe36120ecc29d1a82076417d876b0ece0744007876f1b0e3dd41b082330472358c6a583011acd1dbe14e876703a200d469b8d290042003c3b582131ef635f41da8d4103b20bec0e485b505460a946b18d67052a08c411c8f731a96360c7bc808b086e07fc7ac8f508ecf34a43b582130b862cd46a581c91b06171c6c38f79038e16a42c9829d1ef635f41da8d410056022c21b862310b6217c3b3876f0f5220040ff83c51e8a12dc25c81e51a6e00540a0476b853a07246ab81cd0b86360c3b58b2a8ee71dcc4324f6d90ee1e726a0c1bf1a960a746a08b351b03170c11981cc9a8307046b181bf1a96084c7b881ca966b3dd45958b351b0d076614e81c91aae076410981cd0f57170c6c1876b844a34a20ecc29d1ef635f40e48d571efe170c0e681d1047208cc0078011004200d46b38d291a9634dc04582a5053e361c6b1868d05320b347b982db1eda35043d487ab0ece1dac3cf81d903da1b8c6c04f7f9eea361c5958b351a963de46c185b1053a3dec6be8d291efb022c21b8f4f04013dee01c85c903a12cae7ba8d871b060a740e48d571eae07340e58d7d0b2616f400580351b0234a42258d37086e0a8c5958d6305b607a27bccf751b0e360c14e85ff0c06352c59a81cb1eef00341064b359b060a740e48d570462359c69482a1054a358c69b803503a2165c2de85c91e4e36046be844b05b60b6421b8d411aea07b41228b349eeb072437186df0d112146428879c8f431dbc3d0484f8b221dcc427404d8772013423285dd07d1182e30181fc8c13182430585409edb07247b68d569ee7352c6ab8f45047e0ba46ba47bf8f3a21dc3df4f719a5200340e48d57044208946b38d8306263d7a7b7c7bf04f93db6694886f8116085c0fd41d9876a07642c385cb0ba23d442d38d85086e181c6c141c990de07227b5c8790f5511467b581cf0b2616542284f6b801600340f2859b04190a1e08582869ed33d643c04f67876e00e42e483d49ecb0edc01c85c907ad3d7e306820e8f27142426447718ee21e4a7acc8770f511f263cf88790f9111460f280130419112e228852b089521be11b8235045a360c6b38d291a9621bc7ac8d7d0b9207447ac8d7d0b9208dc6c182351ace34a41168d4b10de180c109829d058234dc7af82af1ac53d8e0528f6190c61e1e41c87869ebf00a40c283b7011606fc180810b04021ea43b387810f1a02940948429096e0f627accd29045a352c04582371b06180c0df82351ace084c2d9843700563d647af8d63060208043d487670f02216c0528625030a1c4469b82cb1b0d3d7e01583b5056e0ae469b8d87030a12e405283c51ebb1e147adc87310013d66694802b046e360c21b85b3076a08d46b3822d1a9621bc0458603037e084c0e885970b8e361c388862510b6217c3b3876f0f52200410083c505f60c0425c8d631ea634da437c08b0c0606fc109800f004200e40e180351afa34dc1da85b3086e061405287810f0a1d9c3b787a9100208041e282fb060212e46b18d8706c31a3414d41c99eae35f4437800d004200d46948d370392073414e82af05860aec6b18d871ace0704085868b09720614094878d0ece1f1c14582fb060208246a541c9806a34dc6948021001a0ed42ca85a90b86171c0e48d831b0e10dc25c83c50ffa20043b3876f0f521e1442f820d1a9606fc301808b043e0804052862505f6061438483611acd21be7ab8d7d0396073c14e82c1055e0b0c15d85950b52170c69b8d631b0e359c6c1810b0972070434587110d3a21bc3b387c705160bec180820b1a953d5e01c85c9039d3d5630b8093041d3d4e086829a965735040f68b2a9ea31e043fe80a502460f12428c76710a217aa7a7c6231e9b1ea443b885a9e970a5414b800f0b2e074a7a4c5590a0a15fa6aec1bf0082094c0ed40cf8b821c72066c0cd0026033a6a7c03f0b9e076a6a1cd431a9e354c12c8d5c9a9f090c11f8d7a9a87350c6a7824d1a8d34ee69d8d391a8609146a34d3b9e9234fc11f8d3a9e93094411e8d529e8f177c30386569e8b35046ab823d1a95309e2b7850f0ec616021fcc40507f213da612cc25184e13da7a1c61504193d0619387078e0e1c142d3441982e6007a209c41909c2104a260c3b7098217141ec460f8c22183c2a04f3f907a17c643f88248bdf17c42c385ee9e7b106c21d47758eea207279dc7030e853ce620e84469e6f184c108433582d60cd41844f3587de0f0424483218ffe21e4410431f864214fc18f4f338c061882798c5cd0c0a192a797cf2f15820cbc53e4f2f86620d145b54f2d82ea0652795c367050a0b52794c285065a0aa2793c10d0531) (q (ReplayFast.packedGroup 6 0x20ac44148818ade3ea2405c3dd1e7a0fdc40588108e271c4c0918880a06f07547314825904a0fd281ac4a30b0940ce05e80bf003d125e2ad84970afd40c6253807902ce13cc20b502f857a0be2816c1d51c85409e3fc83b2a0472ca41d94fc58df61be42d3480d8a5e14fc39247b98f72145c287901a8f7b21d440647b98f721d743de81b5205e1d747e288f3204d402e317902c8f731d7481881b50f7a40cc3ae81b120163f144c48b850dea0db48118b79170a052c0418b5904e2192417a8b59170a15ac2ba839716ce066436281d501521ee439950339f722daa3ccc7fb0f3140c60da902f835a3f14504502d8c4e169a805cfc514ab06848054885910a09c452a502b857a0d627d1c56f1f4540a6443856b110a1cb27e2c56f1f891f2e43987ca9f5b1bd42b5837f0d8a1cb23f2cfad0fc9409e3ae85170ae61bdc3648fcd0e7e1bb432c82f706b21c7a812c6f506fe0cd2811c14b0aea030c0cc82f5072d3f262b78fc8a04315cc32a873f0e861b541ca4f978aea0e4c7cb501f8aea1954061873f09e211b2404c815101112f625684bca00b15d42ae90048b0315bc2c04b318a122cc23dec1a10f7940760bc84210a810e3e2b9838e9fc70f7c7f147bd9f721ef2415c845105540662b790058a22160240ac88710293e6e1c38ffe8f7b1ef4805481d8d921d4c7e687dd8dda3f7c7d347bd836a40142ba8f9b029606d4041838d16ce2d640ea827107222e14362856b06ca05d42ba81b10326262405480c316f2192413487bb0f6e1ef442288750ff620743ee889120321ccc26b851f08bd2cc62578b30898712bc261479d895e1e7280dc1b5200940661b282d703aa2d6280bc5630c6a1c7280ac6cb0be61bb2809c4f70dda17f41f450118ac61c72807c6fd07221aee2b987530d921d0221fc4af0ac21aec21f500d872215cc7cd500b836a2bfa598c6ad166140263ae8684a00f15d47cd4f2d8aea3cb2802c1ad1411400e3ae8fc0a0031fec3de4fff83aa0b5a3dcc269111a131e43687b8826f12bc2634131826e04c400f4ffd8aea055c0ba819a9ff714f42274ff98d4a169a7fbc3370e253ed6296852f06453e662ba8fb4871f0e3c7cc4ff580e601b400f416d82da0b547f9c3091fe31f6c7f7c87f0fc93fb625683bf09753ef63788fbc8fb3221c3ec482f910e20bc26d4feb8d9e1b4c2d34fe98ade128c286857c8ff31fec3fc4fe7911a206e436881a9fcb18d4250844c9f9312a42c14335850a0cd27e2c55d0b01131e09a84c69f5712cc2a0446d892a11b27d4c55b093a15f27d0c5f90b4e3e1e31386fb0e392cce2de81cc966315842634b2f895e3e1a596c55b093e15fa593c8750fb91e5e43a879695e31b2c36385a68107020c7e28af094ab221c593408394aa020c28b8fc881073eac597876301052ca67d08884964f1fc41d9408394aa3f242ba808316660bdc17a8b2716520d040da8b2f1f52160459885430ab23eec34d8b2c9fc719542334fe18e021bfc2d34fdf89661bfc3494793895e1e4a7eec25b1d613f6e257855f098d3ece25784c68107020c3ac8fb289870f1c26149ff895e130a421c845108525de08682948107020c28b850f13fe06e459740839f66020c2b984a90b09020e4bb81b114a90206040800b01053f662ae87209f4f17e47d34fd78d461acc2d34fcd8eae1b242b9869f0d561bdc7e64fd5851a0c7a7e9c6f306661c4a7e8c2851d993f3e14683229f9b1cfc7e5c64d0ca2169a7e4c1ad13fd3f1e0b980bd03253f160d08a548fc31fec3f04fc3910e22127e0c5630c6a1c8a7cfc3491f3d3efe2b586c506e61cb27d9cfb314a93ef62b586c507121cb27ddc6c506e63ec27dcc56f1f513ede1ef841690fb21fc43e488191023edc25f4827904e1c4c43a8880904b2094405c87f10153ede43a88269f6b0e340ab8f2c9f6706d45974fb18ad61bc43a68f9f0e5a3ebe43e8fad90fe22223cac82510fe1e527d5c1b514a93ea62878fa29f4f1b242b985f30b4e1c04326873e9f4b1a7c35585a68f3721143cd4fa38aba1d7c2c04fa1910e1fc27cfc74d1f3b1bc43894f9b82963cb27a4c56f1e911e762af83c709891dde032879d10ee1dda7ccc7031f2f1b543a041e78bc6079a7cacf9505ce3e1627b85e31f093e560f18d878d96361a7c9c04703c93e4604885409f1f181412d808d03fd3e362ec8d308fd721a43f54f8b811a094c0ff4f8985d2078a7c3c559098d3e1602881e49f07023c1064f81876a10dc1e242b385663dfe3468298900b20e44024f798c1a08327bacf5903fd07ee12882ff03fa07ec2c5800503bd3dce2ea85a69ee30f8c00f4f51876a12e41e14f4f830a36227a2c739072d362604380d9013918ae31585a683cf01440f34d878bc613da260c0370981215643988549b0b05e40bb801e8f0721e43c14d7d8e2218926aec7ad0f4235723b2c7650011358e0bb83228ed31da40044d4190e6217a69bc3b50b6a12e41e247ab8f1e21cc3c2443f8a0e131a0ecc445087e15020e4c1c91aae076410987ab039a34a411082bb1acd1eae0ec81c90f56355a3e3c8770f8d2d7e29d844c90e31a7409487718ee221c2595c6010b9a1ea631087278b22216c43b88488e3f1c7c296872683b307646b381c90756355a3b5c0eb01390f661db83d88ecf014427b41d985761dac6c381d91ef635f42da87a90b86) (ReplayFast.packedGroup 6 0xc42e181ce8d6f171c0e640cf8ac21adc06789fea1f3184c10550f78032050287ac9ff028143ce2e181cca1e300447f550ef8aaa026c0c3507f8bbe41fa876c5590a0a1602875c5610c5e1adc38e50e98a8e159a873c54708fa159a872c68908c61a02871c03500721312857c507215d437e4ff90df1f651a4614b86910d1e1d02870cfb313fe043486fc03702714376296852f0649436e2538f66884b13cc0aa8469084a007a3cec5070f39436610686130c1a1a1286bc387209f19241ee841b209e1cca819d0cd206610668668199032e055420c50d59fd61d12869c48f0caa1a1a868c597052d433e37a8d1887cf05d40cb40c187ce030423450cd82e205440ca50cb894e04227cfc1711f3d43262f68065218f1df442b50c5a04a1f947d650c382e21502860c41b08b542fe31b87229c5b048c716503182aa40c2826c097209942f628684a50b0942ee31b871ea173143425185849fe30dec0fc8e92855312fc7f882a8a16f187438a503f801640fa1c5c0350713171c0e9438387120e0c1c5838116250e0e581838317150e262eb837f07122c122ebc38506f60e1c58d45d58bae175427b50b58a8a12fa2dbcfc50b7216da814c285135934668148566873f15d42b9839e9a2b34543888d18a1670efc25e4fa99f523e722c1c4930b0542c610385a68fc31f844484ff190561f527b5c28506fe1b148128ff105a91f067b587c0a15f0f7c2478416a15b1ae438f50ab8ee6188a79cc6351e7140a6814883a8287158c31a8446827b050c007813ca153144c2fe840ea14f128408150a5811e007a2dbc5b70e3d0d36378834c8b2316443fe50a38dea0e042b650a18776150284fc65508cd3fde34d8ff6a13b0efc772509b9fc21cfa84cc5bf0c0e169a7fbc6f31fed425e7ae83c0a12b17041ea40c582e603140c9509387d213da826c54d1e7a413425d5091828e3ef426dc6c509b6222a847c5c507a142361ef8466a1171b1c349508989c613d40b350878c6a128434450858a7a1132841c5c507ad42061ee8d4ea0ff012c0f44f3989163ce283ec7530dee41ee364873ea0f31b1481050778b920f62420c81b108141d61c98194a0e7115c7f3872aa0e314ec227506f872241aa836c015027141ae3818740a0d3222c0a284daa0cf00cc2255065883e169a28fc51f0e5521d62828874a0c7169c830c4230c9e119a82fc5f109750a3e00c813882a7054c147505d8c26083282dcfeb0e7d416680a8fc50e41415e1ee8458906717ac4198852a0ab00cc1e95053883e1502439c50f0ec616120acc15910e541462878b2c8ebf143c2bf457d8a1e1d7c2be4f3f9e7e12ea827cfe708ad41364098828a09711747f3872e904b15341df8825097940c60a8801ea0431bc42b6501f8332064c0ba8396851f0a3c0894fe3883a119a7d3c3dd08b93e8620d84589f3f05440894f9b8bbe07a27c5c0a908b11e363b2878c9f0300e42e481d29efb195479ac6f70e7d353e20d8456910f00dc1ea487f80121e1243cc3df081d012602484f690ef0f344ff48758ab215f2439c153003d21be2f98fa090db16cc7be486b876a3cd2434d01f204107ee0de81fa90cf1454818485d8d8a3e6a42cc7571f4d1dbe10f876e909b123c7f1446d8ae211b2425c5571f3d21160de8f8a8ff716cc7c0428783820a1a396c1ef1a9d182e0df886e8af706fc30541d7837a075a144c1c105110a2e0e0828a83b706f40ed41df837a077a0ffc1bf03fd08060df820083fb06fc0fe4203837e080a1e0c3b507810f0e1da83c2878b0ed41e244598ad2116225fc4ad097d12ee25684ba8acf159c2bd456d8ad61cb20c6c56d03191cbe2b5872e8e5715ac39547338ad61cca22fc56908bd11762b4845c88af15a422b445b8ad2116a3ebc7fb0fad14964228524801321cc004478f90e61e3a3bdc8730ef520ce43c88328ed321e43b447ff90f21ffa424c87910b9204e43688128f6b21b43da47a790da1e9a26dc87509b51e9643a87a48fa721d43e9476d90fe1db2408c87f102120c644388308fc7221c3f147ef8fde21aa41cc7ef10b1201e3f788068f1720e43c5477d90721df23c8c8690f21164643b85908ecb21dc3b2483790ee219a2c8c8490b2120d642685909067212c2c84525906e1492418c8330a491db641a852489b720c426d40098eda00227bac21d0c0606fc3878f331eea216a0eec1bd03b9130e283855f098541260a581948e6315ac3984b2d8ade2cb269bc02d1a6d3e3e0df8f8e9e7715cc79d43d1876e0f421ebc3b707ad1a4e2598692822712d408945838ade160a2bfc56f0afd15f62b7857c899712bc26544c5895e1312264c4af0991109e1dd842687a70edc1e943d5876e0f52234c57108d116162b7858487d30ee41f4446b8ae211aa233c57108cd11be2b8846e8e8f15cc3a3473f8ae61cfa3a1c5730e8506662ba8198832715d40c941958aea06523a0c5730e811d162b98744892f143424b4ffd871a3ff235dc6f70d753f7e3678fde88a308b422850478292059a0cdc575033541161f084f6a0870efc1fb50419f320be2248c3df0922105a81fc015027d40f620e844ca077144c3ae90398bfa1bb20cbc575032d3f1e2ba8fc6a06b0a1472843ff87fe13da6a0c4b919690d3634d834c892f15bc24b48018ade144c3b190348e273504400434d895a155c1a687129f53))) (q (q (ReplayFast.packedGroup 6 0x93615d824c89bf06b40da89fc849b29541268c23068a14ca126c527049a15bc2ba84df181e0b041618fb318b633647ab817f199612e452681ab15c9303e0c185338a66093429885730ade15d41578c0f034a06ac79789eb06460bc41ce4c0f8ade15d452781b9180f0bdc4ea4a55849a15bc2ba8a55147a06ac53e4b9785c22e462ec81e2971f1a2c1454b0d97061d3c5c34b0b8b7a2c1e01881ce8f8312e4573476f842e1f022ebc43716dd13be0148f4e89b3069452743ad8bb207a21c1c5b30edd0b4e30181fe849b0aec126428d851a4584584428d83422e5a126d11f0ae615d41d6828d05a60e0c0f181e1049a1764023839d181d0e0e15782d3051a0eb488f85730aea0e74299853106460e0c63d81ed049208f46748ced224a325a1c1c5730aea09142eb838318ee31cc17e8bbc849b09341d184d885a70a341d682d3223e13bc14e85330a6215bc2ba852709be0abc16182c11f662c2c1918b8f18f633bc62f8cbb03d607b4345810b180e33a48858ce3005a12e42da8b07173e068c4384b0b8ae615d41ce44ef8ae615d40f181e10bb2011c157839d0a6614c41918b8f181d0a3614683ad04d614cc29882af05c20c8c5869154851b447c1d6827105a614c4276856f09de15d429382af05860bbc14682330e4a2e840d58b0a875b14cc29885730aea2e44179839d19560eb45864b9184fe32ca1d2cf331e9a3e3a1d1c5df03c50b4e1d283a3172230f46538c8905e60b4a5ffc04b03c10b4e2998531198e0b4c5c783ad855e0c8a169c245047e31dc1698c94874b32241d28bff0759303e60381f119d10eb61d083ac97ff14cc2988c3919122ffc19283a50746447c6208c0f03da08ec3358b0d19d1310602582f303c1303e2998531064a2c3463d4bff874a30e488f82d3011e44e4688823317fe1b7c6414bff83d607b43738c0e874b30e464483a3223e0e9462082d3011e31c489c8bff03de1b9c6574c41995614cc2988325161b44f458643a58746322465583a5196d30e61d18b91191230e41d08c4087472e442b8857504fe033461e83a3188e1c443878c4d0dbe313a1d1c5750ae209fc0668c3d045e0a341d18c40972f06ac5484b9199ca32245cb8cc7189214cc298822d064a09fc1998b9099cb32245cb8cc7189215c42b9822d192e096c1298ced18f63d1c333913119d5323e3008622972f32245cb83770ae615d41ba913d06de3f3c58b4b97991215cc2ba8b0d1f9e45441bc837316052c362b98575161a2e5c1bc8b04961b15cc2ba836b06da2c32624cc890a6614c46248325191e33946798caa99cb32246248c8f0a6614c41928ce519e70bcc5c7c5730aea0e0c586912b171d3396644911f198e339463d81ed19d20b0c677870d0e2233cc3358cea99cb32246248c97198e323c109912719da3e3c3d987ef058633bc386871119e633ac335867119d2339422a8f30a24f331c2b885731e8e33ac38882c319dd323e647824b0482325a647ccab04ae323a624cc890152458c624912722ce31ec1258c70a2cf09741238caaa2c715bc2ba916322cb2c240d08a90a2c715d40d59161836a28fa8afc7510e9a2e8a7e7c5330a623f3a644c5730aea0bcc1ce4c8399061c44644515b808e0782688c2331a2145160238d158bb20792688cd1119c2334c38582c319b134461618d150e1e1c3468851438a62149c85f4cb38ade15d48ad4c49989232cc12691449967450c6554c49989233b41258cb2a2b7455c8ad915d836a06c44b8515b8ade455c2ba9159949e06ec4a65157835206840d58962a2ab32ac1d58cc6a2a70de41b9836d162545465868371171d453e51d914d836a2bea8a5c1a1229306ac533514782fe02721cdc03f07354516131825f18720b4c6385143849e092462082d318f545062ef81e4a27f095c04681fea27b15cc2ba837706ea0da458d43ad998e0eb4679513b87e617b289cc5710aea010c06851378c0a07fa89ac5cd0bd944ce0208261073544c63878cf2a25b1804896428d8ae615d4146839ca25f011c00f512d8e1e1882895c37d172d0e6e2e881da851b0a341cd43838ae615d41c14b918ae215d45828b91015e2642894c62d0b4d2cfe5a18b3f08ea2cf2893c5710ae6184c2ef8656a24b15c42b986130ba6195a890c08f1e6d0a362998531051a0c9a41cc5ed10721e8a88fc2f70ade4494890911f14cd44962ba9125147544860ce9120a24b15bc2ba89f195f606bc4f8512393ae44860d18a00a23f069c4eb4c9f8bbe34c2169c5710aea0b4a26cc5710aea08fc1258c9f18920b4e047804b01a10b4616984d905a14476289851700fd446e01583c11eba027a88cc60d045e3e0a3e0c08b0f81445e2018f668f831814121827d0f8207fa3dfc0410b9e162e123827d0f7e076a2c3c5870b16188a88ac8070efd444e045823d03fd4446324872ea21f0f7423c8458a21b14242b086ad13fd18c632983e508cd0f362af841d091618c41e68446a21710242dd803307ad442627f84790acd441e27f85490acd2cae2d58b2aa20b2234447881b1086115c2668566a207142c039813302cd440601985bb08120f5287fc5610ac60f622e2c5c10b8a1c7a87ec65509561a226eecdc91e4e368a6e6c21f1ddd04ee0058015027536ce6e68db31d22086c6ee4db3843a089c6d94dcd9dbe39fc10f8dcca1e3170c87881cea1f7) (ReplayFast.packedGroup 6 0x260a8f8c1850251185630a820ea3b720547e191daa3df075413451ed8caa41f28b8cfc3102a19248b8872aa3d7004c0f246bd98e21af282ec2b504620c4c2d0829b003241728e8c23123a147a601481850139479e16190b2a3cb010412381daa3c7011c03f478d9b0e424a105c615041504963c6812499670d5c65951e18d8a1d3c68c51df8ac21bdc38e51dd895e12cc35e51db88ba116c26a851ea3b31b2461388730a5a19a439f51d789e6064a8eac7030e7d474e302825903f9471e007800b238e0a628e8c30f04111686007800d062608c410785a10535473e01185ab086e47361f883c08af708742bd51cb86323cda8e4c23303a5471e2ce81e8a38b12a443951c38a1e1d642c04fb1899e3ec230bc61704192fb67e6919e97b71d3c3a88bec96371d445ed48778d62142443b4b1796362c5a675c1ad19d542d627c90b499db13ec6764ce582e23392158c6170561404e80a901290df1d74437504f88e6413a86bc6c521ad10960a88424a12315ac848480b88e6202a436c1bf10d921ae013886a9abf1c446af51c18cee19ac22551bf8bee0f842074bdb8e9e2f6a8ded125047546ee3788714a0071bf480151b9896a12cc14c51b78de21cba8dac5091fb546262fe84129fc715c420e848b23123f8a8b8c47522e117ee2fd85f50b4d46ce2108094a14312c485051b1843639da8d7c5490e29454e33891529f3b15247ce51ad883a11aa8d0c79110050f362578571083a122c31883cc879f0f3c26251758ffe214a1e6c3cd22e93eae2d387071f553f962b18fe4a1df1bdc3aa91a086970d2c877510f8a8e443a8d5cfdf1f95206640c87bd233921a637b8868a3533ecc26585071ecd1b3e36787408b8317041ec51a7806a05025c5c371171521863f5886082ef00d40e5412d825a05da58dc379163546960d081ab15990e6e0f5839aa34717141ec51a1a02e0afc7e0519f8eaa1bdc80b4d858a5a1d02060c571083a0f3431887070a8203046c2519d87ba11cc1fb4fff9e9a007a3a1c73f0e863f2a1c2c147070a3ffa8cdc3950e8146661e78448904f153c4135197894204226cfcae7159e0efc56c417782ee367a8cac4a108953d860508f610c452e2e1ba8b8aa327128408251918ab612742bf40c9809603222c1c5830caa124c295852d08ce463e278873ea10311cc840518d834a27728c5c1ab15d546262738540a30f06940d581a113d546161a08ac2a307129c344518194ae09ec4a9504589521d6c2c246d78dae41128bfc5c107a145f632c871ca16f09dc1d948698eaa21a27e9c553068e42da35cc5531fa51a9e35c86a70b4d45ee3d08784a2f3185c213517788ee3cf28bac7070a8145ce77284371ba11fd63da87f4965f1414597517189aa353a7b8c3b91ee142fe3b090be8ef31e0c3bc45838eb6160a8b7cfcb0eb61cfa8b6c6d50e7d45ae3ad8fe8904f048441351698e5a00fc3bb5167966e09bc0415163867e0eca8b0c81b1051416e32a905aa2b3042423180fea2ab010c06450cb80f2432a83bc03920ed454e32d873ea2a31db4444513d8b8a0f4289cc2c1226300d40e8512b806a074a893c1e103c6013c6c342b181260842086c10d05620a62892c5c303a1447e021807aa2271b543a2510f883611d432491050e6143f632480b1218143a623a90e883a7170c0e950d39ef6104a859c5c703a1416e24a846a909b195442690d30a76108c2fd905aa1530f842f2509fa1fa1a0284ec6f11a313cfe23e83bf1e7e159a5dec1f906152c6e1b8836b17792c5e8a98b17163541d6005800d01913a461968333065e2d8a73dce7b1d223b6c1808ede9cf741d474382fd1cf541d618182ff1da14176107859503a5411e1dc84b109ed3f3e797847515913efe44b81bb11c13d3e46281ab11c13d36285812f208d3cbe239847d15bd3c3e8ab91589c633b6471882a31e1d367e14881138292044a68ed0f3039a171c38e4d119b3a34740f58d9e962f0dac58b4cf391123fbc184476d895a15343b648cd91b6007a035c8cd003d01a6034800100d533be3988fe721812ade1b68367156d33b62a690b2962f0d9c1b68b1699d706dc0dc896293fb27f40d481ab128d27f64fe81bb12751efe0f687be904b13ec4124ce9842e444a672c151032532de2b98cb69893151462443078de20c1a671c031039533660ab9074909b15cc42647fb80561fea291c5050a450e2e165838a8afb15742be474385263f7a367c6d30d9e3f847e5874288af11e41ee8456999705d42ba86fd0ac61502663c175032532ee20d910e996f12c41dc85170d9213da659c6af0e3d209e34d8827097d32be282855913fd329e24d8c94992f14fc3914921894e325248dc1a3112d0c6e18d8540828711c463981431233246423a847d1235246649084791231050e1db83bb028532561db83b900f214542084c89892a31da641c3b70776158c31a844e98f711cc84e4c7787760ee484f4c73876e0ee48544c718a12131262fc51709620ee4366814f09ed316e0d088e0989f06b44704c4d8eae41ea624c4f90acd21e62478878988f19042f386808a47156426243078e9a3efa182c3070a460c12620c08f20b930f62218f669873002c00680d09207240c2d34c238bb216f40e7800b03c914ce104820b001a14ca607c6930b4d162e020858a8e5b06f43964a55808e01ea299c595039d)) (q (ReplayFast.packedGroup 6 0x6e44ec4a0d85c20e8a4c6c03707a5220658688810e9a26343dc91c50362262a4c6c8810e9a29fc7dc8b0c91032c347dc8749161a463c287888116ee2e1c5b98a8121da2e0427d83bf035a283417b922f16ca471423884930d3626348268b7ca31f2c343a490b8961b2c343dc918f0e9e2a028c7cb0d0f7229f21e6c55f0799416688686ad0ac2171482c505ba19a0a547294ff39fe60b424c4c0a9015a02dc4c48b790caa416c236853b231d3cd60f183a30da63cd293bc1e317fe07842cf800b083149d61bd8e5282f7006c00e817b214149ce87986b70e3d1e563ca815e9fa30d9c7e84b5d86863a445ae416d850a05b2938cb6916da0dbc7488fd0a4df06dc4a84b8583722e0a586cb0d0ea21d345c2526d835a29fa935c6a11f9549a60d089d8a4cf06b453e45ef807a0fc403290c70bdd499618682ad052d46860df808d007a1d92093c4b90b66042c093861d2341498e28589fe907307bc2e783f10b6620e43964f51805a3d420eec03f0b9e07bc0ee4161808a058403d461f8e26187a5c7c10b171d019e403877f00cd49860199094a4bf13c4376525d8dda1b343638298a4b70b0c8794a2d886e12e45164871897200b4085868b054621c292cc1ad1545492e9258ceca4af40c427b525587ba11ec22e504b8c92412a91ed23d1891409e8138846903b145c40e47dd8d921f72929c51724a31b243ab923f0dd9493e362851e83e707540f9521b87ba106c90d451fa212192441d88151f86147c22b524d8ac618f491b524b90462054840506b8d9241aa924c0a9032d4906364906ea4431ad48da47338c921cca90cc6b5026d47ce0a58fc724323fd28e6c74f06ee443a308c611084d44c62dd86ec9357151c23a89aa8d7b144c20b468d8b8e44c418f90dd05721a347bd86bc9e47171c8984d858d9236148e14f198b5e473274ac5d10c0a09549104e079d0a396c1298e0690a321440ed4d919b223c8c1f88f189a973a541f88d4aa3df18dc3ae9236888f157c1e384468b0b143c2c24d95a47e19fa696cf011d1609547314b8b8e96259a139c27323dd2d66259829a960b052c0c94b0386d62c14589836916052c161b3836f16092d5e7ae80a481bb037406b8d2096ab0fc488d4b53829a01221b5c36b17152d4669680e51b292cb60a7814b0729260e4c18b58940b1b24678864d0ca249024c1c983249228142878b2d23e5260e3b18b532492281487690b916ae2d4427e854d077e471443989830926016c5aa8a6d012e202a924d1c50a22260c8c88fb916b62d4c2a988730ec6200424990ed16a22d545368b57077e025c27d880b00ba020a923c38f041643e439f52458a120f5a921c663247d435e0b98192a15b18bc85650d38c9e42327cac4a70bfa434a733c06d00f20584849446588ca0332679c5170d92052c2ba8759203214a4296852f09ee41ec026819299e3198491f4bbd82c62ef2659c23519c52ef601780f7223d273e89382e51f290c4e189829a8c97092432549cd8296331a2bec55d0af9272e40a8fc31a9e135439549af805e05023f2c381135e1f9485149c5850a33cc7d649bda24e40da4daccf1224e399a4d7c6f306762ef2184c6f3067a05ac18449459112222c4488fef164e1fe4182894505a126ae324841b220a44424d1c6370eba32ca4c9cf9712df14fc66c43db87b6272a4b0c4d508bd0f6e1ed896f034225822bed2430af9251611e83b287b70f6c4d789451f3226aa4a2c945139e3ee44e686f10a1e1d8c44089bd0b0a42e44c98471092626d486b89c487b70f6c7dc89cc87b725144e7874d07b60bd44d152438dee1b248a98fcd0e3949067eb86ec928b1d64364850f0ade470c294852d0a5e41ec4b081ad128a052c0c984f72172013291fc8590dfe31321edc3db134725140d6896087b726ac1b383db139e41e44448fef12c226ac1b386f3066a0bdc4d143db9396143c2b786c90eb2258491f8817034225bc0d691c30b0a2514294852d0a5e11c40a584f720f6064c1ed84650c8202a422e89c4a47f26ac4b083670de63fbc19a89a305ee06b44a249cb939606d44b0523da3b620ea91dc343076548e65948faca46f1bf41aa87229abb357442252358d921d12919c74f189a2e1a89fc603227d48c621783ef078148be2888584a45b053c28a86d6a45708d415d81cca453022c913c6030401457631c844a809f079c0f4804f09ed3c3e8ab915d1e1d4896009800d00f9488e1198b0a85131a2c14440bb811a3e3c05d878b0f611e8e3d187b32443076c00281fea43f14fc0cd4f718a2a3dc400f80710821487613583b2a43733b48b0d16108b147ee061849523f5486607c81710325485e0a680bf03251dc60da81b1128d1a760d881b51349049e08584b90d16049c3b8869ca343049c8d083c4a42b0b6414a5029936240a44d252139ae20fc4775521187c21052907c0150032032a087c29512ee043c0b3520d8a8a151c2a58ad49c5b1a6c716520b9ef607442de8414a413023c1085167a2ce09c413b8b58a22b16bc1f88069222a0f02903d1250476072a441c88310863122902c031240716f40e85201811e08228ffc4b5095e05028fec68d052d47ee0a58fc70326041c0b88ff4a1d71bdc3aa8f969ff315848758ff90e3944c61659130a3f300f401180d500c947de2d585cf227547d600680ca826f142c09b51f3836e) (ReplayFast.packedGroup 6 0x15d462f81b50a920ccc1db8011003a006c00b88e711b601ac4688fbb0d2a04d426188cb05aa234a0a1ce490aea22ec45e89371182317c4878fad111e210c0a1454b8a9615144854143828631240da890a917b392445d856f076e443446688c3117a1bd41b68143189220ec7e19111116523362b7857518be004400e801b002e23340da806a919b0edc8868011003a006c00b8f19036a233278cc3670aee13e42a281b51f7e239c37a91e108e211e464a88d09c931d3c7248e91836a239a724c8bb18e73cac627c1b5115920661df84fd249642040ae8818828715bc23c8471028631cc48f492f836e225a496c4a318e52286450892b8a1e4642494c4a718e5136e0a284db1f5924461db89288adb1afc366891106da15b2494c933221a24c2485c3b70022007400d8017119a443447248bb917606b40db91c5112d23660d78932917706e4627456f8ade236445d49058dfa392246cc1ad11b123ae27e8343104d212e38884388db3142435a84c88adf23644758e91125615bc288814b208e1b64366890a8db33a44495856f0a22052c82383b7109624a465786d921d9212e78c892f06e63a444958511029615bc7dc892d0e9a411c35f9021111221f4425869b05ee2412425cf19125e212c46c4f199e323cae0a58cb69e332364475c1a111d53a460da88d89c9315d40ba90a0826b142c09a4e418d9a15d40ab90469b0b14dc29884f6992f01d40844b878c1a3e0a5c2c52f192d16de2db8722970708d444046338ac227fa315c6330c550b1e01a82c703952e0607983f300d12dfe2d683f11ea12df628787590dd92dee1168b06910715244418ff696f300ac052479589f61e546764b71a3ce1bb25b6ca8915160efc5474b69a41e2da40b38b6b8282002c8fa4b6980864894065480987ba0efc20d919d101211625b3c2c921652d9634d90b496c72d8c1db910c96c7142482c4b618c721a125aed0d103a12d6e717815d1ae12c36018807e95fb449c72849b595fa281c4c58a7d0ac61d744da86af1603405c29d8fe4936b26d457fc2f5161926d63ae8083150215d40c68a71161a145c536838703aa26d41cb86fd1a392bf6503898b14fa2a0453b875d15fe29bc17b86af13b2140457e8a7901861254179901f09ca13cc27a846d08d21bb4295853b22f92bfe0dc89d915fe0bd45384aff950206e44ec814b031a0b343628aff14e60b5453c80c3203d2bfe0c68cc71e5a29b40618365221e29e257ec18d21d220ec57e8a711f3229b453986f522e12bf60c686c514da29fe1c3910e85ab0a147d6888f1086222c593837f0d8a43a426882d49417223440d9080940f3ee44c545838eb6160a09ac1350991262e53f81b5170647144c581b114fd281643f809c930b20044c249f382960e5c0ca498594ea06c48e28984931306b493749838de21b141c3904e92c30e4c889478d89e21b1c83147678ece1e3247ac4b5218522be2b18f3891030b2435b4743828a21722c0c7d91e5511960138f1886b714b48e1418d96ca119417b818d24da282a0c6c46505ee0d6c0c68b6511021d243a1834911ea06b4457858091eb1b24837835f010615dc4c182710a1e0b5c8ec8e4303aa06b45034743810615dc4c182710a1e0b5c3648a71118e07542c0906f06be29cc19991d91c85160628786c90b0214b483d919b0ca219347eb86ed0bf21d0a232c74911020634613850f0d9214b483d8465101719842c2479b9c8637f41298e7088cb1adc376435b831a22043a482f506b61a4493489f286b71d24440838f16ca0bcc1ad818d0aee260c28786c90ae649b45ae846506ca0dd41b492350e822bf429685370a7e055c8b584f7009a066a232c0830aee260c13886c9248e15cc348879b05c60b848ec85771306143c7218e71194a094c12a84f71bfa3ac402690bd08c91e6e36492350e823a9c29686690ebd1a461c98d84831b2d940c682f50d2106365b2818d0a2e1a463488a0b0ea22822348cb65170a1d449334521877e202a0c6cb6511021d2416b818d13061d445ad42d78ae60e8c89382c58a6e41ea0c6cb6511021b2404187490d220d9416291d5072219041388655031a1d440d58b00831b2d9c57f8b7903aa051c4c482690f761edc3cd8775164e063416b852112c123ce14283371e963942162cb6511021b242b980830e9209c4162875116d22db40ea88f30caa194447a82f906b63a445be8b6291eb19545bd86510c9a23d43648fd7140a1bb42fe866316e211e472448f396ca1d4444092330dfe23cc17b81b9141523ce5b68b6906b63a445bf8b62858b020c13888f316ce2e0c5b581d506662e0483d92510dfe0b141ad8b6116ff0a5c81a42c585ee1ad415f82c514122dfc70b811d14f92e065c18b6b066623cc364864d0caa19445c08fd70fba1bb415686631c852e065c18b6b06662d9c2b982f906b62d845becc751c860a141408e511cce043a348cb651102020c3a4906b0d221d445be8b6a8d231b243a086ff20d648d447a88591f961bb4359869106b649c45b14b7d86d21b243a086ff20d648d44798b67170621647e581d506661bb4359835b1ca92dde0ea927496e738dc72183011c812d96440874916ca1ee428b82f520fa1aec0418a0d118e15f43648f7d20fa231c53e8a7114da2fb47e681d504e229dc376903b1f9e19843318e4896cb3ee43dc8a7d161b)))) (q (q (q (ReplayFast.packedGroup 6 0x14d47bd844f06622a7219dc29f0542314c7918ca08673219465085990a7214dc2578c531eae326425c8339193616f4599922b183a0abc6498c91064e06144388abf067629ea19ccc531eae326425c813f09d613740b384e709ba04fc2f3841517f632641f884af02ba28a209fc0310a7214dc257852923ce328409f8c53120a2c1c6718f570b860aec1578c99193a1c946498c91064e12e4388887117960ce44c54905827e314c01891e7194214dc29a84af0a5208d411b8c1d192632743928711030a2b9c25c8c9920ee3d94201844c827f00c425784b50582058c09f49038b9e479247fc04300f9170601985c080d306e4034439b84920e6a47ec4b9086e2dd247dc4af096a0af44d74485857e121238dc2fb06bd16fe01e80df00c9121638d85be86430f04190848491ef157c22648e9842a3752472c8e511d236bc10e8dbc91d3089c10f8e7091cb370c73a821b1d5d23667b38f2313fd234621b8cf48b7f16fc8ee48cf886a33e244dc4fb1fd907f6302825503f90c76890831b863a0c6a3b8c02301d20192368c6d11ee50f46675877113d606ec49c41b387a2423c89841a3803a23340d188ff092a06ca0d1c89b119a23fc00e83bb077211a406181a2919b0074464c49310e5226e44d81b111911d6e1f88d82834723a40d188c88367226c0d988c88afb1d6c2be40bb84b602ea465c02923e1230e0139114841f08c410748c18eba2d8a438c5b510e122f66418bec917316cc91848b78eb24762453c547114d20be10f882e916b1b245be48b385462e3a452c2d924c9108e21190d2914316d47a845a18062478a15ac2b50b41227e01891e68127024c8bc46178126185a43bc55f10ed227663b801c9133322400e48939a62166c7c1486d803a404a417c60310d91db63a58f9c873f153c7fb404f873e013a3b5c14b220640ca19ec60301161ff440288071eb2218c3c482010c4a0cf4052461f808e45022ccc0350582072a2b7c01b0aca45e420c43cf8abe0f3a107c2bb041d10662ba854109d6065200dc00d0036023c20c420f839a072c2ca800d041d15b6900820902e6065a1e2c5b30c3e0f122b4c4eb0a81155626485648a97145403b81668a8726044be874b12fd147e0bf876a8a3b29640ea8a9689bf0fac1f444d3a30e137c4ea81b9149d1316288904488bb157437e8355217d0b2e4ff82cb098910ee2b0890482fb19241bb87308287420440b88110aaa106c2b483bf24961db40be843a803b050c22e856d00390b562a782d488bb00740d091c509a50b561a188a082870b5422e81430a3a06c4467451d88ba23340d888bc88bb050c44f88cd112606b444b42d5a38a007600e806b8022166447081ad117e0bdc0e8401d85aa007403589111d2101ae0a189171e5606e445b401d828601ac00e854b05aa11742b7874f113a1b1444c851f08ea151c2b488a50a0205142b38d191076147441783dd0a85229628f88a509fe11d42a385671076205465d80a9139a22ca452c8b3124223ea44ec51f1f3223da44cc3650a3e11d42a383e7200e22cc05485010ace20ec40a8cbb0a8724a447d451f88ea151c32485a50de2146c887851f06ca0e1c1f380a923b648f441d889d21d2144c2808e41200e22d228dc4750a8e133c26a85671082353a22ec1430ade244c2a18f991212244447e89270c920e1c362874f0a361cc4446888f1036210c2b384cd0a02117445c80a91399150e49489188a3715dc2a1851b0a922414461472b8d921d5c8ea45a58a8e106c88289cb0e5620ec26785668a9706ec2a5459f8a2610522a5c1b5112d00760dd801d0a96246c44c454b8a96007400d80171196155a2a5c01d0286233c0d9889e803b00740a1806b836a233a00ec2d50ade0eec2588ccb122224747cc85770a960eec2588ccb0022007400d80170b3e06d445288e700d623241b986c50de2147c8f088d10a02329c456459f8aee152c2d185a50b3e1664472890f120623644608f2b194e24dc927891e91b315dc46c491d8e9e1d4449b49118d921d5c837490b895248ba46dc4b91c55233600d80171197032c4e648c5907a43a2136c1d504da38da461c933124a26ac49b48bd925e22b2291c4a122b90e2e291838b195d22ee1c98f9702ae487a453c4f91e7d229623c892911a1155e44981af112d152e2a588e10aae1544488489d876e2474886891e8a9715242a547e98a7e1c72269c1a9112d050e26988bd1176050c0d088ac8287050c26988bd035206843b1922f0952225a292c80f104610e438584ba8287050c2698c5b1179134e0a188bb0ade230c795889d126a1bd42ba8c5f121a15a4470816b114a248c20d855505ee241c81287e91ed6134c29248a591c2229417b8906914b43143a68c831265228634d8fba913b15d462f8f2b0296004400e801b002e3ee444e88e711ca01ac495892d184e21cc18388d311a214bc238888d08360f740c9881b1f1522767958fb9118a15d462f856902d6229c0d888a108361d8c8e290ed113a22941ed9151060d22868e288a0914f47140d888a6918b1bd43798936918722fc8e288ad0362224a45ec14311da15b68e28899036223120a1c14305ab06ac0da88c4828722ec6398e49117615bc0a18c4f0de615d428b814b208e0b5441d8fc30ada3eb474842d58a92442416a8577189206d423888d1192a3efa16ac5492212) (ReplayFast.packedGroup 6 0x7ac17ed0fb11f50b260e082c904420aec63a42c9838214d4257852905fa0b2483b8f651162113463f840303e22fe2164c1c105fa320462880290646321463e85b3086e0bc442f88631eb61e1c69b82c9030a03ac05342fd83820c8c28f811b09ce13a411985cb031a17943358c8a85e3180421b862283830bc47c987c10a3e046c17885cb058607046018c11182a08c41128f570bae30220e0c7c10586147c08d82f10b960bf40f882bb0052334466b8ccf055e3e344588cb9187633240e0810b010e00f41da84b90eca1ff43fd47c18a3e046c17882fd06461f0416181850656172c29b85290e4a47ac3e68c13182230543888d311526093c5fa47cd896212d4018912e8f83172c0f882c3030a088401487c11a160abc7c688b11986312c67e81c10216021c01e8d89076a21fa3e0c5290a6e0cac39280e7030a1f347c688b1030a12bc15788ef198232f438887c091df039c0298185005209ac25781c1021623bc25c80ff07b523be1108cf918861c44043803d1b12238c43f48b18a6a12bc29490771eca100422647cd84d612bc68382af0e2232fc438896519ee1a0c25090768b9712cc258860d0b86169a178c2fd0646147c08d84af0b96176417881f11a120abc16182bb197e342c66781c10d1608840c287c904663d5c53d84b919ed1f266678d0b0a6e14a43928d070c021c442d8862111c61c9a178c5d905fa0c8c28f811b0a6e14a41788c13181a23ec1958221030a0abc1618c01182a070434583a104663044392871111c62caa1d0c4af1eae29ec25c8c0885e317642c982fd0646147c08d826b096212d40188047039e007c1188233011e081459a83a11a1a3344622824f030a036417843a18a3e046c2c98031039e12c425a8047003e081459a808f04621f2461d82e1074230fa3e4c51f0236164c01881cf096212d4023801f040a2cd411882330bb20bf4191826b01b21f246848ccf049e0614178c9530d06129c17885a08f93147c08d85930062073c25884b5008e007c1028b350462021410985cb05fa0c8c2d582cd00520a7415782c305e216841f587c919aa32e466b8601049e0704085868b05121f343e78787109e36240d688b08f9316ac06c91e90f0a1e7e42a85e885fb0c8c28f811b0a6e12c425a852918d20bf42c985d918ca07c41578bf705860aec62b8031008e31ac62c81c10d16073c00f82210466023c6338725186e1c44127890116550bf628f811b064631a429b84b3096214a47c98bf703e20abc63282c30576315c7c685bd18d6316461b85a70442093c3068c670e4a1c444c58207172e2e5417e8c5c8ed307b44814339801a0842191c51f0236184c48482af05860aec1918a0d075632e466b8c59199e31d40e0810b005207b42e783391876021c123804123ca1e7c4778768867300a43098909199e12c425784b5011e310489081c305f6007c459803b00861f3447d88050efa039c5bf806506723322277ca9304e229a2191c2bb05860abc28f811b0c26242414e85390a6e0c8c89089130f9213bc1d08c7889df08841d08c3f19ce13bc0f6917b12051f2665c8cd718b2333c6628c3b0f9231d2489c613096612c42ef85a7121f071487c47c982160b3c0f689030f920a22484c4b30962174c2de85a689df331462e84ef187d2416633843718c123f62d58622919f10c4467451f8756147c15782bb1971230e1708bfe8a3f0eac28f458d896612c484c451f8b1a0c0c17d82bb18b20bcc15d8029042e022c461851f0759230e66284b30962335446181c51f960e5a461ccd5198a085c0c68f4519b916362c682bb18b1163610b808b0052230c0858029042e022c14e828b0b1a080428fc51f0f6123ee15d8c0291871f3428fc7870a3d0b2663a82c9190d175e29483bd0a6a113c2578c1111fa2fda242cf6901410eb612191368237241408d83ad057648121d6c11b0062241409f8c8d0a6a12cc25784b50a52326c1d68c99183a227c65088fb0576314c89284b9193a113c21b8b47176207b41518c6f19220b6c14c43ad895e3d9408d840320ee241429a8529089a08e415d8f808237241409f8c8d17f60aec08d815b075a326c24281f10472307464e80e70bae3dec64c45d7886e230a1d6c90505762fec09f8c8d0a6a12bc29485bd0dc6480c6508b331ef644e40058c1d047232642278c53193a10dc25c8b47176207ac1518c6f19220b6c1d6411b920a0aec5fd813f191a14d425785290bae16f4371920319422ccc7bd91390042307410982391932113c62980e7193a10dc25c8a2d1a6e2ec4403811b0f12029a2ebc90517f604fc6468c9b03e230742428213047232742d585d719320fc48e78437100a218c42b85870bd9175e29a84af0a5241dc7b284990899121664d890505762fec27384dd1f02326420a83f10bae12148958ca11212314a2ebcc99183a04fc64685350a52327422782250bad24265fd890505763e0464c83f1027e32340f884af09722d02482c13f191a0eac649433b885241da19cc3eb1ec904fe19c82350a7214dc25984b5027e0abc14d8299064b0b64192413f867208dc64e82351926307409f8bfb0a6e14d4257852919220cec16082c318a6328439281850e2221c464c90771eca0394226849b12c90cee19c82351926324419d85370a720c9c11b8c9d183a14d42948f7b1932113c21b8bab0a52)) (q (ReplayFast.packedGroup 6 0xd6c55183ab0b9706ac52044b1866a14b43a490190ea21d24381819705a20cd437f829706461bdc1ae85370ae62a8c4838ba90a2e449c59c87dd03aa09c472187350d390cd60cb835b066a27740da8a18866b065c1ad81b924b10c261b4836f174d0b4629691c30a7e336417a84d2859f01042e7824710a1065e19a83430dee1c0c1ae86ff0a5a470c167819705a2134c18482f5052e3f4455981ab14850c26269870305ea0e52168c703148a06ac5604197859e14b48e1833506861bdc381835d0a7e14dc2b98cd9032e2aa456087510372278482485170e6e29748939037150d065e38186ff0a7e336414b82cf032e0cd41a186f706ba0b443a881b9037617ac1848fd12092277a184c53f19b21c0438185370ae61cdc76a8285150a277c4ab851702963f1c89382111a590b4638186ff0a7e336414b82cf0a5a470c19a83430dee0d743808ab31fa20a1439d8ed3152212c472881e117fe0be40a68192859f0cd437b870306ba0c240c482cf05a10c2638181b50a5a470c0d082cf16310b460d6853f19b214b48e183430e0614dc2b981b503622eec51189151362412428b814b0e6e1cec0c9912716762e4c13881d51c8603ec6ca925304fe496a167c52d2386065c19a83430dee1c0c1ae86ff0a7e0b3c66c8297035a06d41688fd120922872168c52d238606b40d881b50e061bfc29f8cd9052e0d0c38085370ae61cdc39d85cb06123b4c76a87e707622c9c75185ef05a212c450981a3132a494c39ac27f0d6d17be50e8b8d0a2e12c457e45cb8e761c0c37f853f19b20a5c29691c3050a40a450e890d0a2e052c7e392531e46044c1d4cff502cd0b3e29691c3066a1bdc381835d09a606d417a83430dfe1c0c14b8b15072a3f420cbc53f0a5a065c1678cd90b950dae09089ea859f0bd40cbc365032e0da416786f70e060d7419a83430dfe0a5c7e8852d23860ea2167c6f70e060d7419a83430dfe0a5c1b281971fa20dac29f852d23860b3a1d4ca85141e06bc5c642cfa092290c0da8b14832f14b48e18335068617bc39a87c10f921c0c37f829706ca1bdc1ae853f0a5a06540cb90cd09ea052c86f86df0f9a0b3c1d487a88f9b0ea476a47c986d61c0c3e48a448f830dac38187c1148a0d6c3e4c1b516311f062f783650a7e14b40ca814b23861c0c3e08abf179206bc51047c186de0cd438186ef075223ac508473586ca14fc27281950e691ea63a28765a0fe398a39ac703160517be1b583650e062aa458983ab035a286a1d5c53f20910dae381836a866b0eac19a85ee8e4f00d490145ef8dee14b48e1851e8bd71cec39a8ee28baf094c12d8e5e8b97470c269451f836a0684591433587561c0c37b853f066a147c0ca814b035a289228fc6f70e0614b439b81b5035a2f3480c8a24866b0eac0da83ab0e061bfc29f8cd9052e1bdc19d835d0a5a0cd41428bc30b961cdc0ca814b0a3d172e80c851f835a287a19ac53f19b21bdc29681ad066a2f0c50f814b20321cdc0ca43358e021bdc38186ef0a5a0d9c19a8ecd0fce1cdc39d8b271da60b442588ba120322852258c26104aa37fc9048e7887571c0c37b833b06ba1bfc29f852d15860eac14b8ab506ce0a1476687371daa147c52884b1076206e42bc81bb1d4627b4767896501f62c1228fc6f70a5a06ac258d1c315d50eae296896f23861bdc8c58a50874335440f78eac86770cb48c2432386920ccc54c42c9896a2d6215dc3730383408c83c4183919e234468140618646070403082bb0a3e046c0c1808304660eac2578cd119aa333c30085cd0b5617ac429884905e2188c19d8cc88307139c27482130442060c7ab8c59199e170c2e58cc90052073c2f280311126300c61d80e70bdd060e110822519a102866338d0f097233e2030c2bb0a520b2429a88b1089e07040308cd118b2332421b817f14c101860308529059222c40e08537014224144678185096212bc5328437077e340c2068a5e814314a416485351162113c0e0818314c1018629482c90a6a22c422781c1064601840508bf7181230440c2843714c1028629482c91162070429b80e7014224144678185074212c667c8cf50cee1c8c67f870f14d10e8645888cf095e10dc6818a65129e0efc2538a5e8143088429482c90a6a22c422781c1064629840c28c6918ce028463085b305e1028601180e710b6218c7b687870736028462880870bb234c461b406199a2300c62c8cd51992089407380230b6610dc178885f10c63d6c3bd87870ff602840538005023a0182164c5bd0382147c08d8535096612c4294860d0466488c2fd866d01063d5c0e782210892003431f8f5f06a6300c6648ccd07de10c459e41c18646147c08d84e709d2070416481eb0bae1c9c2e582330bca063458582fd182e2fdc0c286df07423052393c7650656175c16481ed037a0c8c15782c30e4e31946848cbf1a1606142e8868b0f911c9e29485351162113c29b832b0e4a1c9c6338cc11a1e33e40c288710e1a1b9c6894727837a1ea46348c6118ae31ac2e88601076a16cc178868b0e4d1ea60c287a91a2e33f4124843715151ea60de87110b62238c56c843719f632f42e886010d161ea23b2c2c903da06f419182bb18b2334466a8ccf055e0b0c30085d1116232e466b8cc90d1616c425c83b5106a20143fd45d7844208942eb82bb19a1175e11082130592) (ReplayFast.packedGroup 6 0x390c13f820b181d1c060d681b51402284c50e8a2302d628dc37983ab050609c40ea83d10eae1b243ee8fdf09c213943758fc716e6313429f8701032608445ff85e5181e09fc3158680981f06b40da8a2320360d7c0fc8e3896e73f7c32883a31e6e304c5b9870b1c9a303c7304b7396e609fc32e835f1cb92dce5b98e4b0c560d7a609ce631c9e303e13f835e8aaf22642ab88a2981b06b451b4c0b8eae1b2483784d29813048c925448d8eb2145c3648573029633cc9179019217a1234294852f09ee064c1fe82f71227244c4824c019fc241ea5fdc33106922f322c0c3410645133e29c819285530a1479482a90fa21344267858097f314bc0c94bf785ea2c525fac0fd089524ee0d8893a942f0cc41a08a168d231d64348493b834224ea5f6c1f91c392f761df8dce8c7b18f48084bd587e62bca512c33106922892063c34106922eda062c0c5018e007a22ec70908ba281a5e5c0b124a92eee7dc8ae697630f8432b4a7f935e195a457c6c514fd1b3e295853b0e4118c624588af0b8a18c22f5c5eb0d9d2ebe105907a975714b429d8448974f1d748434b979f8a3f025cac4a10a4609fc843910b02112e3e0cb8c4c96ff0d4c8014925894224925becf7b0a452dd6237801c924b18d43ae8fe50d12405c20f892495ab1d5c179891a892301e424848d991b22b548e28bdc95ab06d456a48d987b606c456a42cb859623625b5c09306350bb617582ed0ecd0b2e7b382ca91b3438c46c90b323512416288890486770d0c19d432386462a941988bae96c73684715821f1c392d666ec8eff043e3a2a597c0c3092a041413f8b2e968f2bb43a68aea96773e9438f4b2f99c60402595c6550a7b030c24a846b08da14f48eb4b138a5e0c9a0b2c1651ccd2bf63178635221a2bc401b903b212915c65ff915b01fd05ee00e89370ae2030c0bd438987e22bca0e9c1d307121c7a0cec19d14cd2bce01f85cf219128b675a81811c4d28a6744824f1bf5289e37e8326926f0eec49b4a219ce6370410d8eac943f085c1108e849437286c74582211b75286e10b82151bb1119e1dc83bb08ce007250ac2911ac527fe1dc83bb003a12544ff84669423138492f49ff9882185c23446a58d4a169a0d7c2c324e5069e0d781a7147527f661c80fe9397153444d49af8d0a174c34446a58ac21be43528720926f0ee449b801c935726ac0f681eb1a5526ae68f81f11b5923a66908da703de3702318c53b0c623f12472c8e5135626bc10b88e8935f26ac74382211b7126ae1118225043236c24bdc2471c7124be497813c92e343cc59981cd0d0243942c985950cad24de24a8468925f3f147fc4141802a002c0a0492d84124804494c0910325132e2b084ca924f003487b49258be63e92293c5270a621c72491cd871f25248601a8f530b2e07420cfc97b14b2067c57947418d921d0248fd0490a5e406248dc6c9032e1d0248cc53b0e7611ba149c2930d25245e058904a922b452c8a748f787aa1322248c51509210ac631c8523094208ec7b282b111ed244e9078b6a921b1bc41838faf1fa524267e68900920f0dcc8f049058296059a389c5b311621c4c31248e393fa06dc4714903836a06ec4a849018a261b243ab903891f709c41d948ef995e221c59748e393fa06e40d2897091a3010c23180f91125233e15c90b2916316cc01583c09127023c065487f8a260be415f86ec8e8f1d1c333874090e32b5c428c1b913c915fe0ae80628adf181412a81fe827f13dc29480fb0afe03dc29a8d85109210442248851027e30ac5f88c31185210bc449413f9b0a13dc42480f701f6104442885350a52112413f857f208e21c43a4818d0ade15e40c18bd1027e33e41f78c10827f06343a484b30a52087c09f8c410cfe1cfc5f0874d17be21bc3578d1c8adf14a407d857f01ee14e429a84af1a06089c10f8ccd027e0b1c4408c41011e059c38e846723a215bc2694871830614a42bf80d310e219e44588cf5181634041f8887e916322c46048cf707e621fa458c893181a0fb443f489387de21fe5e881b5158d21c60c18cff182e3414689802b11720fbc4038bd10f121dfc0dc81b500c6001404f485181f614d4294844904fe15fc07b86730cba19bc39f85c3039e00d40b3887110fe214467f8c1718da10c41f7815d144d21fe67a81c918c634040ae817f07e2278a428c87f181233dc630857907e6214243fc43110fe0fbc1f68c0c90ff2f443a78bd490e330ac5f88c29186a30641f7857910a30574515484984fe3d5a41ac69f0d251fee01191688f9b472c60747c98a1213da3e0c55f20791ea617a91868e6f437c09e4735875628022f7cd6f1ae21c2c6b543039dc60c0c76a45eb8dfe1c047e590d48b730a141d544b1801641b2181c3031d150eae1bd81d51fe50d6e31c844c851f003414742d18a120b4435886ec866b2ac41428abe85a316ec2dc89fe832f1bdc0cb82d1154a0d6c0da8bb685a314fc19a83ab05a21cdc82442d1832e0b44296833520322e240da8a8287570d6c0cb85eb0613172c55142d1866a0b44381819706461bdc1ae84b106b60eac18485eb836a068458843098a7e41240a58703061217ac380853f0e6e064c34e9209242e078469643ab86b61bdc381835d032e0c8c1688309096217ac19a87010a7e2a8c2e5814b07561cdc0c9920917fe34b21d5c335032e))) (q (q (ReplayFast.packedGroup 6 0x31c49591c50ec648bc80c90b908e2124c17a852f2092064c1b280a905ee06c415489c1134e26e44e3812324350aa62a882a9069a267c4d0899d13360f7420d83071fce1162154c9a9138626ec4e4869b11360f7420d9160818f050c0cf82a9085a06d42c080c717de2f345db816b0dea0bd45a58bc3050a0eac5d040c78fca2e2417a80c68fcb2c3c5d1442d85ee050a154cf990286067c1548af6868b1b140be433184f609d459b42a982ea050c0cf9007165a485c0f0836505520d140da82f70662031c5db8be71742048c324924b17ae070603c8f94818f031c1a68a0f167209c40e04331969a2ee45f78bc517460754091869b04e20cc413f8e4d1e463852198c0c706c60cc21a2c1b517c20bdc5ef834d17650aa60a1900706ca05d490b81e1033e06d417b8b7d018e0d8c8b383310382048c1a68b4b17862e840ea82a883832edc5d4874d03810cc65a68bb9178a2e8c0ea81230553166470b4187978a2d340ea8ba28287061c2878fa3030e067c0d682a91002471449581b110e623244a48941127e250c23886f10286192449e42a9a38a2be20c3c19f0fca0d140da8b770ad606b43ae8a2306621bd41548a09030e1abc50c812307a210b42fe8a330c6e09fc8c1442d87a212dc09e8a2f1456423c1df8e291c660d641d8827f1c45061e3668a2f14460cc40b5875d0aa212dc256903b140228ac1e88a1304e20bcc09e8a19024628cc676863704fe208c4168e2510621e64216818694130be40d68b7714460db44d18a01141228745118a13072e07e40ea92770ada38ea5b9c4e509ea1bb2154c1ad14460cc43ae84b70552055c179813d1432048c1e88fc7172a284c104835917da2822154c3310aa228745b986950d5e0aa450c4b738eba405c29d8fe507a128ce1ac9272945b17f42898878868b1f940d681b51f320be445f875d096e1abc4d18b7f06a6282451790ad0e3e0d1404d862715e240ec515913d17b91f960cf8b730fca2ddc0d681b5146e2864511836d06991f965b9819f0fca06b40da8a2c8e5f1cbc88886410a7a28ca5c4c37706da2e4a5bbc1ad16ed1f9616681ad07a206d46068a23147222fc3a6816b0d8a284c1cb87e52066070c80d4b7396e606b40da8f9914392dde0da8a3896e72dcc0cf81ad036a28e451b82d514312dce0cf82f3035a06d45098a39143a28dc1bb83490e9a0c1c44887f9076606d40d6827114012cb606189cc96532ca40be4b0f85ea2f3c5dc85750a2e0e5c5e282852092433429c8295224e2ddc5a6496f85ea26b24b6c33106822eb2226c96f0793112c22683c920c925ae4b682d512d52be60d8894a95ef2bdc4e8c1b1036a274257bc1b1036a274c17b89a505aa26b24bac1a112e92bd624f844a945b0bcc50e434d8e9a0d242a8869b1f620d32507cb8d05aa0bdc5c44885910a0c1a4fdc37706e6283a4fccfa9097d27de1aa90ba931f0f7423988151f4125be31d912892d33cd4731482587ba11cc41247478daa0e4c4b787469253083400681ce8d3b010c449455794363ad2246cdfd1fba39c21f4c3911e750c462958618833f155c18882f7032e1b240cf915310e5067e18888b7096e155c188848d05ee065c36487570d3a0bd48cd82fb116a31341d185830c82246c49584c50a2e1a2425181b307d20c3c0cf85c72272227c4948123034234444b48e1b1c4a20bc7114929836206844b5419f833e048c0d08af915ee492c57a43e98622155c34e8757096e123417b8197189a0bd41d188b5098a171c89c889f07d2048c1a08e2f076238821f4c19f07d223a451683af02fe388234ec583003a33c443943e984e209ec4c743118aae0bdc0cb8c4d0eae246c17a8655003a194428b86c9062227d437686951f9a16041f486b704fe15440d881b50d3a26c415489ac8b1b3cdc890892887d30d7459686550ca2065c2b989f70b1a454c27b90b31ef6227c005841307d127de35b823b1e6e003485949f585ea007428b87570d9215cc2fe86e310b21f742598691884e0a52188c55705ee1d5c28b86c90d221bb483783110d6e09fc78743118aae0bdc3ab86c920de065c62686550a2e1a4437690b3113e30e4188915302063c3a188c7570d92155c17b8197189a195400e85170d221bb47e6891b0ca2193425b83110d6d25a6138827b12d10c4683785730b8e47741884691832e31343ab891b0caa00742fc86e30cb2198c3ee830d063208ec0e6431186223c3a213c0150292424a188c01d16fa15945b5823b06223eac213800d03a1155e2ab81a1142e06b40cb8c4d0c8224ac2c189f70d2227d24fbca1705f127d640089f513ee27ec60489f8942f285c35986a30d92160c00e916f0a5a309a50bc50f0eae160c00e82af0fb9155e0d887570aae246c50b839309a528961988341161d285e2ab8c0b035a285c0cb8c4d0caa00745128fcd032e313432a86411202467c0da8a19146628ac6048a2e944b15445128695036a286450e82a9144528961ae84b7027a06d450c8e2d18190aa609182a88aaf134c6058ad50aae0d1451289a30f7128960d68a2495ab0e4c56a45579816155c35d91ed20fa1abc87789a3120243e450687b9035a06d45098a1d144628045198a2f22ce28ac0fc81d508e638dc380c6691c79155e60587570aae06b41e881b51426287450081d504e21c0435986a3057e1b947e582d7189a) (ReplayFast.packedGroup 6 0x6dc4ea47e58352069449c47dd81d637623ebcf6907591f560ab892c8fa70f6c3e8c6f105790d2e7cc84d283430d2c0d047bb8c3a37ca3dcc27f23251ede4458b2710b91ed674591211e011e7683380bf00fd1e663248477016233ba3c6c3f31d55183e3078a7e8eeb3e4c08147659e021d9470647359aa23aac1f78ea88e5f00740618936824f354406a8dfc805b00b40934705a2063ffa198c331132a09d4138897c8d8f09fc8cb46b1822a2412348d055131a2412325cbf92031169623a85a486ff1d5c1bf433b8ba2192a194c6f506510c8e19d83228c5716ac64745b983de47da15bc2b71241146e21b88b085271c1414944d18d8e20d2223c23724b510b601388b88697142c1a54423891e108a210c6510c9a195400e85a6879f41f4326865123da00747d2437d85f623ca0b6c37d02d90dee1bd894487531b2c3c6437f88ce36521a0c7570fb90ca61bf89c4857b13f441342918c92282c0be41b585223e7a0d8c6491795068624c81a1088d06b67cf816a834310843ce83c7093204bc7b8418788360f3a0b5c14b1f8e0ea2087c3b907762dd2063c0c70362043c3b191c5027f43b41ed410f834206d406382bd021e2c845fb81b503422c2417b8b11068204fc592818716321bd40b585b915f5061e0da81a105ee2c441a0813f164a23b40bd8b2316122fdc1a0834915f505ee3568b310ac21d747c386fd15fa1c7209fc8ed0a2e1b243ab8609085a246c3768afb16120bd41ca8b91248609c458a830d2059043e0da81b1035a04fc087817b132a061c4d8896f0dea05ac0d881b505ee26941a085b912f9061e0da81b102f62654451810f030e27443ae834c830f3e644d682f7134a0d041a4897c82f7043c394814b1f8e440c17a8187072e412486681990a5e14fc05f817b003d061e0a58fc722060bdc0ba8b2d242e007400f89cd200e052c881812f1e9a3e7c07b8319061a481a087c2f7095e15d428b81b50362043c4e988a30d92244456a8b8f09a210b432a86510d21043e17b84af029615d428b81b522060bd48938187021e0ca4795842d8eae18243ee4329872e24d43b541878296440c7e381b502ea403480389cd242e2e8c49a8bb9169a061c00f8271068204bc7a68f9f01ee146a09fc3db085a0bdc5e08bb516920d045cf836f04e207541948beb06922fa409f8bc9072e0a1493b905a827f2fac5a48b9f03aa052c28b8b2d139a2f940548649027e09a446c87bb0f6e106c3ba8b2708be135c42e434986de1d34442432997822d245cf81d5176a0d04498851712221d5c5c78bc905ae1954326865106520a147d291fd06ba394215ec1b5035a031c26983d1146a22fc2848a130c560d2451b86ad1662443446085610eba00dc15e834d1f0e40548198afd125e0e5c3668472869306d40d684d3142618ac51c83490e9a1bc41bb83d10e5e22443fc88fb140118ae28488bf12222b543ab80cf1446287451b8bfb02d61bcc30487dd05061cd2304c7570d9211cc35a86a11f962e3a2c0c36d07f115461cb9032821f0bdc28b829723fa043c4bb859700f246d447b40cfa01e033a28fc76321d9146e1868e4289e31ab428486c920fa1d4c8ef86590dd913463648757171e2404239926a8983007424a846688e7142435885f90dd90d6e250835a879f11cc82b434b82660f3a153c34b17b61d345f440cf854e033a25fc655189911a63658af10e0e414a22cc5dd09ed10b617a8a3487f3192450591108757192428d91cc869b2cc43568561095e15d40ba86fd0e3a182457e434b97b62faa194c5170ca21b244fa86ec819f1d4c37b86c90aea12bc28485610d5a2cc488680cf0e421bb444382bd07f2052c15442ab88d20072154c1971f2e0be2153cb310d5a158c3a986f70c7a40ac3904229893646fa0cfc4fb08e620220a1c5631fc5031e06382a9085a11640a181a10a2e3e8c17a91c5036225ac4b9414388b210b415480c7033e068417a8143229a06d45128b1116322c540b586f5050a0eac8b2414385ea45340a185510a3e06d47878b11162a048c1a082290d2a0aac3e887d50fb220ac25f84d110ba4592114c3410dfa1d744fb90170f722c7c13b8229163a17f481d84f1069908a604d81230dfa33b4414882d0f6a1f5c3cc8229054e0d2c0fb828302d20e74194434d80f2129c35e414385ea06d458881430699116617b82a8885b067c06384590342067c063842c88b347140d88974885b06d459243c98d961b1c31542a9818e06b426991c51275050e1b983791629031e0cf8143018e06c43ae900505ee11641e482a905ea06d481489ad134a25b44d88123204a1f9c3e982a685530f2417b875d0296145c2ba82f5072e41240cc852f0a7214fc519875d05510f2617b875d200a052c28b83c905ea06d43ae8575132a26b44d2897d085a048c1a081d50c6e47bc926835513ee14a44df91271c2e39742608da9086e395a216c28112e2331a1e4c2f70eba052c28b8575139a10b44b880f70b32059a09fc01d0dfa1d742ba85630c6a128480b869f0db61b8c5d3867f027e01342ee83c888b30bdc3ae90050296145c2ba81b513a61f945d18bb91f32273437e8123169a2f145ff81d5085a1ee422c8be1013616646ce44598ac63472154c63704fe0aa438e442d8eba18dc8f789f704fe14a4154c6db0dc6460c27b804d0d01031e0a1814b033e)) (q (ReplayFast.packedGroup 6 0x376477f85c10fa91a4675a8dd91dfe1a4477988b9086a2572348c6d71ae23ad46ec8eff222e3bac41886908daf376477f8eb5044a008c07387e512ba254477984370dae08ec77583eb08023be42d581f115e61de4731848f1c1a012c44945bf804e16bc2df90c722690b9e17384f6927f090411e87dd8fba38323bcc02310561de42df48a38cea3bca3cfc08b0c0638bc31180291ec51626745808b0cb63c042e683ad0f3e1eb2219ceb51bb23bcc07785890426155c5858ef90d0e10cc62080871c19162621880ef005624dc05385890b5e1e0477c8f59244607fc745483187d624fc2d9851b044a228c402893711e203644318ef3011638344188e8a92d7170c11b8b06928b146c40288630c5619a478048ff810e23fa4a1c51b100a218c2d988f1191e022c0438f011d1638341168c40926f00ac0778431212e029a47fc0db086523c60158b57078120c620688d11df218ac78045f58cb63c022dac3eb1ae2039c4518eff0b8600ac1de8ef3082610c405387850f023d6c7ac83c10b1216d478181ff1d161834119863f0bea23c43538d8083ff022c67481ff1cc6090441848a38056089421b851b1eba029a43dc3bd0cde104a426c0e90862446a418cf8d1c19209e07c807c8ecb00ac4a087650f0a1e047ad8f59104e3be42d783ed0781209e32c92231e021ed6745808b07591dbe1d68f008ecb03bc4a080a68d233bfc2d98eb5044a00ac027857709561a4470680d91b121e243b982f11e0219843298ef91f2624da348c03111fd1706779802301ce08942d98437014e1e143c48f5b0ee611941788ef90cc23c02243c1f101ce1dbc745860d07e216bc89a88570efa47e470682331f0510ce1f684310b5e446a215c5ab086e2d52117c0e9086a08bc4d9827f16de2cf45cc821f1d16114473181ef03aa3be45df82f3166508be1f787d48113022c04386911d15013e2e08ad7045e013c6ec88a3011201bc49f8a671dfe250c75a84a71de610c477591011df21a1c0f68e631eae3dec7cd8a0d04663f52044c8a31bb2170456b822f01a6013c4a184a70206022453e87b50aad022677984351dfe3ad46b8802319b6337c109863715222bac04482331d16090c3b2823d1e020e3c7a38e62811310cc215843507d62384229884d090e2bb441086f1104e1e0c43d809d011220c24a1c8a3045e129c6ec85c115ae08bc779843110923baa451cdd9114608bc2e08ad712823bcc07c8e0d01fa3ad436b8a910cb6093c7804941886a10c477f92611dd5228e2e08a911ae22b3466e8ce114ce017c4f582f50a2e26f455947b5811e43622e0c22f095216121f4c15d1c5d0bae3068a1a845f37641178eb505d603ac4b142eb87d21ed44ae82eb1fd2128c2ac8ef31bb224fc2188eff0b823baa175cdd905d61ed66ec822f01d63ad21f4c3e91bb11ea64ad83bf07b50fa66b8822f1d6a039c4ae82eb1fd2128c2ac8ef3086241dc77542eb92ba013c36b87a90926196c4518f0107d20baa36bceff086e1f5234ec0d71c1908be117828085db03b44ae42eb92a6257c3248966845f1a7456b896315220bb43da8dd919ba338449f8eff0cea19741178ef31e023a2c696843104b2456c7c98eeb1dc60bac20386d6927f10d421b8ef3125f100c77547b58d3a2b5c4b1804f05f62b3423f8dd91de619d449f42ed85da376234ed0b90f6a013c17d8dd90d3a24bc33a89408d3b1ed4040804f1282124c451869d1399250691780808f6b42e46b888f3128219d443a87b49283376402782fb127f08b4497ce8b1dfe084c04592271ece1ec47758787086e2de2479c95d14c2017456347a990ea1ea477947e5886a1f92415c08701aa02723f2c0e912b91f7664f8e628fab3d9c77547b59de637643d4c435086220aa348d1191c190bb60728d70809f1ea402791c505d916364ed81f913b10bb685c90ed0b1a1f741768eb48b1b25744ad83db077e3bac3489055131a2d6c49c42ed8b1a264c4828ee3217243b43da828105da02046b887d51272256c02f894e8fab06dc4f1805d13ad0bb685c8cdd19c2144491784930cd20bb41168d2c8f6b1f945b686911dd5163642e8ee3116e0e5a027c7a9127e013c54880c315be02fc56087d51d6a0da4771858d07260b845768e630c921ed22c6c7651d164824890892e809f24fc3d48e0d0faa3ad466e8a910496090412782471dc63a2c7808e630b1a177c27284f502ae013a3eacac104fe29f454881f91d161f54479493f91e624f617a83d092773db47b749378f7e398a476c05911d91ed611e87b49263195448c873e925f166c78081e90492398a490cab7158a0dcc554485d90ba2a1c1b38a84920b24141b4837715892416543836d152923de9098ef890bb0da41b78aa88fcf06dc4ae47e593b606dc4a9464b8296192a3d4c7e70f5221748e287e490bb0bd442e47a98fce1ea442e47e7949e21748e282f50fcd22e60778dd8914722e445148f395662a4453381d51cc60e8c5ff8b351e02383412d8e8a91db016c5a148bf928e017451548b9819a383405bc0ad12be02dc4a940ad815a02bc54648a3947e292c4a680cd114522c65248a47077e2932451c0b11c19226e1df8ab8910f2b6c1df8ad08ecb08f412082430ec922167c8821090bb2c0c1ca8ee2906b0bd4556482d83522572415ceff22fe3baa413c553237520263f287e7929a) (ReplayFast.packedGroup 6 0x7fe0ed806903fe08be10990fa83ff0c747808687063a3bcc0ed80691d6a013c21492231d1618146ec81ff01de022c11787b0863b01a40ed85c3006217040ed831d0be90cee2e1803106750c760ed85c300d200c40278dd908863bac0158eb508520c74745833b8466073a18ec08b0fae02920edc31d03b61a22117c7870145076e77f831d1df216ac75a8069009e10a46ec82250752076c78085a11cc607b42e7822f1d16234470680d90f7d076e77f804f00d20c746ec83a91d6a089477c84290c021734315885b10c61dcc7b68f59106e1e1c3e283ad1cc607b412487691d2a0cec13e81db1c1a3a2c22980d30076224a1d6c031009e10a402382f100fa3834069808701450ea60348eb5106224ba18ec069009e16f4902831d0cc2112c125910a863b3c043428eff1d6a37640348b0b042600c40278429081a0bc4706808701b2028c3c48773113e323c2d88f0285e3010c413422f8c0608f485587a282530fac03e40699d6a01a409482131436084630685c3125104a60348d711d6a013c21481291de603d46ec8023014e1e143c0877b1eb208441178ef903e20fcc3b88779007e1f72117c069009e3ad46b881291bb2008c2148ef301ea029c3c08f590cb208466ec8eb51e021ed47808eb51ae23bcc07a8233170e383408191ad08aa261a094c04f0852110c7758dd9004e039c05387851eb611943368ef880d335c475a804f08523bfc6ec8023044a039c05387850f021e243c388550f423d6c7ac87730f8604a474580691de6112c01c8587045e084477c85ab03e244ea108cdd9044a008c027842901ce029c3c487730f021e143bd8f5902523a2c01c85c919ba33841088e63007e07ac03283eb1eca480c125d139244108462e483b70c26174c2d38039172247ac7bd81590da208447c286e1052508be77f8f01191e16c48f38f028253089430181ff11fa3be2034c429044a01a478080e719ba33843308ef903e211942c3827d1dd610f422081291cc647941228e0d063a3b8a094c1291c1a092c5068ee28253177c3098463224241fc1c7865680d3323c31585b30b623be47758f030072100485986b52105018e909846522ea44d2027c06300d225ac03480630b8600c40e7804f00d2018c11783eb08663bac83b84b71bb23ad477988b90062170c11991bd053a44e41578e2f1daa00a408583a90f5604a2117cdd9009e3bcc1178ef900d23d9c4a08eeb07da2b1a027c0690062018c2e181cf009e0fac03491171dd6018c6ec822f1df216bc75a821304661622027c06300d200c42e181cf00c601a46ec82331d16022c10991171dd600ac1178ef91d6a013c2bb865b1e02090c1d687b10f661e1c3f783a91e62034c22984aa845f3ad40348063161644041098eeb1bb208bc779843307d61d92175c1b913cd01a60318d7100d208dc6ec82eb1de610fc43d848685db0bcc87942eb80d219d403140699ae2018c0278eb51bb20fa4779843f080a3be420981f1076e41dc2838fb7082e0f8403482f105d60bb2034c43f07d6039c0118063009e0ea43c2877b00d110166b88dd907d2018c75a8405020611d42da8b87143516d61f48ef31d6a11d46b88dd9087e16d4243cf571dd511d66b88dd91d6a039c0118063042608cc1d48e8b0f02022c7ac83ad0cb23c02202cef3087e3ad40738063009e257444b843108ea3bac4af90770072101421186590bf6449484686a90a560b047d9443f9ece3bac21883ef158d0fa61f484a71ae23ad46ec80e707d208bc77c80630b8617a44a8865b14363c0430684870c7e3bac83b8f81058210fa2f4c0e70046018c109823307523a2c3c0808b1eb2196c3b743e99ae23ad46ec80631ece3bac1178ef90cb6121c78043a9842608cc04e808b1d150bc62e186a50c7d0bb653b847514f1091e3be8068845f19b4031c04f0aee3bfc6ec82f11de610d4031822f048e01e44384247845e018c77f8dd905e23bcc21a82471ece2b1c77583ed1df209fc585422f9dfe37641788ef3086a0bb2031ceff1bb20bc477982471ae21f9411780631092104a031cd71045e0fac1788ef31bb23bfc21a8247009e018c7758f7b05ee2142031c5bd01d2008c21a85b3128621342168213000a201c0e7877f006a0fa4031422f9dfe37641788ef3045e091a178c2471bb23bfc17880fd0cf63be42d58031222e3bac21b895d07520fac28d8945100a087c42b8e8b08a2398c2e785e8875301f4021869c85e3091c6ec8eff1ae2008c1d480d301f6383404382f11df210ac77585c920ee3d5c7bd9139096e084c14e8e2f105605743c2878f02551a462008f66875337646b88023048e3bfc1d48e0d01aa22544ae84371dd63d5c7bd8213045a0b04157882b1d1638bc76a8781021646821d4cd71048e19a478082f11df20ea40f78e631186114402581e11dc63a2c16d825906060c7c54345c18426073a1d4c04f0376253a178c67b048f376477f804f1d6a08941788ef3086a234c53b86850d1226bc11d86130b7a169c2e09101240a3bac2d9893708f22b4c1d486a305262a2c7c991211cc6091c70645c19bb23bfc75a82f11de610d434286911ae2040c64f8e6303d62982178c6911bb23bfc75a82250b8235c407c8e0d222e3bac01585b3106236243c287890f421dcc1788f010cc23be43b48e630b43168417a83a28b8311c43488eb5094e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95472a41598a0e0b142b9859f22da1b540ac891909c23e122cfc1e703c61b4c4984507858a15cc889874509c6449a12fc25f04b238e2237c46f0b3e12aa24ec3bf054d118e2188ee8875b45cc21a842f1b9d02ee7c685d91f2638246b5803d08aa038405d431d9cb234f40708df88103020472f8e3904b637e2040c0810bae095470540819d1209846fd40638102018c75785071d5a1a24251849d063a22d47b3889f1d5236f46a8843707e22b1a18ec0630102141c34484a3093a013c1d684931ece3aa42878ead1d5e36f418e84370c262b1c32b83f108c64052215ca6908562a4a283c08110160eb2215c1d515690206031804f075a174c2f48dbd063a02042e480391ef610848f3868a81031a240318ead075a19443268655003a2cec3648eaf1d52141c3858487093237f42158d510062020428b8b708d2706e44f6469194ce1d4453445e9875a193402785f90bd20c722e9c0631d5e0eb402786a307aa1c7c35785d31d5a1a24354869321663dec3688dbd00623aa43968dfc8ba71c7c35785d30d221a4a396cd510857021c06a842a8e170eb432a801d0d92194432680631d5e3ab42d5909f090e0fac48085ed1bfa3f5c35b8039010e084c754843711e11b8658d8bd6824f049c6de46d782160022368cc9f11a2390c0f78d508d53299c3a78a6a8d4b2a443a78a948d4723843a788e6867342cc19c823a8d3b1abc8594693847649ca348c61316751a2e1578fde8d0b2bc47eb82af0d2518fe009800d00fd17ae7b387c11ec9161e21b8da88a0f226432a86c90c9a15cc2f5873b0126141c2c3460d855e46aa049c5c708e61bb426e80928b0f22642f5873b0caa19342b9842103a212cc00680930d42161a2f5c91b20d6243c2f545e98bd224a2049d1950aca024c5b588848c17460413a8271129d18064b2874d12cd17ee5488751152517d6741823d1cb117b68f389008bd3195400e85f90bd619447f086e30b0e46ac00c8205055e48522edca2f0ea228c22dfc5130b4200e42df45cd929625243a589468b7f144c90880310b4116d62ba92568b43479c80a4591923a24d43a689328b13176c32b45878caa0074328864d1fd61f342f54507855e0b0c8d54487819a41bc89044759eb62282120c2411bf608f46fc4241848225ea07ac0f501ce3742231c89f1aa110160188a54875b013c34286810b7a17cc1d6849d0916007420243ad809e018c7578eb10c021a1434086911d5216f437191391d6638846de870b0759114e38f82c3086510fe51f80ad12a510ce7bd856320e21c8a202d23f172e0f52053c96317162592051c0a30006029a0b6c14702d9100681f911c80cb008c03243e989c2138c2f2909a87c3018461043d5968e1d443a78aee878b0f145f0874d17bd0f163a8874f17c50eb621b802b09720f121d4ce611cae12e470b433b9a4635ac21b8d6486070c0c69180d91a5d0c7611d88e503190c0e06f80e71b2d0b4e03e80810a2e2d4a13ec1f103d6396a121c4e10dd907fe0ff88ed00b61d2c5a241ff94021d2c50141db99ae332425c8c58837b28a412182411c1504de74282431ded02261f583d480d30fc42df40638762013e03480630cba01a402784291dfe04dc77c85ab1bb202246b881db089617247ab8b7b2272084c3cf8e8a811306f4027806900c63bfc09b8ef91bb210a401181ef1cc6327c2288a0d1c1a3a2c771821f01123da489f41bd809e01a40318eff026e3be42d58429037a35c430f80311cc6173c334844b0b923d5c5bd82131d16180c6ae86231c1a217c07b804310aa01f41f585ec837b3bfc09b8ef91bb216ac01181bd1cc6076c77980e917a9076e034866900c506f603480631dfe04dc77c8dd9193e0e8c2288e0d1d16023406a842b1dd60bcc7bd413780c6198c03440a5845a184c49440898116087c0524063826e3be4034806312d635c411b8f571bb23bac90980890b5e2134451413780c619bc03440639e0201a40278eff026e018c0ed82131dfe18042148b0b19c62c1c2288f571df216a42e38e631dd6173478181bd076a166415781ff1c5d018e09b82131e023bfc03181db9d16087c6ec40639ae23bfc034804f0852114473181db1df216ac0f78f5700c5076e034804f1eae19ec22540639ae2018c77541379e023bfc034804f085204dc77c862b10b6217c7ac8f5b03b635c413e8e6305a63a2c2b7808b1bb10b4e5bd822d0b8e17247818eeb1a6e1664717427d806233746708451008e3a2c7c78e0d01ee34c488f807d22b6053c28a8d8683b73c0402784290c56218c3c3885f1eb6215442d8f6d00d2337467084651dd6076c73181ef0b721cb48998ef31a5a097c706843d088208b4771831b2401076e034804f085211447458dd90116008c05241379dfe3c04034804f085216f46ec81db1ae248145bd8e8b01164514731856f0f621e1c05280a3005200ac0698e2f1dd63c8c88584090abe04dc04041db80d23764780804f0852008c0ed85bd0c0211441168e63039e2ccc7ab81bd0ba200d47758e2f076a16cc16182af1e0607fe76a8d370d1616420edce8b011602943c08f591f1e0b4c7068f8d1a5901a603481db0062170c2e08eb5063a3bcc1d48ef903fe076c034804f08523764077833b1d1624fc04580a30f021e1c7ac87c30c1609f40f68e63008e3e6c50682db06050ea60ff865903b5) (ReplayFast.packedGroup 6 0x19b42f990f308ce402c7e286848023005c00885c30d9219bc33a846707d2111c3764011802e25ac11b85c30cde073c7ab90f30cea004420981950da61a8c2cf876903920fc477641958b86189c3578af1055e1bb427085e520163f14268419187c232920acc1af04fa34f2070c9950ea2265a06dc2430bc902ee0638962809f17f403e4017802e013a052c59b0b463002031c1bd0919013675483f11d59005e031804d08a2005a040c031008e1014916807c802f005c743804d01763bd4070827f0102177c30f8c9f074619a40f28d6b1dde002c1f980db0d9a02945b8408181c209fc00b804d1d0e02ec6688cd31df619fc0c88d6b010234c45ff81591d0e013418e825911863b7a0c8c047080a00c41c4807c81c3005c0268e8701763bd47ab81910bbe187c33481e51ad63bbc00583f3039e072c85680e0832306340268f570dc2005c74380bb1dea3bec33f828101fa129c07d8d6b1c120fc412d80c7151102ee331867b1df63bbc61182130175025e063895c802f005c02680970bbe079400583a3193e09fc0c8837e802f013404b85df03ca005c005861f031a3d5c61181cf0eca097c370859507e2074c070c669075a112c209876e814f44745b84097812e013413f818d1eae308c3b291950dc219fc07e84a701f6097c1f8879f0f561dbc21b870a812f025c14080a7009a02046988bff01c205662df82f503fe1d1c78740e1809a0a04053809701022ffc5c2819120ea055c4618194810319fc026810f01c21de483d86c9171e14ec29f81c3012a05645b885ed014a020425540e18cfe014c026871f2286479c229800b007207942f186e508de14d44e74097809a161c1408213014e01346b48d23012e34c45ff859301c244e4699817f1e1e25841ea40e1809a0a0410980a71ad2348c04b8d3117fe35140458c031ada301438f8f231a663c3c014817f02ae1dc46c380a50675025e6b686d10d161ecc18e825d0ee617ec04b862a81b7104c07083ad089626ca053c04d0bb2029c7c980da814f01347c6810f0b7a176433d8d1501c2002c05392030e3e16dc7e283110d4d036e0268f8d0d1619ec06d825c87133e4c8ad814f0816361a1bfc77911763c3a181c6e50e3d029e91f80c7014d049e181812683a71c7c35381d285a73a0c6e68dd084bf348c10f8d4484bb031c4a940e181c2374406a8e0481c303a40708d96809b0134031c0c700c501160228048848309043cd4257806242ca0e2c6dd0dd605841ff82d2835f0e840f681eb1ad1044e0898ff480cb00fc032404d809a013a0c8c69d0e3d04760e681cb0b2a3dda052c5090a263d92049c52d16bd02062969070809b0134040811d045a0a0411685330e0627fc7ab85730d921b54921906b0c26029432a8092823b02043bc409b8a5e4212040c04d0e3e08b40d7404d809a06440d1404d809a09fc7ab9195031a1b8406981910136226436492430eca16bc3d580810cd20e241d68b0719c611cc17b88d90bb621c42cc811d16c502061bf80fb0101026e8ca827f031a0f541e2809b075a36a433d80fd0b990646026827f0f3d013602681910347031c34841918e3e0f3c3bd404d84ae0134018804300fa17b4219404d809a10cc0c886630cd21934328889d04ba3dec7eb87c2832310cc12b82810346097c787819106fe19ec0e28cb707a1068e0d19243038910ce026877884bb112c3a2404d8e3e227c38f85c704ae097433186690d5e3dec0e8841300160034008804d019641843298b3a84bb1c7c2e3831d04ae175c06386af08663dec0e8800b001a032c12e867f08c6123c479425d8cf617f41d688f284af0a04352825d0f6a1f04040873b04ae1cf43e2c573006217b416947c38cd222742e4860d1ef51f062b980310346490c36485ed16e2137416947b58d4a1de212ec21304ba1eae06385fa838b2e3c15781c505860fa41a046a58502084c38f831d113e097218ec71f079e1a9212ec0810cc619a4703825d1cba36a471c831d1a7a39642d580230116180c21a8f6084bb07bc12e46a5818e1a923d1c4ab0cfd1e7e0d7871e8f1f0bdc26946bd8a261af47db8bb08f0b031c548478185ee0f423bdc0c70d51013e063804e8ef3031c1ea45d79a8a175c6b647719ec618aa06dcd671a46036c69746d18da235b23b2cef51d0a087c6e9472d8ed23b9c1f98d6484af095c39647458eca167a1c4c3891dca3b9c6e78e571aca167c3a2438988261d9435186550ee23bb40e48e591ba216bc01183888ee31da459f47658826118c3b2876f97a21d445e947658ed21d94776476987da0fbc6b44765839207bc72c474580462f522bcc57912f91cee08d8c3b04a631d2351c6a30ea21d345a6425d9a5e094c6a2425784ae37e41288dfa84af097412b8e388e5b380472a82531cfd1c2e6eb8db104b6365a2d0c1e303c2164c00581ce8b0f00c47c98047223a1682231c59f0b9a161c72e43ad875a3bbc2318dd48dc33ba46e7821f1d0117362cf833b03de3bd421b8dd28a87145c17c41ff8b9a150c0ff86a284171cfc8ea820a8dab1cac5d746d396361b843a68bd88da335147c78d2e8b9b1b442e6805f163626da368c05d00b22c6c45f46a396961d3c5a7468b9a8a35b412d8d2e8bd3457c5d0874f1749175e12a8d3c8ba712bc3e4459f9dce35940f78e5684bf167c12f8e5f04a23a222cfce7f1dc2)) (q (ReplayFast.packedGroup 6 0x3160a58f9f0a9603121dcc9d906a227821d8c0c715d50e3e2508b60841743e449684f504150afe0538f0e8483029c269413787a2029e06391c51f720afc053876306ba0e3c920813704ba25344ab850f0b06033405b894f05ae182c0ea88b71bed04de3b1892b014e0afc1ae9241026e06a40538583003a0afc1ae87632482065c5258a3f0a1e246c83d847701620c34320834121821a5430488170be242e412043ad835229021d1c1b713b90e264f183bf13d10afe3b180a70b0a0afc36491c30a5a198439f437f931e203a053c0c7014d0b165f8806117f90aae0908e328483097c4e582aa814f471405341a39f320bcc1ae40a79f72029a0b6c4fb01e9029e1208601014e05b416289ef15de068c2a98763245e11c42498ae308360e22162c2410e9a090430080a702da27b41628763245e192c80c84a3092602a42ac82f7159e2b84573819f00a6244a120c0a702da090449c896706fe23244af437f92ca1bc43b185850946090c1bf8277027e0f7425684fb21220bd44ab437f84861d8c48f836507f20972120c8c902da0dfc2a980a7048227bc57184770836068c1c4c92b0ec648bc3259019094602a42ac8ad105ee415c5748aa7102e221c27d869b20bd09060b6837f014e1d8c195824110020e8c0d48a4714820e248768a4c8713154c1c443a38352301a120c37f014e143c3b18585094643b4120835d1f320e8c325814b16d10e8e4ee89e905aa277a172ca9b15960b5455542418ec643b40b680a706fe0cac2c28241094611c4378855306a20bdc17989e1124222ac45489e713c627a44ef8fad08360f7427d83bf0d8a3eec445889120e61a6434b87bd0ff2191c32183f505ca20ca120c76306c60bdc12089d886ff029c0b68aef13da23241628763123e0d9417a8ab50d8a0dfa053c0a7036e1802120c09904f2090433a8dc4848302643dd40a7814e1d8c1958241036e43b44aa87d312c909060b683a3036e09f43b190ed07b613f425690b91192090c179895f12ae0f7412043a98de21bd456143a386a20bcc0db898912ca24344ab416d9f7224ac3b1816d21da23620b6c92b02da0e861d18ad882db24ac1d08ad9096e0ea4495816c87530cac49583a115b22b6c3e88a9c87471d3456d43a192560e8417b89e4874324ac3f34389877e13ec34d8fa909750dfe549879915c10de60638ae08677031c528431d86be3d9429142bf857e22d2031c54f00c50c4637a830a85db0c1c137902285cf06dc4f642e584f60eca162c1a914a10aae0638a4c84fb031c4ac4277818e253212fc0c7148d090e063895a848315ac26d40e38dea160206ec0e301ba2d42071c0f101c603ac68d41d3818e0de41b98a42835f031c17a8808834706a4529416d95b6279454e88d905aa20d209bc82d149103d62a6852081c315ac3629069060d029e0db896680c7154c46c404f8a9e27e2026c379147d005e0638808802300440268017046e03d2026c01100c6013469885e10096013a026c01100c6327c5ff80a7002e004403180e102da012c68a8bff1a62327c2f486a30b7e1b4c46182f31a863dec09b804c82db00440318bff002e0bcc31b90f2826f07c409b415982b20f12093c72d035d03861198b86814f0b84283404f9a2a013a031c01100c6029c0d1801680c7005c03180a7046e0a02031c12703a6005c053816d01c203bc03141d3802e197400883a3014e0bd40e988bb11c5074e00b865b0cb2181c0b686bd0da60ec46a8878d1d5905b600b8637014e0a0400b801103a634540f285df02d9074e00581d283ff031c49041e785ca0b9a0d1c40500620bdc892416d8d0e029c00880170c6a18dc8798f5705e61abc0f386cf08dd056624e86d2821f1b1437a816c814f029c13f810e814f029c087c011002e03d617685a0814f005c00880a7021e03d41e480ff008e013a053c011002e177c32e865b0ee900460d18011002e170c21084b30c0e196c44e8feb014e090c3e240a7802e004432e865902b2196c05382430346227432a86070b863fac120848704ba15e40ff4241802e170c008865d0cb2056432d80a70486181c4bc8241046624a2121c2430346005c008865b113a170c01881d123ce1832121c0170022196c108c65d021107fe2fa8eaa839f00c408441af9dda359c1f88ee48347005c0088659034606bc31b859103fe010c0e741ff8c6e07fa0d7c01721f6005c008865d0cb206ba0d1c017002219740d186370466090a0d1c0170b862c1c0d18011002e07fe32c865d02b21a8a0d1c0170b862c1c00b80110cb619740e9800d024e040c7bc824104b906561dc83bb0555004600880ef002d03d6336810481df08cc10840e9801e0a52053c0a701d23aac07a8d6681d303a40778d50814f36f407a8d22809f00c40534011834600c400b85c300221b2402784c1247e0fa45b8404f8d920b143e24011834600c40ca8011002e090c021804f01f21a1c2fe920505ee01fa027c0430b2200c402781cf8062170c0e7911d07922dc20d1c195002207fc0ac81a2848709042f441ff832a004400b85c30cda17f42f9846718021a8c36991390dc61bac0ff8639078a3d9c39a84c9054e12741d481eb1ac907fe351818d1eae09dc39a4195802e065401881d38b8618dc0e74195832a41f400881af8ef605660d781591c8506f60a58f0e832b005c2e186270c6e) (ReplayFast.packedGroup 6 0x748184607803a20721a0c01d0681180600e92428afb00742be45fb803a48fa1e6c01d079917d600e8fc48bdb00747eb45e5803a21ba2f1c01d1fe9178600e8fa48263007409845db803a21622ecc01d0e0d175e00e8f408b4f00742d3401f803a007a060c01d0942157c25780c08bab3bb41138de482733b1c75682271b81044e00e8163022500de09c813d006e18ca2e6c0c71491172e0dc89d68b6f031c20cc0a7229228ea1f3ccad1a8231520c7c3e70832063c79645ab818e2b322d1c3f104c9168606389dc8b3f029c7ec459d8d921b341cb45918e3e0ca631b808282d30ca40b489f283f307e41978e8a866f1b1419b458d837227722c3c0c71481161600e90a48b03031c5414579818e172a2b5d0f3076d147628e8a82897f0cbc25f455781663b8a25fd239216d0fd60638aa280d712fc2ab401d803a2324035872f07e915a627f90e68aa3268c041453387da35da25fca1b2362371223dc197097d01ae0638897119a06ec03543b791ca08ee11d808286a70ebc059418d894e462207ac47d2085020e063808314fa471423d408381060edc07a847b037215a459740f594f211e453a85fd08f606e44ec82f702ee219a041c1b901ea262c2a88a810ad229bc4ec81ab147a40345398359065a29b40a5818d0a2e43ac3a98a710106119c81b40f58aa22a042b48a6f13b215cc23d88c7031a1c241b181ab147a052c8068a6d14e6220c299876b072629c436480f5010607541a945518aa206e42b4c2f713b11546536855115fe29c22a8ca6f0e5211ec0d58a3d136a0bb4041454f8a92427223dc54f119229b423d926f13b111ee53c847b12a206a451e447b92a211ec2a7c90314f911ee0c68a07130a0fac23d83dd19e62a041bb86f1122d14ce0638a7a8a630fec20384f68a43031c56f4507818e2b5a280c0c715a513f60638ab9065a2a6a270cf990535136e0638a5689b3089c76442298abe08a221fc55f24c502b621f80ad0162292a268c5370a6217547e244cf818e2a9a261c0c712ad0e1e06389de866f0e1c3cc42bd8de60cdc15e40e981d22d72260c0b31df112ee0598ed4896f1c3c6c6449d9486075451f444d858246a20b0c1e31722449c2c986cb23ba1bb2086c68f021901ee0f181e10b3a005414c404982c2012403d41a78e860e1c3f09078828f051c3db8fbc833b06744f88a3a833b448c0d3819c878f08947554229878e130c114849b0d421132246c05303e5121e0488a1488df145c1e786c923da0d5c3764469a496311c412443384fe10ca1a4c34902d5119e2ba8bff099e449a231cf231ef600d487a4349829615d40b88f9f03260a5c061859d0d1e0d22229c6530c9e2cea21dc63704fe12840498924886717f48c14427892a4022212c6c5070e1cca210c1d5070e39121a6c34d1f8100b6151802c832b0654212438f84fe0e3a205c0d307a11016063890480d307c403443ff8b5644d2114c51304510fd60638f4e86270244189436381220d8a1acc09106b10d76048835c87631be42684381812232ca1bec4e908d10d5e2f989f486a70a741be434d990618c21a4c4b5084d0cf60f78af2856309fc15842fd85fa43ca188c21f06790bb61a18348859f10ec1a6426d935623a2132c1ef0ff5082e21b8712841307b4167401180223ad2059c7490021024617b80c7014e02444f58209018e029c04880b304da2b5c035907d23da082c484864115be2b9440c8acc84130bdc05384d305ee02cc053809106ae031c53e835315821e140fc826f15da0db419589eb14ce0bcc1f483970e8607543ed87df1fde131c176820904c909b6053878104da02ca176c38106210aee27c850113d1082e059835706a6082a136c6af0eba2c02105d02b1661024617b80a709a606e41e880b3018e0d4c4f083570b1a276c4ec80a70d5e0bcc4ef875d13ae0754105907d0122240443490ef1e6a278c4f2826d1e5e1c02105c0c713be276c4f089d913de0e5c3a7856d1fe108260b4924881231bdc2ba8f55041624b410480910e3215a2059c0b3014e0ec417b80c70d2602ce05980a705da0aec1af43e9818e2aca15dc0b305da0bcc06380a706560f54559878514ce09c415d43e18c721b1c3dc84a10f390ee60638a52876f06ac51e42ed85ee0bb21a8c0c703562912176c24105ee0ee417b83b706a2031c3a5832b03723e644ec89db13f60bb44ef43b785ee0edc06383c9837227821dbc2f7014e134c1db83b98166031c08f43b7814e0f4438d874b05f602cc05382f3018e06e44ef88ad1f5a223c42183b913c6154413f83b68773152488381b9018e442423e89e710e2030c3dc43b7894e325a1afc0c715d90c760638a4e855b14bc7fd4145818e2bba08fc1b913dd045e06381ab14a502ce08b80b3018e029c56082f7181502ce08b80c7014e0bdc4f584d9018e029c08b82f713d60bec1af821311be23743ab86c905e62a441568ab315ca051427e8a67076e2b340db805f12c62cac18e8adf01662b5a08bc2f704820bdc08b891106bd045e05383d10426031c08b80c70d260bcc06381b913b60da43a885490d920cac3ab8b2b13ce0edc4eb89e304e2409c884411783720ee207ac4af0a123e1205ac75721f21b52059c19f0f2a03d405a80b3023e045c50243b78bfa21fa156c6b50a1240bc15683b6878b1ad41ddc5090dd90ede26483b70681))) (q (q (ReplayFast.packedGroup 6 0x70604882f88223024418a811105290696053877883430244053904109a506561288838821f06ac053810f07d2031c0d282f513d5043e0d58195034205ec06380a706562bb40878ac106aa0f545758a67028e1e12097c12f003d065604880a7230e455c0e080a7035606240d0918722ae1d5c05380c703e60d7428b8091032e1d0483d8785141a299c0ea80a70f0a031c53382710122065c3a0830d159a1b240ca827f0daa2b940d98507077e391a0f9c2cd06aa0e5435d41a1835606843848362834306841b182cd031207cc1ca839d061a181c053918683e7031c05386bb15d906860d08189059a1ca41ce86c506e2031c05391870f0a09bc28b875d03e632a465591270842299a0f9c0a70f0a09bc0638a67070a07543ef87a703ea07cc2f38053045106860538189059a0cac394839d034a1b141b88ba1146e09bc0d08b4b070a07543ef87d90f4e1fc40fa81f311f6179c02987490453145c5c1859921121bb20d0c51717420b346548cab224e10845a5417b814e02440bd83f4832b18241a0417b8122031c2c3817b154a1d442a4835d1222133c37881a1153a065454d84ff08fa15a4483883b152e20547fe80a9030e2a7c061870e832b161c04880c702f60624552875104d2142425785750bfa08a454f90af091e21e421183df00660f2c31b841f037616d40ca80bd12a908a604880c703422a740bd8aa50b0e0d7448884cf0de21d442d286490b010686063809102f62a94053858706ba244426781890ea209a40ba83630c720f3417781a104520f42177c091018e2a7c2c3818902f62a943a882690abe0d740ba857510ee0df43788509095e15241958a9b09fe442423c883d120e21f454b876d02ae0e3434a876705de0bd4870417b8b0e06240488473201e133c3a7817b04d111ce3ae80910b0e06242f184cf0e9e09a435685090ac20d6419490150e3a14fc2fa84730372168436689f28bc70244063875308de16322c3c1ab0b0d09a62c38269018e02442f186c785ea16322f1c091018e178c26786c701221632363c35d01221d4c23745e38122031c54b8a9906ce2a842a284f906561ca437a81b91f5a241c0dd89dd112211c44aa89f302961fe47e381710bc6487408442698b0e031c04886c70de60d5454b8aa50e36133c0dc8373060e2774446814b0376131c66389550152030c2c08a9f14b21474324827104d11c6e06380910722401c2c6470f83762552379c0c701220cac1b18a97201e133c36281b906e627740dd8955165a29642c08a9f165242da363cf990b0f02442c34697818e2a621a7c0c7069d18d60638ac08c5344e40b3455b818e2bac1998ac08a63031c387444986da0dcc2248ac082d7145c0b544499ffa0fa2222c60d0325054e0da8153072d0d6e2e49138839f073c1ad86f2883f18dc2e9435b86b61a2c0e784a108960f864b5810086b7128408281cf839e0d6c22286290c72170c2b1855b0a5a030c25081cd0d9e0244084866f0cba19cc34b435b889202f405f85230072007c3898f7a839f15d40e7800f096a05c40a882110c6a09fc1ad8523083e3dec2e48091076e482409683e10d8e0df42984635839e003c108844989421a2c22542118b86170431c41cf818602f405f84a1003e112401c80310e36107c291844b0c6a1a440488211039e19bc3398fc90d2f1cd434b873e8e6b104c3bc80c70e6a2b3c5648ad115120d1c3248f008e6b031c6c888f7068e0de457786491525073e25080bf017a073c00f411f823e2bb2399c1b913c51cbe4ed81b90f091cb62ba88f50893112400f471b8a7614b4224c03908911c6600f871385820abc7cf470f868e0cbc561470b8b5e0fc419e47079b9636941518df48e0b389c75282a31d951c0e0d585cc8e031734053841d8356141a060c55f092a10748cc80c08ad71d3c57442138426219219cc2130ad5020e19c80828c8f191c04142298452020a1adc35b010510ce2198082816b084c05a43e187c2020a21dc43b01050e3e1c78082823b084c08e4177842605da379c7b901051b1e36380828dd727dc04146e584263de2370c213125118f631e80828dab2df4041438b84260e2a158c2b1010515b6109856c85fb084c17e459984261662163c213058d1b4e1098b868a47148c04146d184262202367c213160d1af61098b328d6f084c35b46b5a46e020a30ac2130c291a9e10992008c2f084c30b46a58426308a350c21316151a768a180828d33084c6204697842643c2349c21319c51a4610990f28d1f084c7c1468b84263d5a342c2131e8518b63168082847308e40414237846e020a0e1c1c3010508d611a808286ab0d5404142338466020a118c231010508b61168082840f081c04141cd842607320e5c21303950a06109828084ff09fc04146398c72020a106c213041918ee31d8082838f071c041436384260d8a1acc21306b1081610280828b8b029c356910d0b8a23ba33fc4770f32135448b4663a1ae007a32dcac1050a2aca1b5c36b154519564ab828512b1194e063894e89a302cc77f401d803a1342323c01d216108a600e8228835b00740d64349803a0d22229c01d08a510ee00e843a818b007406245b5803a16d2321c01d0e09068600e81a082f700740bd416b803a05aa304c01d0c110df600e837c8c6f00745784633803a47ea318c01d201518ae00e91f28c1b) (ReplayFast.packedGroup 6 0x60c3868cb10cfa344a188c311086e33f43888cc8862330843888c328453146400b809104160fac0508229012a14dc294801701221c9428c81db01420fac10582290e222b64030818307ce03f42518780845302440ed8cfd186600ac28d85b3086e018418883e7045a046a105c5370a521c94063822903b602841058227186508a625788d915ce18741a38cd08417076c0508227012b306425c8c28802f15b4349856d0062139c26e9205081e005c11880950236227c1e783eb04160bec053823902f612cc78782290a7e153c417854a812b14e429a84b500de03e404a801e802f15b444f856d0062449428e83cf0a5215b40188537096a0edc392801700e2007c10284c48af331ac619818519ad005e2b692050a72139c26e840f006213ac00b819301f2447a2b6c4dd09ce17f420a44c5896a12cc14d84c4841708e40bd84b3096a0d7414d87090a7e152c2a786030415153e60c8c330546307a2a5cc671a1e0a8c660453f99fa31841518cbc8a3b147425244c584e60c8c26244a589ba139c208867b0829005e00b84a509a5147601884e709ba481420784e909ba19f45b845198a320f3c29a8529089e146427584830a96449228cc2f70905131662c8cd7054632e2241c5390a6e14d42758529092e0f44269849b1f8e064c05f872c8903031c4f4434b814e0d2c1ac43cf806a47fa1c9cdb70726374a0c7c18f158e120c4ae418f890211f44ad401b8c2e15b400d8685031d0f2e1f983ef1bc5019e1f88465004e019a1d6c5b9218e2e021d5cde704363a6a1d1c3a31b6e089c74e43a3843a086c6f54393842a37021c6c6e5001a47221b7c01109b237121a6ca2d0bfa123c2898fb7006623041a691a286131d3c1d54273818e09cc18480c706de25541b38273148213148c64367818e2a9c1b38aa301c20dbe063827307590d9e2bc8273818e0d9c3b18aa30b1a0e4c063838d152e0dbc55386c506ce1d8c5518273165a2a0c54f91cd039e2a721c9c0c707260e8c4ee4393818e0d9c3b1839287470dbc1c6827313e614bc0b8851708c605aa1b7c75706cf031c1d18aa30b1a0f2c06383a3154609cc1c68a9702f6145c52c846f165e2a9c54f86c506ce400c54191cd15390d9e0638aa707960dbc1c68a9702f61a5c4f9836706522e121e5c0c704e60e8c5518aa50372277452c851706de0e342ba817b150614740b082711cc6161c72743a3a38a09ca1b7c273018e0f2c8e28aa284e7031c4aa83a307962a8c09f8aa71506160c54f80b112562a7423b838d152e0dbc5c786412182207c800827314b10f2e3a4817b018e15dc3a8874f01662a945538911079e0f2c2c843a3818e255428c80c715060e3454b892b153a0e8c55383370b410e8e3b180c712562a741c68a9715060dbc13a83a30b062a7c23b853f06460e4479d8ebb0cd23c3229fc76302f622dc75a43a3818e1d8480283a28a3306ec551439383722a8a1c6c0c7071a2a9c3ab8196871b0e34063839315461d8c48f82aa8727031c363438d818e146454d880115460e342c08a9e871b031c1b28393071a146454d88011546153c55386970dea2a0c32485a522222a7444887f90376255436a853f14b114660638393154e0e3434b8a8306ca146409f859f0b43232454f459f818e2a9c37a80e322222a74446881b036241444aa4519818e0e4c553838d0d2e1bd454183651546153c2c08a9f08af1924888888d111e206c42184570a3244222c0c0c7165e1c3a2a7c0c70e921d3c0cb8aa6897f3e7c00f40db8d96036a1b3c367097d140e3a5854e815b034c05644ad8bee16fa16fc0270e15043616f810c88df1bdc3aa8741079e0d0483d86c90dda196438f830d01220b6423782f885cb031c172437f835222c20b6c89b157d039e1df880f1046212c4e540df88ee0efc0b680e701be0dfc79e42ab900204fc07080c71256232415589e513c6279c23f8fb907ba27b437889db06eb0ddc48b413f8ec642e43b190ed0e9a031c09f8fb9159d04fe394892b027e3ee41ba42ab836e038209fc74d018e2eec070874d0ec6031c0db8fb913da232457081a90676192c054819f00ba29a206ac8291026208c40a83bf0a9a45dc06a818681c3031c8e280e10e9a3ee44b240e1a38a21cc2518243018e24ac4ae8763014e04fc49c80e112ca171489e858107b61abc1df8955027a0aaa070d1c510e6128c12180c7027e24e4281849312be0f74378851f07b612b447580e112aa0bcc4ab413fa38a031c3b182f705ea25544ab8fb912ca0b5409f4587868e09fa2c0c50f014e167c38f90150df218c22aac6751d8105b60cf80d902d9150e2968b128a7f0cbc85b44ef818e2b22270c0c7159d133e7bd8691089512de2f784cf096e364a267c70d0e22363a1d0c0430b090a4e2f6829286eb031c1d0404d818e0dd40268a9488e7031c277437586ea0ddc1dc44619bce088c6df4423818e2a2a210cbf117e6150210ccdbb043237ca1fad00d18710f36304890087970cfc1978696870b118430843718d32041218ac35d0e2e1aac3718315047202441b88689057e12544fe81d086fb07bc0f68d5286e3029c190c27f1e1d0c56048825685df150c376407b85d201ea03fc3eb00fd0a561f6802b0b5e10c4190426987da16bc49b4251818e182a114c091114a4334270829883eb0b6c03d41f38aaa15020cbc1971f2d)) (q (ReplayFast.packedGroup 6 0xa3e147843f124d0b1e1b88682858b1ce41ce42b59a92087c693404f8eba0d7402781a08547260c56641a38372047c4ed89e7115e0e1a027c0c702f6013c087875d05ea290c19d87490eae294c0e9830711221fe491d841904e20a6a027c04f014e1e143ae8aeb06ba05ec17a83e903460e4457682ed0451068e3ae8113a00e0d72027c75d06ba013c0d181750296485c7e390070c860c3408941a38eba1d5c092404f8346145c3ae836306ba02440bd832b0e920a8c8068b2d200e0d9418686d5035a04540278a65151e2ac457382ed15d1013e27c82b5076611cc5b2869b009e17c456d88c515c50ad63f887f31f8617c45b28ab5152605141a283788547403409241a38eba068a14dc0c7147d08ae11587f50765072607280ed0391077601f877703b9061606981848433048410c413383720e1a097c133025d028606380a0852705440a5873682bb4334269402d82ba00b2111cf9906b108660dc8ae48397031c087849c819b08641128221042e3bfc74f817b0da23c940e58035056a03320e5c22504423bfc04881ca843308646f982231bb21b440bd809103960b1c15a870684ef03844b342338b9a06ac3af85068453031c533420b8c26191c31b845883b711541308b9c83673a346a383f11d1d06be65489cf1c8904960dd812483371d5c91a41859e1e06141e841958e461bf430a419185ee09ca0c2c14b0307145c17b85990d26059a0a1c33f04e504ae289812a818b06ec062412b8dda42a42f6412592ca03144b3411b930203144bf40cd9dba0a8c71a40b79cfa387c1518ea0814302844b340ada1120bba04cc1b9023501961f8885310ae1ffc3be846501320192030c2c300c1025e1a1832d178d018e50b875910024714031819719e60be2031c063142e1d6448d81af0729018e09280ad00c624ac2c187590d92143c0538911238a09dc06680b710020f6c0d982431c060efc04b4125879a04aa05bc0c7016d02b606380ad00c6143c23780dfa38a2592056c6c9015a1cac328864d068609cc14985ed0bb622d2056c063238a0ccc4ac406380c602b41a18a1704e502b603180c70d9220043ac850f125604ac0d980d30b06037c48880ad019a04941d78e0e81bf018c063857d06460bdc1734063818e1b2440087590a1e24ac09581b30b06029c031857d159e0de456c8ae71b3e153406f8142824b15f46cf4063818e1b2440087590a1e24ac09581b301a6160c0538063122202b4066837f1c05018e400812b1256018c09280c70d921d6428781b30b06029c55e8abf15722aec06f83bf028722dc754412590020ccc063892b0b061d64364850f014e04ac03181b3116e049413a81b703523aa44588cf307122792095c92b0eb21b242ac82d10c1223ba092cb6d15162a345448a8f01be3aa208dc0c7127103162bb872907a20bd417b8367018e255c04f830711221fe41b9860b2475028605080c7018a06e449c40c58236028406381ab04ee03147cc8956818b031c0628965013e0cac183837311221fe430583b2818b028408d81ab04ee3e64063895706e61b1408d83550dfa027c05081ab04ee05d4195825d04de0ecc3f887f71f86210c398817d0c82257c0a1895d0ad2090c0ba9007160a0c3416380c4823709f405d817b0656027c06384c30caa3eb41bd825c8177029c49e40a1814e02ea04fc0e1018e1d3c4b140958aa6149202cc6130d01015e0148783018e027a00bc4af000e3d9429c8535096613ac294805700b2113c00b817b046a2e0c915838102ee1af42ca80950142049410f811b20ba0c3c347853f033610dc380412582f614e429b8535096612d427384e909d614a426e8c290a9e10846168313061a0a6416d811b184a065460d40a1895e001c7b284b3096a33e42a58c110142341c14c82db07e232040f78b40812b05dc0bd84b3096a0a6c107854b0a9e087c08d401780ae016425784b500c2469c00b40618a6e14a42e391dd0dbe1c8a00bc5350a5212bc0038f6500ae016422785390a6e12cc25a801704160b2414c822d06490166348823680af024416082af0586005c11b80ef0236031c2e185c1004214e425780071eca14dc0df81f7064e016466481db184232e462c82fd076a2b2c532808b0216015c02f812480b312bc10d8c29183230cc60f84b900b1005e2948539095e001c7b285370a6a113c392820b045a046c193801700c20c441e78cd70af2330c1808aba80c312bc66882291982028402cc301157d005e06384af000e3d945738d9f1586076c1808cbc800f001c7bd82f7095e001c2419076800f005c16080170586005c048851907d6139c26e8183082a104404a83e7058a1294003866d0465001e2528191053a12bc030802318aa32b445081851006201c26287910f122afc465812b065e001c8f4805914c91296619806119690f9e0c184a4846712bc29485370e4a30c41e780c715cd025600b8183012a12941f3409584d602520c1c017030625ac063823307ce025604a8061186508ce4b58191095e08cc55f832f06660ca457342338a7202442e180310a6e0abc2e08233064d131617d8cb518aa32b445087fd0f8e22cc1578ca2832302440c8409587ce018404a4183818e060a1e7c4af06221c440ed88d8845330c4668818518cd060e00b8519012214dc2948725095e08a446c8ae7062230c46688d0f00c2) (ReplayFast.packedGroup 6 0x34c16f83ef1dea056477741ad802a009c0128ee906b638aa0c1c01501a6060c77a82df067a3ba42d68f7b05863bf20d0c01510ea13420c1c0150dce47142684159802a12a433b84d080d301a477d40d1830603440ac41839256073c250878f099d034600a81cf1256148c0c180d11dea442c2af8195a432134a068c015039e060c13f8eaf076e148c250892b01a6179c34180d11c121efc30f8e5c81a3010c04780d109a612442f54183802a09fc7578dd509423bbc49584d101a635ac853802302f6060c77a868307e6327c72e826503ba091416682c51dbd060e00a817b0cbe3e3477d8e5d049224ec1cd417b802a07ac0f88e5d1f1a3bd20acc6d50942133a0a0c0c700c609da09bc015018e0cbc77581f916d9048600a86e90605030617a83e8817700541a940b7802a1c7c2b240ad802a1af41db85bd0be6180417982af014e0e5c0ff8db2814f00542eb831f02ea0e72048c0911d3e089c6dd4091843608746f9402f805e02ea027c1ef075900de4208568803b1834663401984aa0e0a00ac0150482013c0488019032e024400a82f8803300640488015015a142400e835d16621ab401b8ce5002a04dc0488015015a142400e835d16621ab401b8019219a158414984b1009e12bc2ba80c30b3a21b200ec0191f3202dc0278019015a0b3c1b18239014e1de400e80c7002a0f4408f88710186068c5758adf15222acc21982a2816f013c00c80ad059e0d8c0ba8015014e064c27a83d104fe013c04880ff240a227c1dd401d815a006400e836306ba030405b401d90ee157c28484af0aea024402782cf16621ab41ac82930c7a1bec2fa801d083e361c2ee80da818309fc11c8175095e15d4027855f09420304307838e816f029c00a83d0815b029c05680150032031c3bc814102b206e400a80a707a2005404882f9016e031c111817b0242024402780a7047210ec2198ad7159a11a45978ade82b3031c4f5874f13dd05062b58ae4815b005405381410122031c09e804f015a06e40e08a9114ce02dc1388e26815b024400a82f9014e0244063801513d627a42a282bb027a02b20a0c091018e005409e80a7028227ac4f482bb0a8a024400a82f9015b05ec1958019018e00544eb80a713d60f440278f99069602dc20289db047223ec13887f71d76210c16c85670e0a11c437180ac828305ec053821880b301641db4123814e15740ca4113819a0dba088c2d30756089c10e8db48177142420040b7802a06841ac827f01750066120801585ea006400a80911efe003c85940ad84fe1a2200cc0150032145c04882571e46029c0de8166814303943294019815a0bec28b8091014206b400c80d3002a1b8c17a80b71ef6171c0e68b8316ce08c400581e1022616dc1ce826d0222048c0e58239009e029c0a085e9035e39a20a0cd3b047e07c473241238472013c0538779030504460e58110822700545b38b830db6013c08741119a7238fc0f88e36821f475407f915907e902de0488257002902b600c835c81433c8c00a4019802a3c8c28b80190122005435b8354803306b400a835906290056056836304720d7428b804f02f602440538f7b046a02dc186906b021e1a8c1ea9015022602842199195002a0064902872709920a9c0ac81231c4634d40f58e18803302b41ae804f016e0c3483580a701223dec1b18239022602848ca82f523720c5c08882350a2e006200ac04f05ea145c04881e9238e0054901925c8227034c056835d016e0c3405381131e1d043e05b810f01a602b41ae830d200e0afa087c0ad06ba013c05b830d20d6024417a836304623dec17d8239200e043c0a0401985de4974340868909da043400c838503e505066ef8f111e12050474941af828239bc6c78f21047a168a0c1cec91b8a3b0473b81418056022c9148437090902de0568363046208d4048835d05f6013c28b817b202a060c0a085bd0e4e480c2ec80b70e0e0084845808b0b4e17fc10087b10f0e06bc0d2c0c7013905060c180910a2e0d040568363046a3dec11c804f0d12069421f84a1091602840d78163051e050406580dc835f013c0bd870701d61c120d2c04f015a0d8c11a82390d021a2450882f501220bbc0c18517068205ec0d287070e0a06bc01881d10b2a03ac05084950b1106be056804f0a2e0bd4048834105de284484481a5809e0d8c11a82390d02024489c803502c6165490581a5014245642c441a5809e1a2405380d30956439406e4183815a145c1a081a4821f043c0e983b8815b013c056809105ea06bc17784f5030506be05680910d7902b628b846f05ea0d541cb804f015a08e4824852f0fd102b615f835501220bd405680e9076102b6048843b009e08e42198517035e02b40a08561059502b60d7806d009e083c17a8091015906be027827f0472083c3408689092a145c2379015035e3e1c32b41af86aa024428b846f009e0bd429789f30ac209fc11c820f0d1212540d78163124e034407f41af86aa024428b846f009e0bd44f98399162e40540f4827f0472083c34484950d020a5c293817b1c62195c048859503a216dc018837d035e07c469f420f86aa013c11c827f0a4e145c80a86dd0bca17e4294852b0a5a169c173816502121984107861885cf193c21342d185a235d478283f11e150b461688d7307e63c1a168c3ef0a650b261c98a1f1441)))) (q (q (q (ReplayFast.packedGroup 6 0x13c3ab832312221b8c36480631e1e2dc444f810e809f053c3ab86c900c61804376804f1222084c190404f829e11bc13987570d9218043768609032e15cc17c816102b6246c1b28b8f0cba19a4328847b04d6018c8fe8323043602cc098823d013a000404880c7076610ac32d83350fe621f402781bb073e022c0b2827c832f018c17a8196829f018c28b87570552134a0a4c9010ca219342f640339ac23b5c76c8dc71ca63b6c21b803280a30cbc196805081030bec1968397010104e60638a5a80d3053c0a4829880cf089411384a9002219dc09c84a71ece06940338507018e2b1c1f880d710e206ac31585cc80cf10a421a824121b601a40338000806700fc01942479d72354c1f88eb6848b36ac1138e6a832f065c2694241886e089c11281a4847f36641138e10824f03346e24015802a049a089c0150225016600a805880c30054030423d802a130211dc0150591044600a8110847300541a64235802a12da118c0150a8508ae00a88f6844700541584221802a17520fcc01503f1087600a83388273005409c421b802a12ea10cc0150aad020e00a808280230054008420f802a114a059c0150165082600a880c840700544b4406b802a01aa100c015047507d600a8a2683e7005490341f1802a0eda0f6c015170907ae00a88c083d3005434641e7802a400a0f2c0152279077600a8c7a83a7005434e41cd802a43720e5c0151f69072600a8dd2838b005473041c1802a1c820dec0151b9d06d600a8eea835f00546b241ad802a3a020d2c0151d51068600a871e833b00543914189802a38120c1c0151de105fe00a8f0082f700547534159802a38ba09dc0151a6504c600a8cdc823700547564107802a35ba07cc0151cb103b600a8d2281d7005472840d9802a36f206bc0151aa1034600a831e818b005474240a3802a3512050c0151bb1027600a8ef281230054731408b802a35c2043c0151d69020600a8ee280d3005403483c71ba101a6113846080cf3b141108de680af00540488b5880ab031c52e40518aa209ca023c861069d00ce0f780668057005437186e70e3d00a606380e114d5008e00a8da9043e38e2000c00100c600040118033018e09da000c01500023bec26880291dbe1ce4011803300563abc0238051132a2664062899680a309c408d8330808f00543ae84d0805700540008efb0cce1342014c01500023bec1d386671d5d008e00a802300523aba011c01500023bec33480151baa03b47774001802a008c7778dd501da0002011c01500463abc000802981d63752000c0010066194a011c02300a208b2011c0151d0e00540118d6b002a000401980a11ba9008e00a8001006600c41408dd500523824063802280530bc4063894f0376128c1144023802a022c7c780d70f621e1c04e80a3005610a488b8ee88003005401980290502008c704822d1d0e3e3c3d887871baa021c06b804700020692023c015005200cc0118e091baa035c140822d1d0e096c7c787b10f16021c05c818902823c3a014c015004638247578dd501b2093c019825c804700540148d6b004605ec7574023802a00a401980231f1a3974140822d1d0e095400a8dd5006619ec0e4825c804700540148d6b1baa008c0198ef503de39742288d311186011c74385931dbe3b4418f8e7b037e1814045913904b2264410188f91c56015436b87ac805300540198cd119a601a400a8dd500ae02040198281045a3a1c0458eef1cba15bc3d88787002a2ef4715802901da451a040c015006600c488f804300fa14546688cd31d5e0edc2c28149124639740f681c51de9015e00a8dd5006600c488f804300fa14546688cd3081a0ff477a80571d5e07b472e81e717fd015e00a803319a2334c140822d1d0e022c02b80699a6202045ff4057802a00cc140822d1d0e010c018807d08063ba41f58e5d0ade227c5de87ad1dfa11d4715405180660a02023c2af03e900ce00a80d10066011c6b580f91dd2014402b8eef07de34542098dd50862031c5634057802a03e477480471ad6034c25484a702b2134477a867d0cca0fc42d78eaf1df607c45a19135048e215a028c01501f23ba40238d6b0066012c7048051095205642688ef50cfa19940348eae80a300cc0258047020e00540238d6b01f23ba477783ef0066012c704805101a609ac13f80570e9219e43338ef508263bec2368455052a2e6c131822a80af00540238d6b01f23ba477783ef0066012c70480d309a206844858577027638ac6ea8431010e122402b882081f30054023803301a204c407c8ef50b7605fc68a8679001606841ec417f9f1a040a098c0d121b503e600a85e7006603e47048c9f10921a0a07cc0470152212408140478066011c07c827f03ca164c36740f9802a00cc7578571074e0b8476f4033802a034472e81831ad603e4774910102fe445c3418ef51d5e07b42e7803301a60edc7b38f7b0d1641dc03c806f0b163824890808f0b0a3d2409881b5033905fe00a80f910923ba207cc0151cba060c6b581ad1dea03e413f80f701fa37547048eef11fe05fc2cc8e2a81f3005477a81831ad63abc0d78e0901f237541db82c71dde031c13441af8b5e08220d6c01502b239740c18d6b01a2375400a92051dde10c437381a111b2005444f82c111b63bf20c1c01501a206b40c183eb035e3d9c77441af802a) (ReplayFast.packedGroup 6 0x36dc0e48081055e372418081fd1bda19a40798de482d70a040e481371b6e08dc6f581d12166165c2d48def0e2209cc79982a50542216c6ee8dc91eda3d6416d82cd05b236b40fd8dda82b71ebc3f581c9053a04f609e834e8293072417d83011b920adc4678da31bde0abc0a0c2a504e5049630181c900621ecc3b9812504ae07446f785a91af904960e48125027b1c441618dee824b0a743d787eb0f661dcc30181c90c4a0d3c2d883011bde0ae46e4409f87be0152040c141027a031c4b1812504ba04f406381eb07b602040f3895d0eba259c04f89630612257c11c805503ca063c3d488a71e2a1a5437581a104de1552040c13d018e259c04f827d06da1e04139875d01020f4209ec0e307a104ae2868054808f0a842d88711008e1882090c0c7149502962fe875712021b2428982d702921acc052812a819f031c4f24083818e2b8a034c01502220e8c1f683f3056a35fa030c6830d3207c202cc78f028500ce2899244800f12bc0038f64805702cc1154019803200ac7dc83d0805709fc19481f100321d740d086ab0d3e15440e9812100560be403080590d02020c35a820b05ba0b8c0e54019827a0ca42a8875d03421aac0678033003200ac7bd84ad231217d42f08059026e19a430c4033865215443ae82570341006602a851702b61d7419481a10d561544008827303da074c36d802b05ea3dec0e88061001e273c159801900d207d200cc0c70c1600a4202839705a2091c0198669026e19540d9805d1af635e46928d73003234fa034c45d0eba0ca435a852903421aac34f864703ce145c2a8801103a601a40e5839d029613dc10583e50f4501a67938068827b1d7419481a10d56154413f820f1e46074412b800f02d627f2034c06902cd04e603c8054826f0a04116413388260152075c0c71579033e295853b033902d624b8054813b08ac3388014813304cc1f44097816606d2028c0c700aa0144384891101d602643288029026e025c19980e30791025e3a8875700c6031c0718097019e217409e827108f202d4334809c826f00a43ab80630ab62a44059809703c604e455940998eae03ac488809900c6014438480c700aa258409b855b15222acc05980e313d600a40ea805f0122456c04541378eae004436480c700aa1d442a4813d08f2442409b883d06660d1c408822304fe17ec55d8681078a106c30d816d087104f606380e305d504de2a48751189a1bfc377819b06ca1d5c884883d108e21f43fc87150c360ecc13585db0d0103ae5958098819f031c39740b582f61ce40434099816a038c03180c70132258a05ac063018e06ec0db80e313d5014602880c700c62bac05d8063201e18d406390eb15662a4405a80cf15ca1d4c37b805501d61abc0e080291e6a158c0ea8ad703ca0efc73440eb818e2b94139813d06d60cb40ac40b5a1d61d4c031851702960bdc05d82730052119c196813880a3031c0dc81bb00a227b44b2900d0a2e052c17b82f515860d24215846704e60c8c0758ab480a306e480780c701c627843ab801105f615dc45e84f100a215440f280b3016a04da04bc2f30021015604b824300aa031c56881bb00c616aa04bc055018e2b4403185ab012e06ac0fc825e812f025c0638acf15720ccc02a8ad100c616ac0dc81ab13c6097c17b814b05ea145c014846704e62a24555834903aa03ae142897701d5025e02a80c715a2018c05d85ab0ea6025c12f900f21d62a2455581b913c60bdc27e802903aa080a04bc055018e2b4403191a480ab015404b8fb90b55025e0dc874f012e015439480c71572278c1b6875d05ee09cc040c2f50101025e02a8fb9043501560b4805504361d8c87682ab012e13820b4c13f0175025e17a82f705c90156063805504e62b3c55c821d13c6025c17a851f05c9025e0638ab9012e1ca42d581ab04be0bd40b48aaa843b031c15e821c80ab0bdc02a421d959606e428f85aa80ab0aac02a421b818e086c56785ab00aa09cc0088ad1151206ac12f8f9915560bb401440558b56031c02a421b818e16ac0f38ac700aa031c0088ad115120c2427781bb048606ac597825e841f12543ae827f0652083c80441f9818e06e480689e282730754048405585ee1cca014c029122a031c01482290376253c0dc89d705ea0bdc52c821b14d604e436284db06ee1aa402a8a63061205f453088910daa1fe4137916280ab031c01482290376253c0dc89d702963f1c26d821b0d522cb4319853d00aa3cdc13f866703f1086e06380290452172c071c2f7002100a60638fb900c6087402a8a6914d61d340148a63125620045308a5f01c6136a014ca6914d61d3410e821b0052253c49587631002124c530809d08fe297a014c0d300510876031821d035200a210ec06314d629a451d8f9902720c1c446881b147624ac014880114c2297c0db89d7139a2324054818714c5086e02a80c7066629a2100c66b0cda013a0cbc3f1039105960d7843701d905866af80d6829f08cc098c0c71e5d043e8e28140809f06d404583ef013900463ab891b171e11ec027814f0d92004437683410cb20b6417c83570632087410040118022034c03187570dc6043c11e80b30262053c2378197171e194423d86c90ae6058417c809102ca022c16f8f7b036900460318757021e013c1288010821f053c237806306462444269814f08de)) (q (ReplayFast.packedGroup 6 0x349a00ec03104fe471400e8001073a013402c821880634714000802581c6134a00ed1c505ea0004269401b818e0baa00bc1a310e1000613f80010d26050c00740018586009400080f701f600740e7801704fe1a2c0c680550062006c0568068803715d430b86a70636006a018c793238a02dc8e2875d0db21592012c2af00020bcc22380f701f609fc345866f0826014402a85c3223219cc32e8bff01b6029c0ff839705a10006000867507c1000613f82c3006a03f436780310d4216540008005005a0094586403584fe003c080867d0cf606842988b73198d000613f868b0016000200ec59904fd00060098155041a00740c982090a62003c000804b00de019c024811107da0152015c41300d20152012c4f309ca1a2c350840e80473af41f88ec28043031c5544015818e2a32007c68b002a008433a866f001d00863458021001e0054012868b0042003c00a86690cfa0004023802b016600f401d8097047a0284048817f00ca0ffa010c001008e00ac34580150b7a0a042e080d3004200d433d8679004602cc04b80a1009e02440ac851b007e201c3bf857e8047008c00a86790cf60a0434591950b7a1704006800100560e2c46480291216048c02f90b900a9017e02f80cf090218740ee837880470054015868b00020124011828101a600042d9867b0cf2044402b842f016615dc43540238002011c011802b00ce07bc0144049837a087c0d64047802a1144140804700960122033c0c5043e0722025c4a90cfa02cc02b40498d161a940074047802a1a2c3528046805700ac00a866f002a00ac34580478cea003a015c01500561a2c023867d001d011e33c801480570054000868b02ca06bc04580b3071600ac2de82810b822bd401a88d9027612e410981068057022c059868b002a003c012c4a905010056025801500020124345808700aa021401280b3022646540338677032e06f2012c0850952012a00ac085010e30f40438055002a01f411d802500560fc40234087810a129c02540858212012a023c0ed042e028a015c1bd042e06b200ac07d0096011c04284a7005612a402a80b31ece0052042c1030d321a1a023c07d009619c4023407d809619b4084407b819a021a025c08100f603c4025808080f709e406b402b888619b4338802a80c3126402a402b893224ac0158054804b035c012811a8097039406c404981ae0894076404782061b4c03040418586113201ec0b3047a022c0f7809080771a2c015402f81fe0374040402d82960012013d1c509a500961f881a4802b080404e400f8826005402a4009894e0152002cce50cc5000e001868b050207246f180051b6e00246958b7b12d62fd407e86930b8e37ac1108def085e1c446f78de30392003c1608da2801f04540c084b915b2132c46c40098006072400481770d6e368c0a08dee80130abc0048deb00061a2c6f18dc905820b0c6d1802d1bdd002600280ef1b6d00160e480030d1607dc1d1896b1a5600146f284130109001600181c903ee19d41d14003846e08b46db8deb0c0601ec7bd8de30006366c00280091a5600c407e81d11bca164c2178f931b5a04944224009845a36dc0018d9b011a01ec7bd8de3076a06fc11b8deb039200f4013800f1b920c0491387ad0f5e00243f5810b1b463c8c6f7871105420d3a007c0031b3600f400280d3045a36dc046807b046e37ac30181c905060094023800f1b5a42cc0e88253108a37bc2cb87b1054a1e2c6ee80b905b2062c6ed402580f609ca007c0351b46003c0e482a51bde3dfc1b082d9039a07a436f86b4800b08b46db80031b36023411b8deb00f63dec6f185b3076a180c0df81c9010200946d6804b04a6010442287ad0f423d6c0028d2b02d6009c00780350012368c08c82a5053e0f0c6f78dc900ba3dfc16681d6800b00946d6804b00f6072461780170062095c6f782a1054a37246d1810d02c600bc024400380f63dec05580251b5a08dc6f58de30b6607241168db704e6000c6f2867d0cd237c46f6912d0ba2095442d8f751eda3d6400281df03fa0b3414282fb01d23722001c07b1ef602ac11b8deb1bc616cc1168db70c0610bc311885b10be3d647ad842d1a5600c4021803b00fa489c1f58003078102ae07d80f71bca104c69580858796015203dc07b1b5a09fc012407b853a09fc025c273038608b46db82371bd6180c0798d2b0076056c42292271b360214021871922a900ee11681491b6d009614081c9026e36dc11b8deb004a376c17f817b0f5e1fac01d8dc9008e05b41a781c30e121c4434b81e91bdd011e6e481c9053a011c6f782a51b460b6c89c85971bb9011e14e88cf05b6471a01dcdeb1b6e07246ed82ff050604f4068869705420a7c6f78f231b45009614081371b6e08dc6f586030392020401d8dc90602011c0128def0f5a3c8c2bd92271b460214055829f1b3609cc02580c9038612fa01dc28100f60a740e1816c804b1f2c0df86030392011c6f78f231b460a7c085828705160b342c7915b17fe07846958d9b007600940468008827b0724180829d02f61ebc3f5813c82f7474c89f8ded193e366a0b6c281039204dc6db82371bd6233c6f787110b6205b46ed82ff069e1fb43b98f3282db0a047c482e90bbe2ffc6f683a51b3503ce0b58281039204dc6db82371bd603cc0ad8301055e3722079c281026e) (ReplayFast.packedGroup 6 0xc4369804a80631a8401a40238c7200ca007c00f004608540184035845e1a22019c0050895007602180d2802f02ec00b80e70a421e14148835e8023023c003c043019500167bd82f7000a01342e480390112001c26982f3002202dc01484d3002202ec0158099060e222c3d2801d0372069c3c2401d813202ec06c801701be0154138848c800f001483b85590081001601c85c9000a024400e400585ee134c002822d006a00e4003860d02e602f48d94007806a001411b80690072011412680390b92001c89c87130066488400f84f70156022a034c03909ea011403480bf0e3101a601c84f5008a138c2e48445013601f405140458026035a002c2f709a600d4002824d00721724003803300e201a405e860d008901a6068802f00d2028a022c007049a00e42e48033008a035c38c4045808a02fc017407189a613d431b86c90d9a18b40f8859d203e057405f8584806b0bdc205401d80fa02d2002c071045a00141578230800b00140968035049a001c80e801c80e300140968007049a00d400e8179040a07640f8401d8b9200e400e801f029a18a403e8070800b01dc002407d81d602aa002c0350072001c06382111256000406681f1040e081403f807d0192010c1d080a1012e0234243868309a60e440a880050b1216d2064c00101b901f60638001019a01f403fc0390b9202ac03f801d01d501fe040804300fd031e01a824d0072172400380c70146110421e80c9015615040ba819481d7479c89c8fda818f00040684035806a01842e48039049602aa01ec1611ab500c6099803d0061005e063801681d3031c22440e7818e21c2072c0c715b9037e06389da81b3031c4f540a5818e2ba2049c0c7151d015604e80a500a9024609585050155007600e850b015501de495840a80e301dc038801e810b3e64010407d819e028c0404069808a01fa01ac093006a18e2028c0bb236e013a010c0510c6a06e4010405180a2018c070806880a306dc010c0df0c6a00840318068804301f406f8635119203ac495808501220bd4010805101b1037e03e81bb0121037606680808123043c04840db801204ca06cc0c7150d024604882f500410016061800481af02f4002409f803a033c0b34091807e18d4048832303720bdc03e4091818e024404f81eb01c600ac03482f70d2e00a41768a86813f01f40dc8634812318d41a880c7157e0b3431a80bb013e06e403e814b0a2e2a1c233802903aa02443a982f70dbe00ac34b869b0389027e0638abf0c6a01a40dc807d003200ac16a82f70d2d021e067804a80ab021c04f805481a7034c09440cb81a6032a040c1090101034608280808147028c040407580ea0202004c0090101033e09c8080819b128404040c9893e0202062c495010102fe05f80808187030c04040bd817a0202036c06d010101ce03980808003000404040b98aa6039a05bc0c7023d02ce0b88152815b2b5400840ab87d60f5a053c3eb07a5015620b8054814b123c02a40a38936015203ac07500a902861fd8054813b17f402a409788120152046c40700a901c6038805480ef01dc02a408b87c60152043c51300a902160638aba80fb031c4f0407b818e2aba03cc0c715b501be06389ee80d3031c5624067818e2352032c0c711ad014602c80511fce109202fc4a300a901663788057807e00aa028c47721f9013e00c802a809b00e42e4907721fe01047bd404b82060202024c0c70345011e09380cd09b201ea01fcfb9003100f66a583ed07e63522018ce991d2e0fbc6a6402388260154018803d0046355a01ec3ed07e63552018c41300aa3b0c6ac83ef1d7d00ae063802b15d600c44f681b701bd00c60158aeb0062018c0a24031952600fc5618369006202040158aeb075204fc0238379222219fc01e404780562324575403f80562bac01f88c906f100fe018808103520cec7cc8ab5201a0514362802b15d604fc549817d066e00f64468ad91036125c0d88054806300c4015806315d500c60158aeb01a603840a2402b837602040d5833b039e06ac19d81b913da06ec04080010c660de456c802b00a205141848a92805706e44f681bb010200048654019803200c43ae802b0d5e02ec08e805680631d7401586af01760ca4018838d00d500c61948001050100ae015875d03420ca4140802b0eba068419480bb00d61e041c6402b8eba068419480bb000201ac3ae81a10c5e189c3708328804f034c787401d8a2a0152008c011014a0142001c0c71485000613f8001003a19cc33c867d1092000c01580270f1e1a4a013c7630039000e0008027003a199c33e827f0c2e000c00780f708d611443398849232a000403c91c500aa0a340188131007710742e640318312060c13080f88007114413f8849003a19f433c86670ce600040698003048a00c407b823f238a00f4113803b1bd100f678e803b84c20a32018c41300aa00c4113803f1e35000e424801d0cfa19e4000800300aa104c03c80268007114413f8617003a19cc42491950cfa19e4333803b0006089c78f8f17007a39b421880f708d6076c709403b87d609fc08e8617003a19cc42491950cfa199c00083f307da00ec07b86cf08d616542e3820d0c7e04d48e2875d0aca053a01fc75b1e2500f66c583ef1e2d00ee69382271afd00d63458baa8063000c0188d2905be3782018c3cb07da))) (q (q (ReplayFast.packedGroup 5 0x43c1af80090052006401582f704e60bb40604009821e00042694007860e0302000c0050006043c283835f000e02a400080c30a421e1420d83770c920144445888d0f2e206c263845b08be061c23884d7099a030c290835f0f0a19241bb80bf017a02a40408053019e01d406c80290062007c138826702be07dc08a80b303e5001e0018007021e0d7a003c00302d2001c00280e1001e148407485070f0a003401586f107f20022006c0e100310026000800901a1001e070804f01c2134c00180e1063a1e140b4802905ea051c1f44003800a15dc001803b000a000c2bb80e7000a004400180070a0201e42bb80bb029600840cc800d06ca1bd422b84228023001400180070a0201e42bb80a9002602f405f842306ee19240288889111a223c2f8881b1086039c0a58011025e027c23c8fa6802300140a585770176483446c910909f2033c04f8115097a0ef40084013800a000c3814007800a000c2bb800f018600ea001c007022e001c00980c50aee02ec00081ab09a6009c2b4883b1f8615dc0014013800e004c0d58120801f000406280d0800f15d400985470aee02ec0008007018602fc00a806500ce020c1bb8017059a02140ab86f5003611f427f8569219e20ec41e86bf0d821b0c3f18fc310fa0064028802b0c8a0ccc35c91af0c3616c40f8884f03ee003c3e7830b060a166c0b784df0512174c34d80e4803700040048081019e006a00bc013000e030c041801506ee00042bb80bb00f6005c0048081019e012200bc6c50aee11f427f8503009d001e00280130aee000406880c50012020c003807b203e1b140a58016800f000406880c5002a15dc05d80090ad220ec7e1883f0f7a13fc017805308e2339400381572146064c26a852f01ea0fdc07283bd0a120bcc2318c70802700740dc8012803b15dc05d8001004602a400e8009004f033c04040238aee02ec00080210ad220ec7e180228007006417a802b060e000a011c577005e01cc036802d003206ac01583b9060e0bd4001402180020024043401d806e061a009c0df061201ba008c09d01b5001601980050045002e0058034801f0bec904400d998e0082003cffd0041001600780610066001c31d802900ba122c00285c7038e00fc015827b001a19f400e8234801b07c4008803c800b00cc003863b000a0ab4007892b08162c14013400780c2122c007892b0816009c01980050c720ab4582840b004e052c0038013001a034c01c40078816009c0a580070073145c3144035801a032a019c92b030a003e0668001001d00c602180bd219a007a007c92b00461a2c018844b238208bc02586d3001d00c605d806b008e) (ReplayFast.packedGroup 3 0xdd2002c00103522324005800901060ee405888730a3e017c052800500f215340cf84fb077e014c02d80d5097a1ac4037400b800a108c000800d0f0a232400a847708361d8c00181b7035243b406f829b012648bc802864b00be00ac054800b030e0efc0538815017206d2004c0e3001100360dd80008013018c2058000800705a405d88c90e9200040318083000601bc00480a9015e192c1dc4009800a002405d806302d201e400088c9010611dc20d8749030e003487680a4801b20541df84fb012a015a004c0bb00c605a4001806f0e92017c9174003836e00060018001021e0092001c0ad0003043c000828d0006)) (q (ReplayFast.packedGroup 1 0x413a800306860ecc3f88fc3000d0016002876321da0aac917805f1192002c02c8471001e03942888fa300560bd403d82d50321003e001800107ba) (ReplayFast.packedGroup 0 0x14000840b03220034004800506be0064015800b06ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27567 : (runProg 6 (evenMask 217) (s27567,get4 s27567 0) p27567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h82 h84 h87 h92 h96 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := (R u82 Z883 82)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s27567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,(R Z4947 u84 84),Z1067,Z1067⟩,⟨Z1875,Z5986,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7137,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3876,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5101 u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2064,Z6386,Z2064,Z2064⟩,⟨(R u120 Z2888 120),Z7598,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4415 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1471,Z5220,Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z6654,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),Z7795,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4798 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1587,Z5498,Z1587,Z1587⟩,⟨(R Z2484 u80 80),Z6869,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z1109,Z5006,Z1109,Z1109⟩,⟨(R u109 Z1925 109),(R Z6066 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2756 u56 56),Z7229,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z270,Z4020,Z270,Z270⟩,⟨Z1314,(R Z5121 u78 78),Z1314,Z1314⟩,⟨(R u120 Z2091 120),Z6442,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u124 Z2975 124),Z7632,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,Z4624,Z475,Z475⟩,⟨Z1514,Z5298,Z1514,Z1514⟩,⟨(R u45 Z2310 45),(R Z6719 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3207,Z7845,Z3207,Z3207⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4831,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1627 32),(R Z5579 u87 87),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2515 113),(R Z6908 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,(R Z5060 u78 78),Z1151,Z1151⟩,⟨Z1980,Z6140,Z1980,Z1980⟩,⟨Z2787,Z7501,Z2787,Z2787⟩⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,⟨(R u92 (R u82 Z1347 82) 92),(R Z5143 u78 78),(R u92 (R u82 Z1347 82) 92),(R u92 (R u82 Z1347 82) 92)⟩,⟨Z2201,Z6518,Z2201,Z2201⟩,⟨(R u43 Z3011 43),Z7672,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z510 u78 78),Z4743,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1531 32),(R Z5384 u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4881,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z6977 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩⟩,⟨⟨⟨Z162,Z3814,Z162,Z162⟩,⟨Z1167,(R (R Z5080 u78 78) u84 84),Z1167,Z1167⟩,⟨Z2025,Z6206,Z2025,Z2025⟩,⟨(R u120 Z2872 120),Z7537,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z360,(R Z4172 u78 78),Z360,Z360⟩,⟨(R u92 Z1391 92),(R Z5176 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2228 107),Z6600,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3092 124),Z7773,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4762 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1570 u78 78),Z5438,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2361 109),Z6831,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R Z4910 u78 78),(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R u107 Z1818 107),Z5831,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7016 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z4961,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z7141,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3882,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1278,(R (R Z5106 u78 78) u87 87),Z1278,Z1278⟩,⟨(R Z2075 u56 56),Z6396,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2892 120),Z7602,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4484,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1489,(R Z5230 u87 87),Z1489,Z1489⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6678,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3158,Z7802,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4808,Z724,Z724⟩,⟨Z1591,(R Z5516 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2491 49),Z6873,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1116 u18 18),Z5023,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1943,(R Z6074 u70 70),Z1943,Z1943⟩,⟨(R u120 Z2763 120),Z7258,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,(R Z4049 u78 78),Z300,Z300⟩,⟨(R Z1330 u28 28),(R Z5127 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u120 Z2095 120),Z6462,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2982,Z7653,Z2982,Z2982⟩⟩,⟨⟨Z484,Z4652,Z484,Z484⟩,⟨Z1518,(R Z5315 u84 84),Z1518,Z1518⟩,⟨(R u109 Z2314 109),(R Z6725 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4837,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5593,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨Z2522,(R Z6950 u70 70),Z2522,Z2522⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R Z5065 u78 78),Z1155,Z1155⟩,⟨(R Z1991 u70 70),Z6160,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,Z7506,Z2807,Z2807⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4136 u78 78) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u82 Z1351 82),(R Z5158 u78 78),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2205,Z6574,Z2205,Z2205⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7684,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4749,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1535 32),(R Z5403 u84 84),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2332 45),Z6811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3264⟩,⟨⟨(R u82 Z929 82),Z4888,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1769,Z5738,Z1769,Z1769⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6987 u70 70),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3555⟩⟩,⟨⟨⟨Z166,Z3823,Z166,Z166⟩,⟨Z1173,(R (R Z5086 u78 78) u84 84),Z1173,Z1173⟩,⟨Z2044,Z6222,Z2044,Z2044⟩,⟨(R u120 Z2876 120),Z7551,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z366,(R Z4200 u87 87),Z366,Z366⟩,⟨Z1397,(R Z5182 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6612,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7778,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z618,(R Z4770 u87 87),Z618,Z618⟩,⟨(R u32 Z1574 32),Z5452,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6851,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3319⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z4915 u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7024 u70 70),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z4968 u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z7159,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R (R Z5110 u78 78) u87 87),Z1286,Z1286⟩,⟨Z2082,Z6406,Z2082,Z2082⟩,⟨(R u113 Z2937 113),Z7608,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,Z5242,Z1495,Z1495⟩,⟨(R u107 Z2275 107),Z6696,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3176,Z7814,Z3176,Z3176⟩⟩,⟨⟨Z767,(R Z4815 u87 87),Z767,Z767⟩,⟨Z1614,(R Z5535 u87 87),Z1614,Z1614⟩,⟨(R u49 Z2505 49),Z6882,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3719,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1126 82),Z5034,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1956,(R Z6086 u70 70),Z1956,Z1956⟩,⟨(R u120 Z2772 120),Z7267,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z310,(R Z4067 u87 87),Z310,Z310⟩,⟨(R u92 Z1336 92),(R Z5132 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6478,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z7657,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,Z4676,Z495,Z495⟩,⟨(R u32 Z1522 32),(R Z5325 u84 84),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u109 Z2320 109),Z6742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3236⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4854,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5626,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2527 49),(R Z6962 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1159,(R Z5071 u78 78),Z1159,Z1159⟩,⟨(R Z1995 u70 70),Z6178,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2818 120),Z7513,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4156 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1381 u28 28),(R Z5164 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2214 43),Z6586,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),Z7701,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4753 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1550,(R Z5422 u87 87),Z1550,Z1550⟩,⟨(R u45 Z2336 45),Z6820,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u32 Z3280 32)⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u84 84),Z4896,(R (R u82 (R Z933 u81 81) 82) u84 84),(R (R u82 (R Z933 u81 81) 82) u84 84)⟩,⟨Z1778,Z5791,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R Z7003 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3563⟩⟩,⟨⟨⟨Z176,Z3848,Z176,Z176⟩,⟨(R u32 Z1206 32),(R Z5090 u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2049,Z6356,Z2049,Z2049⟩,⟨(R u120 Z2880 120),Z7569,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 Z370 16),Z4340,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1442 92),(R Z5193 u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),Z6626,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3108 45),Z7784,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4779,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1578 32),Z5479,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6855,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3326⟩,⟨⟨Z1008,(R Z4921 u84 84),Z1008,Z1008⟩,⟨Z1853,(R Z5954 u70 70),Z1853,Z1853⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7030 u70 70),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z1889,(R Z6034 u70 70),Z1889,Z1889⟩,⟨Z2731,Z7208,Z2731,Z2731⟩⟩,⟨⟨Z263,Z3984,Z263,Z263⟩,⟨(R Z1304 u81 81),(R Z5116 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u120 Z2087 120),Z6422,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2963,Z7618,Z2963,Z2963⟩⟩,⟨⟨Z469,Z4592,Z469,Z469⟩,⟨Z1503,Z5263,Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6712,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3200,Z7831,Z3200,Z3200⟩⟩,⟨⟨(R Z775 u80 80),(R Z4825 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1621 u96 96),(R Z5551 u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2509 113),(R Z6895 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3756,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1139 82),Z5050,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1964,Z6124,Z1964,Z1964⟩,⟨(R u120 Z2776 120),Z7492,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z321,Z4092,Z321,Z321⟩,⟨(R u82 Z1342 82),(R Z5139 u78 78),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2175,Z6498,Z2175,Z2175⟩,⟨Z2990,Z7662,Z2990,Z2990⟩⟩,⟨⟨(R Z506 u78 78),(R Z4733 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1527,(R Z5347 u84 84),Z1527,Z1527⟩,⟨(R u109 Z2324 109),Z6793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4874,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5646,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6967 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩,⟨⟨⟨Z158,Z3800,Z158,Z158⟩,⟨Z1163,(R (R Z5075 u78 78) u84 84),Z1163,Z1163⟩,⟨Z2018,Z6198,Z2018,Z2018⟩,⟨(R u120 Z2867 120),Z7533,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z356,(R Z4164 u78 78),Z356,Z356⟩,⟨(R u92 Z1387 92),(R Z5170 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2224 43),Z6596,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3079 124),Z7707,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4757 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5426 u87 87),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z958,(R Z4906 u78 78),Z958,Z958⟩,⟨Z1782,Z5810,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7008 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨(R u32 Z1215 32),(R Z5095 u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2054,Z6370,Z2054,Z2054⟩,⟨(R u120 Z2884 120),Z7579,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z386,(R Z4379 u87 87),Z386,Z386⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5201 u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u43 Z2243 43),Z6638,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3137 109),Z7790,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4785 u84 84) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1582 32),Z5489,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u16 Z2455 16),Z6859,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3352⟩,⟨⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1866,Z5974,Z1866,Z1866⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7086,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1068,(R Z4951 u84 84),Z1068,Z1068⟩,⟨Z1876,Z5994,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7138,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3878,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1254,(R (R Z5102 u78 78) u87 87),Z1254,Z1254⟩,⟨Z2067,Z6388,Z2067,Z2067⟩,⟨(R u120 Z2889 120),Z7599,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4416 u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1477,(R Z5223 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z6658,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3147 109),Z7796,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4799 u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1588,Z5501,Z1588,Z1588⟩,⟨(R Z2485 u80 80),Z6870,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z5007,Z1110,Z1110⟩,⟨(R u109 Z1930 109),(R Z6068 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2757 u56 56),Z7231,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z271,Z4032,Z271,Z271⟩,⟨Z1317,(R Z5122 u78 78),Z1317,Z1317⟩,⟨(R u120 Z2092 120),Z6450,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u124 Z2976 124),Z7634,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,Z4632,Z478,Z478⟩,⟨Z1515,Z5305,Z1515,Z1515⟩,⟨(R u45 Z2311 45),(R Z6722 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3208,Z7847,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z781 16),Z4832,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5580 u87 87),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2516 113),(R Z6912 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R Z5061 u78 78),Z1152,Z1152⟩,⟨Z1981,Z6142,Z1981,Z1981⟩,⟨Z2801,Z7503,Z2801,Z2801⟩⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,⟨(R u92 (R u82 Z1348 82) 92),(R Z5146 u78 78),(R u92 (R u82 Z1348 82) 92),(R u92 (R u82 Z1348 82) 92)⟩,⟨Z2202,Z6526,Z2202,Z2202⟩,⟨(R u43 Z3016 43),Z7673,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4744,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1532 32),(R Z5385 u84 84),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6806,Z2329,Z2329⟩,Z3261⟩,⟨⟨(R u82 Z926 82),Z4882,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6978 u70 70),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3550⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,⟨Z1168,(R (R Z5081 u78 78) u84 84),Z1168,Z1168⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨(R u120 Z2873 120),Z7538,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4183 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1392 92),(R Z5177 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2229 107),Z6604,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7775,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4763 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5441,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R Z4912 u78 78),(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R u107 Z1819 107),Z5837,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z7017 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z4964,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1881,Z6006,Z1881,Z1881⟩,⟨(R u113 Z2713 113),Z7142,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1279,(R (R Z5107 u78 78) u87 87),Z1279,Z1279⟩,⟨(R u120 Z2078 120),Z6398,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2902 49),Z7604,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5233 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z6682,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3169,Z7803,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z732 16),Z4811,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,(R Z5521 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2495 49),Z6874,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1121 u18 18),Z5024,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1947,(R Z6078 u70 70),Z1947,Z1947⟩,⟨(R u120 Z2764 120),Z7261,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z303,(R Z4051 u78 78),Z303,Z303⟩,⟨(R (R Z1333 u18 18) u28 28),(R Z5129 u78 78),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨Z2097,Z6464,Z2097,Z2097⟩,⟨(R u124 Z2983 124),Z7654,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z485,Z4656,Z485,Z485⟩,⟨Z1519,(R Z5319 u84 84),Z1519,Z1519⟩,⟨(R u109 Z2315 109),(R Z6726 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3232⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4843,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5600,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2523 49),(R Z6953 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,(R Z5066 u78 78),Z1156,Z1156⟩,⟨(R Z1992 u70 70),Z6162,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2810 u56 56),Z7508,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4140 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u82 Z1353 82),(R Z5159 u78 78),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2206,Z6576,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7687,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4750,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1536,(R Z5410 u84 84),Z1536,Z1536⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3267⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u84 84),Z4889,(R (R u82 (R Z930 u81 81) 82) u84 84),(R (R u82 (R Z930 u81 81) 82) u84 84)⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨Z2575,(R Z6991 u70 70),Z2575,Z2575⟩,Z3557⟩⟩,⟨⟨⟨Z167,Z3825,Z167,Z167⟩,⟨Z1201,(R (R Z5087 u78 78) u84 84),Z1201,Z1201⟩,⟨Z2046,Z6226,Z2046,Z2046⟩,⟨(R u120 Z2877 120),Z7553,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4228,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1403,(R Z5185 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2234 107),Z6616,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7781,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4771,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u32 Z1575 32),Z5459,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6852,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3320⟩,⟨⟨Z995,(R Z4916 u78 78),Z995,Z995⟩,⟨Z1837,Z5856,Z1837,Z1837⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7027 u70 70),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z4974 u87 87),Z1095,Z1095⟩,⟨Z1886,Z6018,Z1886,Z1886⟩,⟨(R u113 Z2720 113),Z7163,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R (R Z5113 u78 78) u87 87),Z1287,Z1287⟩,⟨(R u120 Z2083 120),Z6414,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2942,Z7611,Z2942,Z2942⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6698,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3181,Z7819,Z3181,Z3181⟩⟩,⟨⟨(R Z772 u80 80),(R Z4820 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1617,(R Z5537 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z6883,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1128 82),Z5037,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1958,(R Z6094 u70 70),Z1958,Z1958⟩,⟨(R u120 Z2773 120),Z7277,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z316,(R Z4068 u87 87),Z316,Z316⟩,⟨(R u92 Z1337 92),(R Z5133 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6484,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),Z7658,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z500,Z4704,Z500,Z500⟩,⟨(R u32 Z1523 32),(R Z5326 u84 84),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2321 109),Z6755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3237⟩,⟨⟨(R u16 Z792 16),Z4868,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R Z1647 u28 28) 32),Z5627,(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u49 Z2528 49),(R Z6963 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1160,(R Z5072 u78 78),Z1160,Z1160⟩,⟨Z1996,Z6182,Z1996,Z1996⟩,⟨(R u120 Z2819 120),Z7514,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z353,(R Z4160 u78 78),Z353,Z353⟩,⟨(R Z1382 u28 28),(R Z5165 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2218 43),Z6588,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z7702,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4754 u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1552,(R Z5423 u87 87),Z1552,Z1552⟩,⟨(R u45 Z2337 45),Z6821,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4897,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1779,Z5794,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z7004 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3566⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z1207,(R Z5091 u78 78),Z1207,Z1207⟩,⟨Z2050,Z6360,Z2050,Z2050⟩,⟨(R u120 Z2881 120),Z7573,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4352,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5195 u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2239 107),Z6628,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),Z7786,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4782,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1579 32),Z5480,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6856,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨(R (R Z1010 u18 18) u28 28),Z4922,(R (R Z1010 u18 18) u28 28),(R (R Z1010 u18 18) u28 28)⟩,⟨Z1856,(R Z5956 u70 70),Z1856,Z1856⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7033 u70 70),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R u45 Z1892 45),(R Z6046 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7215,Z2734,Z2734⟩⟩,⟨⟨Z267,(R Z3996 u87 87),Z267,Z267⟩,⟨(R Z1305 u81 81),(R Z5118 u78 78),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2088,Z6430,Z2088,Z2088⟩,⟨Z2965,Z7619,Z2965,Z2965⟩⟩,⟨⟨Z471,Z4596,Z471,Z471⟩,⟨Z1506,Z5267,Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R Z6713 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3202,Z7833,Z3202,Z3202⟩⟩,⟨⟨Z776,Z4826,Z776,Z776⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5552 u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2511 113),(R Z6896 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z1145 u70 70),(R (R Z5057 u78 78) u84 84),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1965,Z6134,Z1965,Z1965⟩,⟨Z2779,Z7493,Z2779,Z2779⟩⟩,⟨⟨Z323,Z4096,Z323,Z323⟩,⟨(R u92 (R u82 Z1344 82) 92),(R Z5140 u78 78),(R u92 (R u82 Z1344 82) 92),(R u92 (R u82 Z1344 82) 92)⟩,⟨Z2176,Z6504,Z2176,Z2176⟩,⟨Z2991,Z7666,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u78 78),Z4734,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1528,(R Z5368 u84 84),Z1528,Z1528⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3252⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4875,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5658,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6970 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨Z1164,(R (R Z5076 u78 78) u84 84),Z1164,Z1164⟩,⟨Z2020,Z6200,Z2020,Z2020⟩,⟨(R u120 Z2869 120),Z7534,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨(R u92 Z1388 92),(R Z5171 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2225 43),Z6597,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7708,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z565,(R Z4759 u78 78),Z565,Z565⟩,⟨(R Z1567 u96 96),(R Z5429 u87 87),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2357 109),Z6825,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u120 Z3298 120)⟩,⟨⟨Z959,(R (R Z4907 u78 78) u87 87),Z959,Z959⟩,⟨Z1784,Z5816,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z7011 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3873,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u32 Z1218 32),(R Z5096 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2056,Z6372,Z2056,Z2056⟩,⟨(R u120 Z2885 120),Z7584,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z389,(R Z4388 u87 87),Z389,Z389⟩,⟨Z1466,(R Z5203 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2244 43),Z6642,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3139 109),Z7791,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4786 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1583,Z5492,Z1583,Z1583⟩,⟨Z2456,Z6860,Z2456,Z2456⟩,Z3353⟩,⟨⟨Z1063,Z4930,Z1063,Z1063⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨(R u120 Z2666 120),Z7098,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,(R Z4952 u87 87),Z1076,Z1076⟩,⟨Z1877,Z5996,Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z7139,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1255,(R (R Z5103 u78 78) u87 87),Z1255,Z1255⟩,⟨(R Z2072 u56 56),Z6390,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2890 120),Z7600,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4444,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1487,(R Z5224 u87 87),Z1487,Z1487⟩,⟨(R u107 Z2269 107),Z6670,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),Z7797,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z688,Z4804,Z688,Z688⟩,⟨Z1589,Z5502,Z1589,Z1589⟩,⟨(R Z2486 u80 80),Z6871,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z5010,Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z6070 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2759,Z7234,Z2759,Z2759⟩⟩,⟨⟨Z272,Z4044,Z272,Z272⟩,⟨Z1326,(R Z5125 u78 78),Z1326,Z1326⟩,⟨Z2093,Z6458,Z2093,Z2093⟩,⟨Z2978,Z7642,Z2978,Z2978⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨Z1516,Z5306,Z1516,Z1516⟩,⟨(R u45 Z2312 45),(R Z6723 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z7851,Z3209,Z3209⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4833,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1629 32),(R Z5586 u87 87),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2518 113),(R Z6916 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R Z5062 u78 78),Z1153,Z1153⟩,⟨Z1986,Z6154,Z1986,Z1986⟩,⟨Z2802,Z7504,Z2802,Z2802⟩⟩,⟨⟨Z341,(R Z4124 u78 78),Z341,Z341⟩,⟨(R u92 Z1349 92),(R Z5147 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2203,Z6570,Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z7674,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4745,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u32 Z1533 32),(R Z5389 u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3262⟩,⟨⟨(R u82 Z927 82),Z4883,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1756,Z5701,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6981 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3551⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,⟨Z1169,(R (R Z5082 u78 78) u84 84),Z1169,Z1169⟩,⟨Z2041,Z6214,Z2041,Z2041⟩,⟨(R u120 Z2874 120),Z7541,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4184 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1394 92),(R Z5178 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2230 107),Z6608,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7776,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4766 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1572,Z5442,Z1572,Z1572⟩,⟨(R Z2381 u78 78),Z6849,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R Z4913 u78 78),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R u107 Z1827 107),Z5838,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z7022 u70 70),Z2626,Z2626⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z4965,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1882,Z6010,Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7144,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1281,(R (R Z5108 u78 78) u87 87),Z1281,Z1281⟩,⟨Z2080,Z6402,Z2080,Z2080⟩,⟨(R u113 Z2928 113),Z7605,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R Z5234 u87 87),Z1493,Z1493⟩,⟨(R u107 Z2273 107),Z6690,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3171,Z7807,Z3171,Z3171⟩⟩,⟨⟨Z750,Z4812,Z750,Z750⟩,⟨Z1610,(R Z5527 u87 87),Z1610,Z1610⟩,⟨(R u49 Z2499 49),Z6879,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1122 82),Z5030,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1953,(R Z6082 u70 70),Z1953,Z1953⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨Z308,(R Z4052 u78 78),Z308,Z308⟩,⟨(R u92 Z1334 92),(R Z5130 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6466,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2984 124),Z7655,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z488,Z4668,Z488,Z488⟩,⟨(R u32 Z1520 32),(R Z5321 u84 84),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2316 109),Z6736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4844,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1640 32),Z5603,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u49 Z2524 49),(R Z6954 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1157,(R Z5067 u78 78),Z1157,Z1157⟩,⟨(R Z1993 u70 70),Z6164,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2815 120),Z7510,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4144 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1360,(R Z5160 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z6578,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7697,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4751 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1538,(R Z5411 u84 84),Z1538,Z1538⟩,⟨(R u45 Z2334 45),Z6813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u32 Z3268 32)⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u84 84),Z4892,(R (R u82 (R Z931 u81 81) 82) u84 84),(R (R u82 (R Z931 u81 81) 82) u84 84)⟩,⟨Z1774,Z5745,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z7001 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3560⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨Z1202,(R (R Z5088 u78 78) u87 87),Z1202,Z1202⟩,⟨Z2047,Z6230,Z2047,Z2047⟩,⟨(R u120 Z2878 120),Z7557,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4236,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1404,(R Z5186 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2236 107),Z6620,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3099 124),Z7782,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4772,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1576 32),Z5462,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6853,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3321⟩,⟨⟨Z996,(R Z4919 u78 78),Z996,Z996⟩,⟨Z1849,Z5862,Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R Z7028 u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R Z4977 u87 87),Z1097,Z1097⟩,⟨Z1887,Z6022,Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7203,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3979 u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1301 u81 81),(R (R Z5114 u78 78) u87 87),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u120 Z2085 120),Z6416,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2946,Z7612,Z2946,Z2946⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1498,Z5253,Z1498,Z1498⟩,⟨(R u107 Z2277 107),Z6700,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3182,Z7822,Z3182,Z3182⟩⟩,⟨⟨(R Z773 u80 80),(R Z4821 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5540 u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2507 113),(R Z6889 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3735,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1132 82),Z5042,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1959,(R Z6098 u70 70),Z1959,Z1959⟩,⟨(R u120 Z2774 120),Z7289,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z319,Z4076,Z319,Z319⟩,⟨(R u82 Z1338 82),(R Z5136 u78 78),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6486,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),Z7659,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,Z4708,Z501,Z501⟩,⟨Z1525,(R (R Z5332 u84 84) u87 87),Z1525,Z1525⟩,⟨(R u109 Z2322 109),Z6757,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3239⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4870,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5638,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6965 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩⟩,⟨⟨⟨Z147,Z3795,Z147,Z147⟩,⟨Z1161,(R (R Z5073 u78 78) u84 84),Z1161,Z1161⟩,⟨Z2006,Z6186,Z2006,Z2006⟩,⟨(R u120 Z2821 120),Z7531,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z354,(R Z4161 u78 78),Z354,Z354⟩,⟨(R Z1383 u28 28),(R Z5166 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2222 43),Z6590,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7704,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4755 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1554,(R Z5424 u87 87),Z1554,Z1554⟩,⟨(R u45 Z2338 45),Z6822,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3292 120)⟩,⟨⟨Z941,(R Z4904 u78 78),Z941,Z941⟩,⟨Z1780,Z5795,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7005 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3569⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R u32 Z1209 32),(R Z5093 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2051,Z6366,Z2051,Z2051⟩,⟨(R u120 Z2882 120),Z7574,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z372,Z4364,Z372,Z372⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5199 u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2240 107),Z6630,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),Z7787,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z660 109),Z4783,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1580 32),Z5482,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6857,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩,⟨⟨(R (R Z1011 u18 18) u28 28),Z4924,(R (R Z1011 u18 18) u28 28),(R (R Z1011 u18 18) u28 28)⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨(R u120 Z2660 120),(R Z7036 u70 70),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z4997,Z1104,Z1104⟩,⟨(R u109 Z1918 109),(R Z6050 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z7218,Z2754,Z2754⟩⟩,⟨⟨Z268,Z4004,Z268,Z268⟩,⟨Z1307,(R Z5119 u78 78),Z1307,Z1307⟩,⟨(R u120 Z2089 120),Z6434,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2971,Z7623,Z2971,Z2971⟩⟩,⟨⟨Z472,Z4600,Z472,Z472⟩,⟨Z1507,Z5280,Z1507,Z1507⟩,⟨(R u45 Z2307 45),(R Z6714 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3205,Z7837,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z778 16),Z4829,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5559 u87 87),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R Z6903 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R Z5058 u78 78),Z1149,Z1149⟩,⟨Z1970,Z6136,Z1970,Z1970⟩,⟨Z2780,Z7495,Z2780,Z2780⟩⟩,⟨⟨Z328,Z4100,Z328,Z328⟩,⟨(R u92 Z1345 92),(R Z5141 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2177,Z6506,Z2177,Z2177⟩,⟨Z2997,Z7667,Z2997,Z2997⟩⟩,⟨⟨(R Z508 u78 78),(R Z4737 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1529,(R Z5382 u84 84),Z1529,Z1529⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3255⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z5662,Z1731,Z1731⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6973 u70 70),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3543⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨Z1165,(R (R Z5077 u78 78) u84 84),Z1165,Z1165⟩,⟨Z2021,Z6202,Z2021,Z2021⟩,⟨(R u120 Z2870 120),Z7535,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4169 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1389 92),(R Z5172 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2226 107),Z6598,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7729,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4760 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5432,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2358 109),Z6826,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z960,(R Z4908 u78 78),Z960,Z960⟩,⟨(R u43 Z1789 43),Z5823,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z7012 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1224 u56 56),(R Z5097 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2060,Z6374,Z2060,Z2060⟩,⟨(R u120 Z2886 120),Z7587,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z398,(R Z4392 u87 87),Z398,Z398⟩,⟨Z1467,Z5211,Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z6646,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3141 109),Z7792,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z676,(R Z4794 u84 84),Z676,Z676⟩,⟨Z1584,Z5493,Z1584,Z1584⟩,⟨Z2482,Z6863,Z2482,Z2482⟩,Z3357⟩,⟨⟨Z1064,Z4932,Z1064,Z1064⟩,⟨Z1870,Z5982,Z1870,Z1870⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7109,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,Z4954,Z1077,Z1077⟩,⟨Z1878,Z6000,Z1878,Z1878⟩,⟨(R u113 Z2708 113),Z7140,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1275,(R (R Z5104 u78 78) u87 87),Z1275,Z1275⟩,⟨(R Z2074 u56 56),Z6394,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2891 120),Z7601,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4452,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1488,(R Z5229 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2270 107),Z6674,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),Z7798,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z696,Z4806,Z696,Z696⟩,⟨Z1590,Z5508,Z1590,Z1590⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨Z1939,(R Z6072 u70 70),Z1939,Z1939⟩,⟨(R u120 Z2762 120),Z7237,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z273,Z4048,Z273,Z273⟩,⟨(R (R Z1328 u18 18) u28 28),(R Z5126 u78 78),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨(R u120 Z2094 120),Z6460,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2979,Z7652,Z2979,Z2979⟩⟩,⟨⟨Z483,Z4648,Z483,Z483⟩,⟨Z1517,(R Z5314 u84 84),Z1517,Z1517⟩,⟨(R u109 Z2313 109),(R Z6724 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3210⟩,⟨⟨(R u16 Z784 16),Z4836,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5587,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6947 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z5064 u78 78),Z1154,Z1154⟩,⟨Z1990,Z6156,Z1990,Z1990⟩,⟨Z2804,Z7505,Z2804,Z2804⟩⟩,⟨⟨Z344,(R Z4132 u78 78),Z344,Z344⟩,⟨(R u82 Z1350 82),(R Z5157 u78 78),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7678,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4746,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1534 32),(R Z5391 u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2331 45),Z6810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩,⟨⟨(R u82 Z928 82),Z4887,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1768,Z5723,Z1768,Z1768⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z6984 u70 70),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3553⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z1172,(R (R Z5083 u78 78) u84 84),Z1172,Z1172⟩,⟨Z2043,Z6218,Z2043,Z2043⟩,⟨(R u120 Z2875 120),Z7545,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z365,(R Z4188 u78 78),Z365,Z365⟩,⟨(R u92 Z1395 92),(R Z5181 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2232 107),Z6610,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7777,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4767 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1573 32),Z5449,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6850,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z4914 u78 78),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u107 Z1828 107),Z5845,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z7023 u70 70),Z2628,Z2628⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1093 u81 81),(R Z4967 u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1884,Z6012,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7157,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R (R Z5109 u78 78) u87 87),Z1283,Z1283⟩,⟨(R u120 Z2081 120),Z6404,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2934 113),Z7607,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z5236,Z1494,Z1494⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6694,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3173,Z7810,Z3173,Z3173⟩⟩,⟨⟨Z761,(R Z4813 u87 87),Z761,Z761⟩,⟨Z1611,(R Z5531 u87 87),Z1611,Z1611⟩,⟨(R u49 Z2502 49),Z6880,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,Z5031,Z1125,Z1125⟩,⟨Z1955,(R Z6084 u70 70),Z1955,Z1955⟩,⟨(R u120 Z2771 120),Z7264,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z309,Z4064,Z309,Z309⟩,⟨(R u92 (R u82 Z1335 82) 92),(R Z5131 u78 78),(R u92 (R u82 Z1335 82) 92),(R u92 (R u82 Z1335 82) 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6476,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),Z7656,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z489,Z4672,Z489,Z489⟩,⟨(R u32 Z1521 32),(R Z5322 u84 84),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2317 109),Z6739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩,⟨⟨(R u16 Z790 16),Z4853,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5606,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2525 49),(R Z6959 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R Z5068 u78 78),Z1158,Z1158⟩,⟨(R Z1994 u70 70),Z6168,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2816 120),Z7511,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4148 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1371,(R Z5163 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z6582,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),Z7699,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4752 u78 78) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1544,(R Z5417 u84 84),Z1544,Z1544⟩,⟨(R u45 Z2335 45),Z6815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u32 Z3274 32)⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u84 84),Z4893,(R (R u82 (R Z932 u81 81) 82) u84 84),(R (R u82 (R Z932 u81 81) 82) u84 84)⟩,⟨Z1775,Z5746,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R Z7002 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3561⟩⟩,⟨⟨⟨Z174,Z3842,Z174,Z174⟩,⟨(R u32 Z1203 32),(R Z5089 u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2048,Z6350,Z2048,Z2048⟩,⟨(R u120 Z2879 120),Z7563,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z369,(R (R Z4259 u84 84) u87 87),Z369,Z369⟩,⟨Z1412,(R Z5192 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z6624,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,Z7783,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z637 45),Z4778,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u32 Z1577 32),Z5473,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6854,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨Z999,(R Z4920 u78 78),Z999,Z999⟩,⟨Z1850,Z5868,Z1850,Z1850⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7029 u70 70),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z4980,Z1098,Z1098⟩,⟨Z1888,Z6026,Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7206,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,(R Z3980 u78 78),Z262,Z262⟩,⟨(R Z1302 u81 81),(R Z5115 u78 78),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2086,Z6420,Z2086,Z2086⟩,⟨Z2952,Z7613,Z2952,Z2952⟩⟩,⟨⟨Z463,Z4552,Z463,Z463⟩,⟨Z1499,Z5257,Z1499,Z1499⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6702,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3197,Z7823,Z3197,Z3197⟩⟩,⟨⟨(R Z774 u80 80),(R Z4824 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5541 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2508 113),(R Z6892 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1134 82),Z5049,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1962,Z6102,Z1962,Z1962⟩,⟨(R u120 Z2775 120),Z7489,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z320,Z4080,Z320,Z320⟩,⟨(R u82 Z1341 82),(R Z5137 u78 78),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2155,Z6492,Z2155,Z2155⟩,⟨Z2989,Z7660,Z2989,Z2989⟩⟩,⟨⟨Z505,Z4732,Z505,Z505⟩,⟨Z1526,(R (R Z5335 u84 84) u87 87),Z1526,Z1526⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3241⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4871,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5645,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6966 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3539⟩⟩,⟨⟨⟨Z151,Z3799,Z151,Z151⟩,⟨Z1162,(R (R (R Z5074 u78 78) u84 84) u87 87),Z1162,Z1162⟩,⟨Z2017,Z6190,Z2017,Z2017⟩,⟨(R Z2839 u87 87),Z7532,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4163 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1385 u28 28),(R Z5167 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2223 43),Z6594,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7705,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4756 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1563,(R Z5425 u87 87),Z1563,Z1563⟩,⟨(R u45 Z2339 45),Z6823,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z957,(R (R Z4905 u78 78) u84 84),Z957,Z957⟩,⟨Z1781,Z5809,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7006 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3570⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R u32 Z1212 32),(R Z5094 u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2053,Z6368,Z2053,Z2053⟩,⟨(R u120 Z2883 120),Z7577,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z385,(R Z4376 u87 87),Z385,Z385⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5200 u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2241 107),Z6634,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),Z7788,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4784 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 Z1581 32),Z5487,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,Z3351⟩,⟨⟨Z1042,Z4928,Z1042,Z1042⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨(R u124 Z2662 124),Z7083,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3688,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨(R u109 Z1924 109),(R Z6058 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2755 u56 56),Z7226,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z269,Z4008,Z269,Z269⟩,⟨Z1313,(R Z5120 u78 78),Z1313,Z1313⟩,⟨Z2090,Z6440,Z2090,Z2090⟩,⟨(R u124 Z2973 124),Z7629,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z474,Z4616,Z474,Z474⟩,⟨Z1513,Z5287,Z1513,Z1513⟩,⟨(R u45 Z2309 45),(R Z6717 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3206,Z7843,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z779 16),Z4830,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1624 u87 87),(R Z5572 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2513 113),(R Z6905 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1150,(R (R Z5059 u78 78) u87 87),Z1150,Z1150⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨Z2785,Z7496,Z2785,Z2785⟩⟩,⟨⟨Z331,Z4104,Z331,Z331⟩,⟨(R u92 Z1346 92),(R Z5142 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨Z2999,Z7668,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4742,Z509,Z509⟩,⟨(R u32 Z1530 32),(R Z5383 u84 84),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2327 109),Z6798,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4878,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z5672,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R Z6976 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1166,(R (R Z5079 u78 78) u84 84),Z1166,Z1166⟩,⟨Z2022,Z6204,Z2022,Z2022⟩,⟨(R u120 Z2871 120),Z7536,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z359,(R Z4171 u78 78),Z359,Z359⟩,⟨(R u92 Z1390 92),(R Z5173 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2227 107),Z6599,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7772,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4761 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5435,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2360 109),Z6827,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z962,(R Z4909 u78 78),Z962,Z962⟩,⟨(R u107 Z1815 107),Z5830,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7015 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3577⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u120 Z1243 120),(R Z5100 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2062,Z6382,Z2062,Z2062⟩,⟨(R u120 Z2887 120),Z7597,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4404 u87 87),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1468,Z5217,Z1468,Z1468⟩,⟨(R u43 Z2247 43),Z6650,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),Z7793,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4797 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨(R Z2483 u80 80),Z6865,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3359⟩,⟨⟨Z1065,(R Z4937 u84 84),Z1065,Z1065⟩,⟨Z1873,Z5984,Z1873,Z1873⟩,⟨Z2681,Z7119,Z2681,Z2681⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27567 ok27567)
