import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25121 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 209815) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 58030741) (lf 12528184224798) (lf 58030741) (lf 58030741)) (node (lf 16255314473) (lf 29982017604) (lf 16255314473) (lf 16255314473)) (node (lf 111303) (lf 14318389207096) (lf 111303) (lf 111303))) (node (node (lf 13764332424324) (lf 203069) (lf 13764332424324) (lf 13764332424324)) (node (lf 25144679083) (lf 11980307455020) (lf 25144679083) (lf 25144679083)) (node (lf 8471211567) (lf 13078747970568) (lf 8471211567) (lf 8471211567)) (node (lf 54887) (lf 16793902049348) (lf 54887) (lf 54887))) (node (node (lf 2285640201) (lf 51167272) (lf 2285640201) (lf 2285640201)) (node (lf 14914706987) (lf 13768892911674) (lf 14914706987) (lf 14914706987)) (node (lf 27030030985) (lf 6204150601765900) (lf 27030030985) (lf 27030030985)) (node (lf 15195216429) (lf 8316455798995000) (lf 15195216429) (lf 15195216429))) (node (node (lf 8139287) (lf 14038133151760) (lf 8139287) (lf 8139287)) (node (lf 5514450355327091730) (lf 16521161138260) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164252632262) (lf 12941312161812) (lf 8389164252632262) (lf 8389164252632262)) (lf 6705727369733253172))) (node (node (node (lf 5509637) (lf 202005) (lf 5509637) (lf 5509637)) (node (lf 25677872783) (lf 14177451154462) (lf 25677872783) (lf 25677872783)) (node (lf 8471209515) (lf 14526162962482) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 13079023746086) (lf 25473561) (lf 25473561))) (node (node (lf 72205) (lf 212301) (lf 72205) (lf 72205)) (node (lf 8199099917) (lf 16516057694254) (lf 8199099917) (lf 8199099917)) (node (lf 25684438174) (lf 8597649457442824) (lf 25684438174) (lf 25684438174)) (node (lf 121573) (lf 7331290957248550) (lf 121573) (lf 121573))) (node (node (lf 21647138445) (lf 51182716) (lf 21647138445) (lf 21647138445)) (node (lf 25681548967) (lf 27405621312) (lf 25681548967) (lf 25681548967)) (node (lf 53843595) (lf 6909074999375884) (lf 53843595) (lf 53843595)) (node (lf 16524543891628) (lf 8390123615475772) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9855475836790792) (lf 10878103600152) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15717393941) (lf 28361955340) (lf 15717393941) (lf 15717393941)) (node (lf 15187876425) (lf 6908801195208724) (lf 15187876425) (lf 15187876425)) (lf 65400565))) (node (node (node (lf 69127) (lf 207143) (lf 69127) (lf 69127)) (node (lf 26147) (lf 27400366120) (lf 26147) (lf 26147)) (node (lf 25145726619) (lf 16799283079276) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 12942926968880) (lf 113355) (lf 113355))) (node (node (lf 53811845) (lf 213345) (lf 53811845) (lf 53811845)) (node (lf 31855040165) (lf 28476211252) (lf 31855040165) (lf 31855040165)) (node (lf 104131) (lf 6624438924614668) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 8317003675764778) (lf 62770855) (lf 62770855))) (node (node (lf 28093784713) (lf 19360403472) (lf 28093784713) (lf 28093784713)) (node (lf 6589012521) (lf 33317503040) (lf 6589012521) (lf 6589012521)) (node (lf 31864494795) (lf 12254115816462) (lf 31864494795) (lf 31864494795)) (lf 15195757105)) (node (node (lf 29167530633) (lf 12527362665496) (lf 29167530633) (lf 29167530633)) (node (lf 5588619561984085014) (lf 15349715073044) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32401365649) (lf 26349748292) (lf 32401365649) (lf 32401365649)) (lf 32828013))) (node (node (node (lf 9808650761) (lf 199987) (lf 9808650761) (lf 9808650761)) (node (lf 31052357287) (lf 33062952) (lf 31052357287) (lf 31052357287)) (node (lf 11122667829094444) (lf 6906325683415048) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 32817757) (lf 14318390255672) (lf 32817757) (lf 32817757))) (node (node (lf 27824824975) (lf 218023) (lf 27824824975) (lf 27824824975)) (node (lf 8316454742348940) (lf 14043220836406) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8036632797480068) (lf 13490529011724) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28628523) (lf 8597929704060976) (lf 28628523) (lf 28628523))) (node (node (lf 7400970914441363) (lf 14175560040464) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5478632320136138768) (lf 17069306867784) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8318657665534092) (lf 8316450161850382) (lf 8318657665534092) (lf 8318657665534092)) (lf 32303731)) (node (node (lf 49102491) (lf 20434173976) (lf 49102491) (lf 49102491)) (node (lf 8668436978551958) (lf 32804520052) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32939281045) (lf 16240655521834) (lf 32939281045) (lf 32939281045)) (lf 33342017)))) (node (node (node (node (lf 83589) (lf 208137) (lf 83589) (lf 83589)) (node (lf 15143559836820) (lf 21231599646) (lf 15143559836820) (lf 15143559836820)) (node (lf 16257413657) (lf 32804522100) (lf 16257413657) (lf 16257413657)) (node (lf 126675) (lf 14318926078012) (lf 126675) (lf 126675))) (node (node (lf 11278859) (lf 215361) (lf 11278859) (lf 11278859)) (node (lf 31590275755) (lf 23118004268) (lf 31590275755) (lf 31590275755)) (node (lf 17062196783) (lf 6626087655197704) (lf 17062196783) (lf 17062196783)) (node (lf 124645) (lf 16386953895020) (lf 124645) (lf 124645))) (node (node (lf 10876100105) (lf 32263430208) (lf 10876100105) (lf 10876100105)) (node (lf 14910508559) (lf 24997052474) (lf 14910508559) (lf 14910508559)) (node (lf 28104297097) (lf 8315212942824460) (lf 28104297097) (lf 28104297097)) (node (lf 6561189211801688108) (lf 8598068216757304) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14433815) (lf 14587881629712) (lf 14433815) (lf 14433815)) (node (lf 32664022707) (lf 32245342304) (lf 32664022707) (lf 32664022707)) (node (lf 8389164117101710) (lf 16239847069716) (lf 8389164117101710) (lf 8389164117101710)) (lf 33350345940))) (node (node (node (lf 18098693) (lf 214297) (lf 18098693) (lf 18098693)) (node (lf 7821947101064334) (lf 16513913380894) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5660817894048289818) (lf 14526165583932) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 12117487935530) (lf 56994457) (lf 56994457))) (node (node (lf 9434640309819908) (lf 221519) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 14645748269) (lf 14179591298094) (lf 14645748269) (lf 14645748269)) (node (lf 17071677) (lf 8386818101245960) (lf 17071677) (lf 17071677)) (node (lf 64346853) (lf 8316590822030374) (lf 64346853) (lf 64346853))) (node (node (lf 23794622089) (lf 10464712994832) (lf 23794622089) (lf 23794622089)) (node (lf 32128196267) (lf 27413485632) (lf 32128196267) (lf 32128196267)) (node (lf 8247326714725514) (lf 8597924872222732) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6597218146260130862) (lf 8601230118017086) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 9857679021583368) (lf 14039194292248) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 15719492117) (lf 14523737072652) (lf 15719492117) (lf 15719492117)) (node (lf 15187876369) (lf 8316450967156756) (lf 15187876369) (lf 15187876369)) (lf 65399481))) (node (node (node (lf 37556871) (lf 203051) (lf 37556871) (lf 37556871)) (node (lf 91811) (lf 17066889341992) (lf 91811) (lf 91811)) (node (lf 8809175004832922) (lf 11288820324360) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114379) (lf 16241461876784) (lf 114379) (lf 114379))) (node (node (lf 6316368399) (lf 220075) (lf 6316368399) (lf 6316368399)) (node (lf 25413638821) (lf 33062964) (lf 25413638821) (lf 25413638821)) (node (lf 5840189336398889988) (lf 6202638773266444) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 63295177) (lf 6626917657633840) (lf 63295177) (lf 63295177))) (node (node (lf 7329364009621640) (lf 11976533105680) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 6589010449) (lf 32245342272) (lf 6589010449) (lf 6589010449)) (node (lf 31863445133) (lf 16239845496846) (lf 31863445133) (lf 31863445133)) (lf 63299309)) (node (node (lf 7610840062175368) (lf 13764315349016) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 33200369331) (lf 58542240) (lf 33200369331) (lf 33200369331)) (node (lf 43603) (lf 32792199284) (lf 43603) (lf 43603)) (lf 16807942717))) (node (node (node (lf 4758337232222555140) (lf 208179) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15829951136902) (lf 16520084232232) (lf 15829951136902) (lf 15829951136902)) (node (lf 49640620) (lf 22053720072) (lf 49640620) (lf 49640620)) (node (lf 58043085) (lf 13081976536124) (lf 58043085) (lf 58043085))) (node (node (lf 27829018251) (lf 209269) (lf 27829018251) (lf 27829018251)) (node (lf 6589011495) (lf 24460689462) (lf 6589011495) (lf 6589011495)) (node (lf 52792967) (lf 11704359474188) (lf 52792967) (lf 52792967)) (node (lf 65919723) (lf 7331842055243824) (lf 65919723) (lf 65919723))) (node (node (lf 11422413333) (lf 17061789073424) (lf 11422413333) (lf 11422413333)) (node (lf 5480322201191731216) (lf 14595942033484) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 6020685853485732934) (lf 11428946791444) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 64349875)) (node (node (lf 49627803) (lf 21223198750) (lf 49627803) (lf 49627803)) (node (lf 7664855593) (lf 29975201834) (lf 7664855593) (lf 7664855593)) (node (lf 8599858840176788) (lf 12942925920304) (lf 8599858840176788) (lf 8599858840176788)) (lf 32825921)))) (node (node (node (node (lf 83591) (lf 208141) (lf 83591) (lf 83591)) (node (lf 81439) (lf 13765126950942) (lf 81439) (lf 81439)) (node (lf 65106614) (lf 14523744937002) (lf 65106614) (lf 65106614)) (node (lf 102039) (lf 16245755795536) (lf 102039) (lf 102039))) (node (node (lf 40704651) (lf 198981) (lf 40704651) (lf 40704651)) (node (lf 8245948290520738) (lf 14042147088430) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17062194719) (lf 6626774849970184) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 6626778876502054) (lf 124647) (lf 124647))) (node (node (lf 10884489741) (lf 51181632) (lf 10884489741) (lf 10884489741)) (node (lf 25682075307) (lf 14045636759616) (lf 25682075307) (lf 25682075307)) (node (lf 56992457) (lf 6908250365648908) (lf 56992457) (lf 56992457)) (node (lf 32408721069) (lf 8316593774820412) (lf 32408721069) (lf 32408721069))) (node (node (lf 48050839) (lf 19360432144) (lf 48050839) (lf 48050839)) (node (lf 16654588003474) (lf 32245348464) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187877453) (lf 6204151675507732) (lf 15187877453) (lf 15187877453)) (lf 33353271))) (node (node (node (lf 51712645) (lf 213279) (lf 51712645) (lf 51712645)) (node (lf 7824008685366414) (lf 23110637608) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33738816187) (lf 16795921606716) (lf 33738816187) (lf 33738816187)) (node (lf 47691) (lf 13079560617002) (lf 47691) (lf 47691))) (node (node (lf 45423243) (lf 217429) (lf 45423243) (lf 45423243)) (node (lf 10562741395806762) (lf 23386978350) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 17070649) (lf 8598061774306312) (lf 17070649) (lf 17070649)) (node (lf 64342693) (lf 8315629286219818) (lf 64342693) (lf 64342693))) (node (node (lf 28097979023) (lf 10877037722640) (lf 28097979023) (lf 28097979023)) (node (lf 32128196239) (lf 17070110579776) (lf 32128196239) (lf 32128196239)) (node (lf 10891856397) (lf 8601223407130636) (lf 10891856397) (lf 10891856397)) (lf 32409245359)) (node (node (lf 21649239689) (lf 20433621016) (lf 21649239689) (lf 21649239689)) (node (lf 10844766130432532) (lf 16246153205772) (lf 10844766130432532) (lf 10844766130432532)) (node (lf 6056784125626454032) (lf 8601361919826964) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 128635))) (node (node (node (lf 39657095) (lf 216365) (lf 39657095) (lf 39657095)) (node (lf 30644978820) (lf 26862452776) (lf 30644978820) (lf 30644978820)) (node (lf 96829) (lf 11014210853896) (lf 96829) (lf 96829)) (node (lf 128723) (lf 13080634358834) (lf 128723) (lf 128723))) (node (node (lf 4866635141830415366) (lf 200045) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31859237549) (lf 17070915889204) (lf 31859237549) (lf 31859237549)) (node (lf 30791799493) (lf 8313701114325004) (lf 30791799493) (lf 30791799493)) (node (lf 65397449) (lf 6627329974497328) (lf 65397449) (lf 65397449))) (node (node (lf 7330465535301768) (lf 11976549358608) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 15179471401) (lf 7262026287585352) (lf 15179471401) (lf 15179471401)) (node (lf 31867640517) (lf 7330050785432590) (lf 31867640517) (lf 31867640517)) (lf 63299249)) (node (node (lf 7612490269927560) (lf 20434157592) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 33200369319) (lf 28368257080) (lf 33200369319) (lf 33200369319)) (node (lf 108179) (lf 13491339560998) (lf 108179) (lf 108179)) (lf 33356409))) (node (node (node (lf 27017941639) (lf 220469) (lf 27017941639) (lf 27017941639)) (node (lf 7661178377) (lf 27681922088) (lf 7661178377) (lf 7661178377)) (node (lf 8740697631) (lf 12940772145160) (lf 8740697631) (lf 8740697631)) (node (lf 48719) (lf 16380511444028) (lf 48719) (lf 48719))) (node (node (lf 27829026447) (lf 201607) (lf 27829026447) (lf 27829026447)) (node (lf 8468586023) (lf 13768878751802) (lf 8468586023) (lf 8468586023)) (node (lf 8106588688450694) (lf 12941310064652) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 8599304093605936) (lf 62772939) (lf 62772939))) (node (node (lf 40184467) (lf 7261743893483536) (lf 40184467) (lf 40184467)) (node (lf 32392960657) (lf 14596210993230) (lf 32392960657) (lf 32392960657)) (node (lf 6020685853350202382) (lf 12940775290900) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 125557)) (node (node (lf 42281613) (lf 6415534129699870) (lf 42281613) (lf 42281613)) (node (lf 16257413687) (lf 29977298994) (lf 16257413687) (lf 16257413687)) (node (lf 45591) (lf 16241460828208) (lf 45591) (lf 45591)) (lf 197891)))) (node (node (node (node (lf 99979) (lf 213265) (lf 99979) (lf 99979)) (node (lf 10069198377856014) (lf 8458289310373918) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 65106584) (lf 16246161070122) (lf 65106584) (lf 65106584)) (node (lf 25473621) (lf 12116951064614) (lf 25473621) (lf 25473621))) (node (node (lf 53288587) (lf 211273) (lf 53288587) (lf 53288587)) (node (lf 88621) (lf 12805193364526) (lf 88621) (lf 88621)) (node (lf 25684696735) (lf 7330599735944200) (lf 25684696735) (lf 25684696735)) (node (lf 8530729332999330) (lf 6627328632320038) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 9575653213215756) (lf 51181664) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 23802498703) (lf 17069305270336) (lf 23802498703) (lf 23802498703)) (node (lf 104011) (lf 6697281570497548) (lf 104011) (lf 104011)) (node (lf 16524545476812) (lf 8387374836385852) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 48053911) (lf 17061790150672) (lf 48053911) (lf 48053911)) (node (lf 7664330261) (lf 14522662278152) (lf 7664330261) (lf 7664330261)) (node (lf 10892382737) (lf 6697145205284884) (lf 10892382737) (lf 10892382737)) (lf 64874167))) (node (node (node (lf 43330181) (lf 220447) (lf 43330181) (lf 43330181)) (node (lf 42283665) (lf 14179586563112) (lf 42283665) (lf 42283665)) (node (lf 33738290859) (lf 14527778299972) (lf 33738290859) (lf 33738290859)) (node (lf 63003) (lf 16378095524906) (lf 63003) (lf 63003))) (node (node (lf 45425293) (lf 212315) (lf 45425293) (lf 45425293)) (node (lf 23801976461) (lf 24981304372) (lf 23801976461) (lf 23801976461)) (node (lf 35395) (lf 8599298724896776) (lf 35395) (lf 35395)) (node (lf 126695) (lf 8316453919946794) (lf 126695) (lf 126695))) (node (node (lf 23798817421) (lf 14587878461456) (lf 23798817421) (lf 23798817421)) (node (lf 8386960926004366) (lf 17070915889216) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283113540) (lf 14315163262990) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 16455422287022)) (node (node (lf 24872563349) (lf 14588952209432) (lf 24872563349) (lf 24872563349)) (node (lf 8470160935) (lf 28363008020) (lf 8470160935) (lf 8470160935)) (node (lf 32401366729) (lf 23933829170) (lf 32401366729) (lf 32401366729)) (lf 65922747))) (node (node (node (lf 52252295) (lf 198961) (lf 52252295) (lf 52252295)) (node (lf 5298136284355380230) (lf 25198632) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16793237045) (lf 11289894070280) (lf 16793237045) (lf 16793237045)) (node (lf 128667) (lf 16791486130226) (lf 128667) (lf 128667))) (node (node (lf 21378702983) (lf 197999) (lf 21378702983) (lf 21378702983)) (node (lf 31859235469) (lf 33079348) (lf 31859235469) (lf 31859235469)) (node (lf 8036632798268098) (lf 12116139466764) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33349029064) (lf 6909079831214128) (lf 33349029064) (lf 33349029064))) (node (node (lf 39660179) (lf 19360409616) (lf 39660179) (lf 39660179)) (node (lf 8737018385) (lf 8458432386473032) (lf 8737018385) (lf 8737018385)) (node (lf 8318658068976836) (lf 6627325411094542) (lf 8318658068976836) (lf 8318658068976836)) (lf 32408707761)) (node (node (lf 79499) (lf 14039199553560) (lf 79499) (lf 79499)) (node (lf 6697699689188502) (lf 28371402820) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128138514200037396) (lf 16789874468902) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33354337))) (node (node (node (lf 27017945737) (lf 219447) (lf 27017945737) (lf 27017945737)) (node (lf 5370334616419582986) (lf 33079336) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062723127) (lf 11704358425608) (lf 17062723127) (lf 17062723127)) (node (lf 114335) (lf 16793096742974) (lf 114335) (lf 114335))) (node (node (lf 7259959083474570) (lf 215421) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14911036943) (lf 17067426218042) (lf 14911036943) (lf 14911036943)) (node (lf 5911824443228325896) (lf 16239844972556) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8812479994762410) (lf 7331430006815794) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28628560517) (lf 13763255242768) (lf 28628560517) (lf 28628560517)) (node (lf 32258743440) (lf 17070112174158) (lf 32258743440) (lf 32258743440)) (node (lf 32132404935) (lf 11704361571348) (lf 32132404935) (lf 32132404935)) (lf 16807930421)) (node (node (lf 58016397) (lf 11978428406814) (lf 58016397) (lf 58016397)) (node (lf 8739121705) (lf 29979920444) (lf 8739121705) (lf 8739121705)) (node (lf 36375) (lf 13080633310258) (lf 36375) (lf 36375)) (lf 203659))))) (node (node (node (node (node (lf 69253) (lf 222127) (lf 69253) (lf 69253)) (node (lf 58030733) (lf 12803045880862) (lf 58030733) (lf 58030733)) (node (lf 16255314457) (lf 29985163344) (lf 16255314457) (lf 16255314457)) (node (lf 126681) (lf 16792290388024) (lf 126681) (lf 126681))) (node (node (lf 13764334260870) (lf 209815) (lf 13764334260870) (lf 13764334260870)) (node (lf 23533541003) (lf 23110647852) (lf 23533541003) (lf 23533541003)) (node (lf 8471211551) (lf 14315698561032) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 16245756844112) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6581132813) (lf 51181608) (lf 6581132813) (lf 6581132813)) (node (lf 14910510607) (lf 14181209775162) (lf 14910510607) (lf 14910510607)) (node (lf 54891207) (lf 6626363069977612) (lf 54891207) (lf 54891207)) (node (lf 16805829165) (lf 8386824543696952) (lf 16805829165) (lf 16805829165))) (node (node (lf 14430743) (lf 14038133676048) (lf 14430743) (lf 14430743)) (node (lf 5516420680164066322) (lf 17070917480532) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 7825252091006094) (lf 13078751116308) (lf 7825252091006094) (lf 7825252091006094)) (lf 33484564181))) (node (node (node (lf 18092549) (lf 206101) (lf 18092549) (lf 18092549)) (node (lf 21381328527) (lf 17063668138014) (lf 21381328527) (lf 21381328527)) (node (lf 5658706694147429402) (lf 16246163167282) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23368217) (lf 14315974336550) (lf 23368217) (lf 23368217))) (node (node (lf 10346570253) (lf 216397) (lf 10346570253) (lf 10346570253)) (node (lf 14645746219) (lf 23386423342) (lf 14645746219) (lf 14645746219)) (node (lf 25684434078) (lf 6909074462504968) (lf 25684434078) (lf 25684434078)) (node (lf 125669) (lf 8316453383075878) (lf 125669) (lf 125669))) (node (node (lf 23794622093) (lf 10464704606224) (lf 23794622093) (lf 23794622093)) (node (lf 23533014671) (lf 16520084232256) (lf 23533014671) (lf 23533014671)) (node (lf 61710027) (lf 7331287467587596) (lf 61710027) (lf 61710027)) (node (lf 122479) (lf 8601229849581628) (lf 122479) (lf 122479))) (node (node (lf 9857674860046344) (lf 20414746648) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8202250773) (lf 28363003916) (lf 8202250773) (lf 8202250773)) (node (lf 10891858449) (lf 8316176089247764) (lf 10891858449) (lf 10891858449)) (lf 33485089465))) (node (node (node (lf 3936775) (lf 208167) (lf 3936775) (lf 3936775)) (node (lf 84643) (lf 33317480488) (lf 84643) (lf 84643)) (node (lf 33737762475) (lf 5005819820644360) (lf 33737762475) (lf 33737762475)) (node (lf 128733) (lf 13080365923376) (lf 128733) (lf 128733))) (node (node (lf 53828237) (lf 215393) (lf 53828237) (lf 53828237)) (node (lf 25412589197) (lf 25198644) (lf 25412589197) (lf 25412589197)) (node (lf 100933) (lf 7328126371634188) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 8601227433662506) (lf 64868007) (lf 64868007))) (node (node (lf 28097979017) (lf 7189451003418640) (lf 28097979017) (lf 28097979017)) (node (lf 8737021485) (lf 32555072) (lf 8737021485) (lf 8737021485)) (node (lf 28105348749) (lf 12666432679950) (lf 28105348749) (lf 28105348749)) (lf 29679153)) (node (node (lf 29173826201) (lf 12527371054104) (lf 29173826201) (lf 29173826201)) (node (lf 25684176563) (lf 14526155098132) (lf 25684176563) (lf 25684176563)) (node (lf 32401363601) (lf 27960361040) (lf 32401363601) (lf 32401363601)) (lf 32827965))) (node (node (node (lf 9808654857) (lf 202035) (lf 9808654857) (lf 9808654857)) (node (lf 12530342511750) (lf 14595394670632) (lf 12530342511750) (lf 12530342511750)) (node (lf 11126790997698604) (lf 7328538151626760) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 24422989) (lf 16242535618616) (lf 24422989) (lf 24422989))) (node (node (lf 27829019279) (lf 199029) (lf 27829019279) (lf 27829019279)) (node (lf 8316454338906252) (lf 24452825142) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 101959) (lf 14315162738700) (lf 101959) (lf 101959)) (node (lf 29152811) (lf 6909217270168624) (lf 29152811) (lf 29152811))) (node (node (lf 76309) (lf 14587878473744) (lf 76309) (lf 76309)) (node (lf 5480322201191733288) (lf 26876639304) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 8318658068973708) (lf 8386818906552334) (lf 8318658068973708) (lf 8318658068973708)) (lf 30729779)) (node (node (lf 49100435) (lf 20434188312) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 32807665780) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530564) (lf 16378094476330) (lf 8600134121530564) (lf 8600134121530564)) (lf 32830049)))) (node (node (node (node (lf 99973) (lf 198925) (lf 99973) (lf 99973)) (node (lf 15143559836812) (lf 17063668121630) (lf 15143559836812) (lf 15143559836812)) (node (lf 16255308313) (lf 32807667828) (lf 16255308313) (lf 16255308313)) (node (lf 108183) (lf 16243071440956) (lf 108183) (lf 108183))) (node (node (lf 11279883) (lf 217409) (lf 11279883) (lf 11279883)) (node (lf 25144678027) (lf 23118528556) (lf 25144678027) (lf 25144678027)) (node (lf 17062196767) (lf 7329775102217224) (lf 17062196767) (lf 17062196767)) (node (lf 117443) (lf 16799270758508) (lf 117443) (lf 117443))) (node (node (lf 10884489743) (lf 32538659) (lf 10884489743) (lf 10884489743)) (node (lf 14914706959) (lf 24997576762) (lf 14914706959) (lf 14914706959)) (node (lf 56988357) (lf 8596687921632268) (lf 56988357) (lf 56988357)) (node (lf 6561611424266754092) (lf 8601229312710712) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 40185491) (lf 14587888969744) (lf 40185491) (lf 40185491)) (node (lf 32662972051) (lf 33318563936) (lf 32662972051) (lf 32662972051)) (node (lf 107089) (lf 16789602887700) (lf 107089) (lf 107089)) (lf 17075377129684))) (node (node (node (lf 37032581) (lf 217369) (lf 37032581) (lf 37032581)) (node (lf 7824008820896918) (lf 17063669198878) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5660817893911712794) (lf 15350799304764) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65385161) (lf 12254926890026) (lf 65385161) (lf 65385161))) (node (node (lf 38083211) (lf 203089) (lf 38083211) (lf 38083211)) (node (lf 14642600461) (lf 14179599162414) (lf 14642600461) (lf 14642600461)) (node (lf 17071673) (lf 8597924335351816) (lf 17071673) (lf 17071673)) (node (lf 62245573) (lf 8598065800838182) (lf 62245573) (lf 62245573))) (node (node (lf 28089589385) (lf 10464720334864) (lf 28089589385) (lf 28089589385)) (node (lf 32123999887) (lf 14596199980096) (lf 32123999887) (lf 32123999887)) (node (lf 105037) (lf 8316587332369420) (lf 105037) (lf 105037)) (node (lf 6597710796860988462) (lf 8601367556971582) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 9857679021582344) (lf 14588952203288) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 10840917302076436) (lf 14525079255052) (lf 10840917302076436) (lf 10840917302076436)) (node (lf 13040390673) (lf 6909213512072212) (lf 13040390673) (lf 13040390673)) (lf 33484550841))) (node (node (node (lf 39654023) (lf 204075) (lf 39654023) (lf 39654023)) (node (lf 23128786052) (lf 24981304360) (lf 23128786052) (lf 23128786052)) (node (lf 8809175004828826) (lf 6202088480577544) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128735) (lf 16791217694768) (lf 128735) (lf 128735))) (node (node (lf 10611335695) (lf 221537) (lf 10611335695) (lf 10611335695)) (node (lf 23801973389) (lf 26876088372) (lf 23801973389) (lf 23801973389)) (node (lf 5840189336935760900) (lf 6484113752074252) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65392329) (lf 6697286402335792) (lf 65392329) (lf 65392329))) (node (node (lf 7330463521249416) (lf 7189588442373136) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8737021457) (lf 33318563904) (lf 8737021457) (lf 8737021457)) (node (lf 31864494789) (lf 16789601314830) (lf 31864494789) (lf 31864494789)) (lf 32409246417)) (node (node (lf 7612490269928596) (lf 20426293272) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25684176551) (lf 28366159920) (lf 25684176551) (lf 25684176551)) (node (lf 109267) (lf 11704633152550) (lf 109267) (lf 109267)) (lf 6849877879488034876))) (node (node (node (lf 4758337233296296964) (lf 212277) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8104935922943110) (lf 27412961320) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 97855) (lf 12116138418184) (lf 97855) (lf 97855)) (node (lf 113365) (lf 13494293399612) (lf 113365) (lf 113365))) (node (node (lf 23529856647) (lf 203659) (lf 23529856647) (lf 23529856647)) (node (lf 8468586027) (lf 24460181558) (lf 8468586027) (lf 8468586027)) (node (lf 60661447) (lf 12116676337676) (lf 60661447) (lf 60661447)) (node (lf 62248651) (lf 8317004481071152) (lf 62248651) (lf 62248651))) (node (node (lf 4974933052512019460) (lf 19359891472) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 23802501777) (lf 27412971596) (lf 23802501777) (lf 23802501777)) (node (lf 6020121941324106766) (lf 12116141563924) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 64874163)) (node (node (lf 40708749) (lf 14177439076382) (lf 40708749) (lf 40708749)) (node (lf 7664855577) (lf 28366161968) (lf 7664855577) (lf 7664855577)) (node (lf 8600133718083732) (lf 13080364874800) (lf 8600133718083732) (lf 8600133718083732)) (lf 32817729)))) (node (node (node (node (lf 99975) (lf 206095) (lf 99975) (lf 99975)) (node (lf 10069194215795726) (lf 8458014432464926) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33334586520) (lf 14524550246442) (lf 33334586520) (lf 33334586520)) (node (lf 126615) (lf 16386952846444) (lf 126615) (lf 126615))) (node (node (lf 44898955) (lf 202053) (lf 44898955) (lf 44898955)) (node (lf 8245123388097674) (lf 23386417198) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17062190623) (lf 6697143594672136) (lf 17062190623) (lf 17062190623)) (node (lf 124651) (lf 6697147621204006) (lf 124651) (lf 124651))) (node (node (lf 10884489737) (lf 42794048) (lf 10884489737) (lf 10884489737)) (node (lf 23802500751) (lf 14183076237376) (lf 23802500751) (lf 23802500751)) (node (lf 54891145) (lf 7330462833860620) (lf 54891145) (lf 54891145)) (node (lf 32408718029) (lf 8598068753628220) (lf 32408718029) (lf 32408718029))) (node (node (lf 41758355) (lf 8742236311314448) (lf 41758355) (lf 41758355)) (node (lf 16655124874386) (lf 33319090296) (lf 16655124874386) (lf 16655124874386)) (node (lf 10892384785) (lf 6274932737073172) (lf 10892384785) (lf 10892384785)) (lf 65400563))) (node (node (node (lf 39131781) (lf 215327) (lf 39131781) (lf 39131781)) (node (lf 42286745) (lf 23117977640) (lf 42286745) (lf 42286745)) (node (lf 25416263339) (lf 16797532219452) (lf 25416263339) (lf 25416263339)) (node (lf 47643) (lf 13491877480490) (lf 47643) (lf 47643))) (node (node (lf 53811851) (lf 218453) (lf 53811851) (lf 53811851)) (node (lf 10562741395806732) (lf 24444431412) (lf 10562741395806732) (lf 10562741395806732)) (node (lf 17070641) (lf 7331836686534664) (lf 17070641) (lf 17070641)) (node (lf 60132005) (lf 8597104265027626) (lf 60132005) (lf 60132005))) (node (node (lf 21647137417) (lf 11976528384016) (lf 21647137417) (lf 21647137417)) (node (lf 6697148857535630) (lf 27681397824) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14651005453) (lf 11289895643150) (lf 14651005453) (lf 14651005453)) (lf 32409243343)) (node (node (lf 24872563351) (lf 20434145304) (lf 24872563351) (lf 24872563351)) (node (lf 93751) (lf 16795909023756) (lf 93751) (lf 93751)) (node (lf 28105874121) (lf 22323216422) (lf 28105874121) (lf 28105874121)) (lf 33356411))) (node (node (node (lf 43851399) (lf 213295) (lf 43851399) (lf 43851399)) (node (lf 15691169481860) (lf 27400372264) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740173365) (lf 6202225919532040) (lf 8740173365) (lf 8740173365)) (node (lf 108187) (lf 13492951222322) (lf 108187) (lf 108187))) (node (node (lf 21378702987) (lf 203117) (lf 21378702987) (lf 21378702987)) (node (lf 25412586125) (lf 28486707252) (lf 25412586125) (lf 25412586125)) (node (lf 28641168005) (lf 22053722124) (lf 28641168005) (lf 28641168005)) (node (lf 33349029092) (lf 6697698719199280) (lf 33349029092) (lf 33349029092))) (node (node (lf 6040083) (lf 13763241601040) (lf 6040083) (lf 6040083)) (node (lf 8737020433) (lf 14045642004552) (lf 8737020433) (lf 8737020433)) (node (lf 29715958413) (lf 6486038165872654) (lf 29715958413) (lf 29715958413)) (lf 32409232049)) (node (node (lf 15482395) (lf 7472851201331224) (lf 15482395) (lf 15482395)) (node (lf 25683650215) (lf 29978869816) (lf 25683650215) (lf 25683650215)) (node (lf 109141) (lf 14315973287974) (lf 109141) (lf 109141)) (lf 33356401))) (node (node (node (lf 20573393541) (lf 210231) (lf 20573393541) (lf 20573393541)) (node (lf 7663276553) (lf 28486707240) (lf 7663276553) (lf 7663276553)) (node (lf 17062723131) (lf 13078211099656) (lf 17062723131) (lf 17062723131)) (node (lf 65119) (lf 16792828307516) (lf 65119) (lf 65119))) (node (node (lf 6132957785691270) (lf 211325) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589009423) (lf 14181197185082) (lf 6589009423) (lf 6589009423)) (node (lf 102985) (lf 13078749019148) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 8601228238968880) (lf 62772907) (lf 62772907))) (node (node (lf 55913107) (lf 7472850127589392) (lf 55913107) (lf 55913107)) (node (lf 23802239120) (lf 27681407054) (lf 23802239120) (lf 23802239120)) (node (lf 28105873095) (lf 16239310198804) (lf 28105873095) (lf 28105873095)) (lf 16808995413)) (node (node (lf 49627797) (lf 6556271619103774) (lf 49627797) (lf 49627797)) (node (lf 7664849433) (lf 28368259128) (lf 7664849433) (lf 7664849433)) (node (lf 42567) (lf 16791216646192) (lf 42567) (lf 42567)) (lf 199555)))) (node (node (node (node (lf 6836920372497540) (lf 215313) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 21650814607) (lf 14040012199966) (lf 21650814607) (lf 21650814607)) (node (lf 95803) (lf 16795916888106) (lf 95803) (lf 95803)) (node (lf 23374409) (lf 12254390019110) (lf 23374409) (lf 23374409))) (node (node (lf 44906123) (lf 213321) (lf 44906123) (lf 44906123)) (node (lf 8200149547) (lf 12805209617454) (lf 8200149547) (lf 8200149547)) (node (lf 25683648159) (lf 6627324605788168) (lf 25683648159) (lf 25683648159)) (node (lf 30726757) (lf 8316178505166886) (lf 30726757) (lf 30726757))) (node (node (lf 9575653213215752) (lf 42794080) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32124526247) (lf 26876088384) (lf 32124526247) (lf 32124526247)) (node (lf 20748875) (lf 6627325142659084) (lf 20748875) (lf 20748875)) (node (lf 16524545476780) (lf 8598481070491708) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 48049799) (lf 17061790674960) (lf 48049799) (lf 48049799)) (node (lf 15718443571) (lf 14311926571016) (lf 15718443571) (lf 15718443571)) (node (lf 13040393745) (lf 8315626333429780) (lf 13040393745) (lf 13040393745)) (lf 64868023))) (node (node (node (lf 51718789) (lf 197927) (lf 51718789) (lf 51718789)) (node (lf 21650550928) (lf 23379074088) (lf 21650550928) (lf 21650550928)) (node (lf 25684698795) (lf 16246167885892) (lf 25684698795) (lf 25684698795)) (node (lf 6237280849675981850) (lf 16790412388394) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 53813901) (lf 221531) (lf 53813901) (lf 53813901)) (node (lf 31856089771) (lf 14043757704244) (lf 31856089771) (lf 31856089771)) (node (lf 38467) (lf 11014211902476) (lf 38467) (lf 38467)) (node (lf 118471) (lf 8386822664648746) (lf 118471) (lf 118471))) (node (node (lf 28093784717) (lf 19352539152) (lf 28093784717) (lf 28093784717)) (node (lf 8386960926002318) (lf 28486707264) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 5984022775292528652) (lf 16239308625934) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 123505)) (node (node (lf 24870464137) (lf 20426287128) (lf 24870464137) (lf 24870464137)) (node (lf 5586648824694721558) (lf 29973620756) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 28105872017) (lf 24739135544) (lf 28105872017) (lf 28105872017)) (lf 65918651))) (node (node (node (lf 70153) (lf 201009) (lf 70153) (lf 70153)) (node (lf 5299825134215644166) (lf 32241647656) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740170285) (lf 5991532002289672) (lf 8740170285) (lf 8740170285)) (node (lf 8811378329097370) (lf 12944000710712) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 23526186631) (lf 201071) (lf 23526186631) (lf 23526186631)) (node (lf 6626779844921484) (lf 33093684) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 7473132551373956) (lf 12665895284748) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 33349028040) (lf 7331292299425840) (lf 33349028040) (lf 33349028040))) (node (node (lf 47000211) (lf 12801182561296) (lf 47000211) (lf 47000211)) (node (lf 15183667753) (lf 14183088823368) (lf 15183667753) (lf 15183667753)) (node (lf 7754883078391948) (lf 7331012858114062) (lf 7754883078391948) (lf 7754883078391948)) (lf 63283889)) (node (node (lf 95899) (lf 14039206893592) (lf 95899) (lf 95899)) (node (lf 8668436978558118) (lf 28374548560) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128983214411523092) (lf 12117486886954) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33354305))) (node (node (node (lf 10464723799172) (lf 210235) (lf 10464723799172) (lf 10464723799172)) (node (lf 5372023466279846922) (lf 32244817960) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740691487) (lf 12254114243592) (lf 8740691487) (lf 8740691487)) (node (lf 12391577405141072) (lf 14320000868420) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 7259959083474566) (lf 210303) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6319525391) (lf 24997036090) (lf 6319525391) (lf 6319525391)) (node (lf 11546532115680264) (lf 16377283927052) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 121453) (lf 6697974670850104) (lf 121453) (lf 121453))) (node (node (lf 55913093) (lf 7262018771392528) (lf 55913093) (lf 55913093)) (node (lf 32258742416) (lf 27681945678) (lf 32258742416) (lf 32258742416)) (node (lf 27836386959) (lf 12116678434836) (lf 27836386959) (lf 27836386959)) (lf 6705727369736931380)) (node (node (lf 58030753) (lf 12803044304926) (lf 58030753) (lf 58030753)) (node (lf 8739121689) (lf 28369831998) (lf 8739121689) (lf 8739121689)) (node (lf 60951) (lf 16791485081650) (lf 60951) (lf 60951)) (lf 205711))))) (node (node (node (node (node (lf 71301) (lf 201993) (lf 71301) (lf 71301)) (node (lf 12940776908940) (lf 12803062133790) (lf 12940776908940) (lf 12940776908940)) (node (lf 8739115545) (lf 31730780268) (lf 8739115545) (lf 8739115545)) (node (lf 111255) (lf 13081975487548) (lf 111255) (lf 111255))) (node (node (lf 13764334260868) (lf 211265) (lf 13764334260868) (lf 13764334260868)) (node (lf 31587130027) (lf 23117987884) (lf 31587130027) (lf 31587130027)) (node (lf 17062196791) (lf 16239843923976) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 16383195798608) (lf 118501) (lf 118501))) (node (node (lf 10876100109) (lf 42778688) (lf 10876100109) (lf 10876100109)) (node (lf 8468057615) (lf 14593526114362) (lf 8468057615) (lf 8468057615)) (node (lf 52792969) (lf 6696731814679564) (lf 52792969) (lf 52792969)) (node (lf 6561611630829422668) (lf 7331430812122168) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 8138259) (lf 8458424870280208) (lf 8138259) (lf 8138259)) (node (lf 5516420955041973266) (lf 28487252052) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8389164252632206) (lf 13491067979796) (lf 8389164252632206) (lf 8389164252632206)) (lf 33484557013))) (node (node (node (lf 5511685) (lf 211225) (lf 5511685) (lf 5511685)) (node (lf 25677346447) (lf 21238956062) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048293930) (lf 15349724510264) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994505) (lf 16240119699494) (lf 56994505) (lf 56994505))) (node (node (lf 9432437527680004) (lf 210255) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14641550861) (lf 23386947630) (lf 14641550861) (lf 14641550861)) (node (lf 25683385502) (lf 7331286930716680) (lf 25683385502) (lf 25683385502)) (node (lf 117445) (lf 8597928361883686) (lf 117445) (lf 117445))) (node (node (lf 28089589389) (lf 7047339124469776) (lf 28089589389) (lf 28089589389)) (node (lf 32123999911) (lf 17069842143296) (lf 32123999911) (lf 32123999911)) (node (lf 54367883) (lf 8316449893414924) (lf 54367883) (lf 54367883)) (node (lf 17074789935) (lf 8601367288536124) (lf 17074789935) (lf 17074789935))) (node (node (lf 9857679021583380) (lf 12527360036888) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 15719494197) (lf 29973616652) (lf 15719494197) (lf 15719494197)) (node (lf 15192072781) (lf 6697969839011860) (lf 15192072781) (lf 15192072781)) (lf 65400505))) (node (node (node (lf 10228231) (lf 197931) (lf 10228231) (lf 10228231)) (node (lf 85667) (lf 32532520) (lf 85667) (lf 85667)) (node (lf 6697975103968410) (lf 5216926054750216) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113307) (lf 13492682786864) (lf 113307) (lf 113307))) (node (node (lf 7189451020506244) (lf 217441) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31859235499) (lf 33317486644) (lf 31859235499) (lf 31859235499)) (node (lf 11428729413) (lf 11289895118860) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 8601364872617002) (lf 60657319) (lf 60657319))) (node (node (lf 28097987217) (lf 8456088408053776) (lf 28097987217) (lf 28097987217)) (node (lf 6589012497) (lf 33079360) (lf 6589012497) (lf 6589012497)) (node (lf 31863445189) (lf 12941310588942) (lf 31863445189) (lf 31863445189)) (lf 29678161)) (node (node (lf 29173822089) (lf 8738251655375896) (lf 29173822089) (lf 29173822089)) (node (lf 24878343847) (lf 16246155302932) (lf 24878343847) (lf 24878343847)) (node (lf 14390073069712) (lf 31718457452) (lf 14390073069712) (lf 14390073069712)) (lf 32823869))) (node (node (node (lf 4757210232804084740) (lf 205107) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 15829952974498) (lf 26868748328) (lf 15829952974498) (lf 15829952974498)) (node (lf 11126791401138220) (lf 8313700577454088) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 32815701) (lf 16379974573112) (lf 32815701) (lf 32815701))) (node (node (lf 23529856651) (lf 202101) (lf 23529856651) (lf 23529856651)) (node (lf 8316454742345868) (lf 17066889347126) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 20746823) (lf 16239308101644) (lf 20746823) (lf 20746823)) (node (lf 28087851) (lf 7331429738380336) (lf 28087851) (lf 28087851))) (node (node (lf 11415071251) (lf 19352551440) (lf 11415071251) (lf 11415071251)) (node (lf 5480321169996402704) (lf 8458432923343948) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 106063) (lf 8317824551395342) (lf 106063) (lf 106063)) (lf 64875251)) (node (node (lf 49100427) (lf 11978407432222) (lf 49100427) (lf 49100427)) (node (lf 94777) (lf 29974153254) (lf 94777) (lf 94777)) (node (lf 7755433910044820) (lf 12255731147824) (lf 7755433910044820) (lf 7755433910044820)) (lf 32830017)))) (node (node (node (node (lf 71303) (lf 203021) (lf 71303) (lf 71303)) (node (lf 15143558260876) (lf 21238939678) (lf 15143558260876) (lf 15143558260876)) (node (lf 33468804761) (lf 14522670142502) (lf 33468804761) (lf 33468804761)) (node (lf 126687) (lf 16792827258940) (lf 126687) (lf 126687))) (node (node (lf 19682827) (lf 219457) (lf 19682827) (lf 19682827)) (node (lf 31590276779) (lf 23118542892) (lf 31590276779) (lf 31590276779)) (node (lf 8470158879) (lf 7330049980126216) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 6626366559638566) (lf 117411) (lf 117411))) (node (node (lf 6581131785) (lf 42793024) (lf 6581131785) (lf 6581131785)) (node (lf 5444222897855679502) (lf 17067427819578) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 29178038921) (lf 6486037897437196) (lf 29178038921) (lf 29178038921)) (node (lf 6561611630827837484) (lf 6909218880781372) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 41759383) (lf 16512031178768) (lf 41759383) (lf 41759383)) (node (lf 12806297306258) (lf 33319088224) (lf 12806297306258) (lf 12806297306258)) (node (lf 10892384841) (lf 6626089265810452) (lf 10892384841) (lf 10892384841)) (lf 32946899156))) (node (node (node (lf 39129733) (lf 220441) (lf 39129733) (lf 39129733)) (node (lf 7824008820896910) (lf 21239494686) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25685227187) (lf 15352409923644) (lf 25685227187) (lf 25685227187)) (node (lf 56988313) (lf 12667243753514) (lf 56988313) (lf 56988313))) (node (node (lf 23257750155) (lf 212309) (lf 23257750155) (lf 23257750155)) (node (lf 14645746189) (lf 23386439726) (lf 14645746189) (lf 14645746189)) (node (lf 17071665) (lf 6909211901459464) (lf 17071665) (lf 17071665)) (node (lf 62245541) (lf 6626779413372970) (lf 62245541) (lf 62245541))) (node (node (lf 23798817423) (lf 10464720859152) (lf 23798817423) (lf 23798817423)) (node (lf 25681546895) (lf 27674057792) (lf 25681546895) (lf 25681546895)) (node (lf 10354461197) (lf 8598062311177228) (lf 10354461197) (lf 10354461197)) (lf 6597710796859939886)) (node (node (lf 20574972553) (lf 20426280984) (lf 20574972553) (lf 20574972553)) (node (lf 10844766130432562) (lf 14526153000972) (lf 10844766130432562) (lf 10844766130432562)) (node (lf 15187874321) (lf 8316588406111252) (lf 15187874321) (lf 15187874321)) (lf 65385145))) (node (node (node (lf 43848327) (lf 207147) (lf 43848327) (lf 43848327)) (node (lf 30646815394) (lf 24997033000) (lf 30646815394) (lf 30646815394)) (node (lf 8809037429298330) (lf 6624300948789256) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114331) (lf 12668317495346) (lf 114331) (lf 114331))) (node (node (lf 10615529999) (lf 202083) (lf 10615529999) (lf 10615529999)) (node (lf 31856089765) (lf 17069842143284) (lf 31856089765) (lf 31856089765)) (node (lf 28642218693) (lf 6624851241478156) (lf 28642218693) (lf 28642218693)) (node (lf 65397477) (lf 6908392636441648) (lf 65397477) (lf 65397477))) (node (node (lf 7330465535302796) (lf 11976541494288) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8737020457) (lf 33319088192) (lf 8737020457) (lf 8737020457)) (node (lf 28105345677) (lf 6626088460504078) (lf 28105345677) (lf 28105345677)) (lf 32409246385)) (node (node (lf 7612489329617032) (lf 17062862815256) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33201943223) (lf 29976772656) (lf 33201943223) (lf 33201943223)) (node (lf 108227) (lf 12116950016038) (lf 108227) (lf 108227)) (lf 33349183))) (node (node (node (lf 20573393543) (lf 217397) (lf 20573393543) (lf 20573393543)) (node (lf 7663276583) (lf 27413485608) (lf 7663276583) (lf 7663276583)) (node (lf 8740697655) (lf 12253577372680) (lf 8740697655) (lf 8740697655)) (node (lf 113357) (lf 14318927126588) (lf 113357) (lf 113357))) (node (node (lf 27824823943) (lf 215971) (lf 27824823943) (lf 27824823943)) (node (lf 6589011471) (lf 24460705846) (lf 6589011471) (lf 6589011471)) (node (lf 54365831) (lf 12254115292172) (lf 54365831) (lf 54365831)) (node (lf 62248619) (lf 8387373225773104) (lf 62248619) (lf 62248619))) (node (node (lf 9716666117399556) (lf 19360415760) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 32392961709) (lf 27413495884) (lf 32392961709) (lf 32392961709)) (node (lf 6020685853485732878) (lf 12253580518420) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 65922739)) (node (node (lf 49624725) (lf 21231587358) (lf 49624725) (lf 49624725)) (node (lf 16255315509) (lf 29976774704) (lf 16255315509) (lf 16255315509)) (node (lf 45651) (lf 13492681738288) (lf 45651) (lf 45651)) (lf 31769153)))) (node (node (node (node (lf 75403) (lf 208143) (lf 75403) (lf 75403)) (node (lf 10069198377858070) (lf 13765134290974) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33334586520) (lf 14525087119402) (lf 33334586520) (lf 33334586520)) (node (lf 8670640303869078) (lf 16799269709932) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 53287563) (lf 206149) (lf 53287563) (lf 53287563)) (node (lf 8245948021818506) (lf 6556823522405422) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25684700847) (lf 7330462296989704) (lf 25684700847) (lf 25684700847)) (node (lf 120515) (lf 6908253855309862) (lf 120515) (lf 120515))) (node (node (lf 9573450028423176) (lf 51182656) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 32124526251) (lf 26868748352) (lf 32124526251) (lf 32124526251)) (node (lf 56988297) (lf 8315625259687948) (lf 56988297) (lf 56988297)) (node (lf 32408717997) (lf 7331843665856572) (lf 32408717997) (lf 32408717997))) (node (node (lf 48049811) (lf 16512034332688) (lf 48049811) (lf 48049811)) (node (lf 8527424342803602) (lf 28361953288) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 6486038971179028) (lf 13040393801) (lf 13040393801)) (lf 65400551))) (node (node (node (lf 43326085) (lf 217375) (lf 43326085) (lf 43326085)) (node (lf 42286737) (lf 23370685480) (lf 42286737) (lf 42286737)) (node (lf 33738290867) (lf 14526166108222) (lf 33738290867) (lf 33738290867)) (node (lf 63051) (lf 14316511207466) (lf 63051) (lf 63051))) (node (node (lf 38083205) (lf 221525) (lf 38083205) (lf 38083205)) (node (lf 23801976485) (lf 24452820020) (lf 23801976485) (lf 23801976485)) (node (lf 17068593) (lf 8317823746088968) (lf 17068593) (lf 17068593)) (node (lf 29150759) (lf 6697972791801898) (lf 29150759) (lf 29150759))) (node (node (lf 23794621065) (lf 19344150544) (lf 23794621065) (lf 23794621065)) (node (lf 8386960926004390) (lf 27681922112) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 12502469133) (lf 22053723150) (lf 12502469133) (lf 12502469133)) (lf 32409243311)) (node (node (lf 24870465161) (lf 20417898520) (lf 24870465161) (lf 24870465161)) (node (lf 7664854567) (lf 29973617678) (lf 7664854567) (lf 7664854567)) (node (lf 32401366733) (lf 22860087338) (lf 32401366733) (lf 32401366733)) (lf 32831035))) (node (node (node (lf 52240007) (lf 215343) (lf 52240007) (lf 52240007)) (node (lf 85543) (lf 27669332008) (lf 85543) (lf 85543)) (node (lf 16794286651) (lf 6624438387743752) (lf 16794286651) (lf 16794286651)) (node (lf 128715) (lf 14317584949298) (lf 128715) (lf 128715))) (node (node (lf 23526186635) (lf 207213) (lf 23526186635) (lf 23526186635)) (node (lf 31859235493) (lf 33317503028) (lf 31859235493) (lf 31859235493)) (node (lf 30791801541) (lf 11428944694284) (lf 30791801541) (lf 30791801541)) (node (lf 32272664776) (lf 8316179847344176) (lf 32272664776) (lf 32272664776))) (node (node (lf 7088659) (lf 14038120556560) (lf 7088659) (lf 7088659)) (node (lf 15183667757) (lf 8458294947518536) (lf 15183667757) (lf 15183667757)) (node (lf 31863442061) (lf 6626775655276558) (lf 31863442061) (lf 31863442061)) (lf 63298257)) (node (node (lf 81563) (lf 13764321644568) (lf 81563) (lf 81563)) (node (lf 25683644055) (lf 28369829950) (lf 25683644055) (lf 25683644055)) (node (lf 15725791765) (lf 16240118650918) (lf 15725791765) (lf 15725791765)) (lf 33356385))) (node (node (node (lf 27015844485) (lf 213303) (lf 27015844485) (lf 27015844485)) (node (lf 87595) (lf 32241664040) (lf 87595) (lf 87595)) (node (lf 8740695599) (lf 16789062871048) (lf 8740695599) (lf 8740695599)) (node (lf 48671) (lf 14319195562046) (lf 48671) (lf 48671))) (node (node (lf 7258857692533894) (lf 212349) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036967) (lf 14593515618362) (lf 14911036967) (lf 14911036967)) (node (lf 10890807817) (lf 13491065882636) (lf 10890807817) (lf 10890807817)) (node (lf 65918635) (lf 8601365677923376) (lf 65918635) (lf 65918635))) (node (node (lf 40184453) (lf 13763247902736) (lf 40184453) (lf 40184453)) (node (lf 32258743468) (lf 27681931342) (lf 32258743468) (lf 32258743468)) (node (lf 32132931275) (lf 16789066016788) (lf 32132931275) (lf 32132931275)) (lf 16808995381)) (node (node (lf 58016405) (lf 11978412153886) (lf 58016405) (lf 58016405)) (node (lf 16255315497) (lf 29978871864) (lf 16255315497) (lf 16255315497)) (node (lf 42519) (lf 12668316446770) (lf 42519) (lf 42519)) (lf 199939)))) (node (node (node (node (lf 68101) (lf 216337) (lf 68101) (lf 68101)) (node (lf 21650812559) (lf 14177443814430) (lf 21650812559) (lf 21650812559)) (node (lf 8471737907) (lf 15349185540144) (lf 8471737907) (lf 8471737907)) (node (lf 23374361) (lf 12666706882598) (lf 23374361) (lf 23374361))) (node (node (lf 53302923) (lf 214345) (lf 53302923) (lf 53302923)) (node (lf 6588487181) (lf 14179586572334) (lf 6588487181) (lf 6588487181)) (node (lf 13150432353438) (lf 6697693350490120) (lf 13150432353438) (lf 13150432353438)) (node (lf 28625477) (lf 8597653483974694) (lf 28625477) (lf 28625477))) (node (node (lf 9575653213214728) (lf 51182688) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25682075279) (lf 26876612672) (lf 25682075279) (lf 25682075279)) (node (lf 54368971) (lf 8316175015505932) (lf 54368971) (lf 54368971)) (node (lf 16524545464492) (lf 8317830725410876) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 78361) (lf 19360446480) (lf 78361) (lf 78361)) (node (lf 8201201173) (lf 14311929716744) (lf 8201201173) (lf 8201201173)) (node (lf 15187877393) (lf 8597101312237588) (lf 15187877393) (lf 15187877393)) (lf 127609))) (node (node (node (lf 51726981) (lf 200999) (lf 51726981) (lf 51726981)) (node (lf 20003) (lf 23386414120) (lf 20003) (lf 20003)) (node (lf 25684694683) (lf 16795923703876) (lf 25684694683) (lf 25684694683)) (node (lf 114397) (lf 12255732196400) (lf 114397) (lf 114397))) (node (node (lf 27560059533) (lf 207763) (lf 27560059533) (lf 27560059533)) (node (lf 25412589221) (lf 24997557300) (lf 25412589221) (lf 25412589221)) (node (lf 101059) (lf 11289089809420) (lf 101059) (lf 101059)) (node (lf 118439) (lf 8316591358901290) (lf 118439) (lf 118439))) (node (node (lf 28097979021) (lf 16512031150096) (lf 28097979021) (lf 28097979021)) (node (lf 8386960790473870) (lf 28487231552) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 5984586550283113484) (lf 11429482089486) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 29679213)) (node (node (lf 29173822101) (lf 17062862809112) (lf 29173822101) (lf 29173822101)) (node (lf 5588619561984091174) (lf 14522665423892) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32401366673) (lf 25276006460) (lf 32401366673) (lf 32401366673)) (lf 33752208570))) (node (node (node (lf 5509489161) (lf 203057) (lf 5509489161) (lf 5509489161)) (node (lf 5299825684776764422) (lf 33317486632) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16794286645) (lf 6624850704607240) (lf 16794286645) (lf 16794286645)) (node (lf 25475669) (lf 13081439665208) (lf 25475669) (lf 25475669))) (node (node (lf 27821153927) (lf 203119) (lf 27821153927) (lf 27821153927)) (node (lf 8316454742348964) (lf 12806267106358) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8036082504795268) (lf 12940773193740) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120427) (lf 8316454725253168) (lf 120427) (lf 120427))) (node (node (lf 47001235) (lf 13763241607184) (lf 47001235) (lf 47001235)) (node (lf 15179469329) (lf 26876100680) (lf 15179469329) (lf 15179469329)) (node (lf 8317833031813260) (lf 6909075267811342) (lf 8317833031813260) (lf 8317833031813260)) (lf 16593399685296)) (node (node (lf 41760403) (lf 14588955371544) (lf 41760403) (lf 41760403)) (node (lf 8668436978558102) (lf 31730778220) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 32940337861) (lf 12942120613930) (lf 32940337861) (lf 32940337861)) (lf 33350241))) (node (node (node (lf 7047339141565572) (lf 212283) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5372024290913567754) (lf 32245342248) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17062723119) (lf 12666431107080) (lf 17062723119) (lf 17062723119)) (node (lf 54885) (lf 16244146231364) (lf 54885) (lf 54885))) (node (node (lf 7259959083209862) (lf 211867) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14910510631) (lf 24997560378) (lf 14910510631) (lf 14910510631)) (node (lf 11546532115679240) (lf 16789600790540) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 14657821229) (lf 6909080904955960) (lf 14657821229) (lf 14657821229))) (node (node (lf 14588969297028) (lf 14038125811728) (lf 14588969297028) (lf 14588969297028)) (node (lf 91699) (lf 28486713428) (lf 91699) (lf 91699)) (node (lf 32132404879) (lf 12254117389332) (lf 32132404879) (lf 32132404879)) (lf 6705586425683814452)) (node (node (lf 49621645) (lf 6556821374921758) (lf 49621645) (lf 49621645)) (node (lf 16257413685) (lf 29980444734) (lf 16257413685) (lf 16257413685)) (node (lf 111315) (lf 12943999662136) (lf 111315) (lf 111315)) (lf 206083))))) (node (node (node (node (node (lf 75397) (lf 206089) (lf 75397) (lf 75397)) (node (lf 15139800164492) (lf 14177439088670) (lf 15139800164492) (lf 15139800164492)) (node (lf 16257413673) (lf 31733925996) (lf 16257413673) (lf 16257413673)) (node (lf 108231) (lf 13494292351036) (lf 108231) (lf 108231))) (node (node (lf 3938827) (lf 213313) (lf 3938827) (lf 3938827)) (node (lf 25144153739) (lf 23118512172) (lf 25144153739) (lf 25144153739)) (node (lf 8471207455) (lf 16789599741960) (lf 8471207455) (lf 8471207455)) (node (lf 120549) (lf 16795512662096) (lf 120549) (lf 120549))) (node (node (lf 6581132809) (lf 51167296) (lf 6581132809) (lf 6581132809)) (node (lf 14914706983) (lf 14593526638650) (lf 14914706983) (lf 14914706983)) (node (lf 54891205) (lf 6907838048785420) (lf 54891205) (lf 54891205)) (node (lf 6561611630829422636) (lf 8316593237949496) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 8138247) (lf 14175572106256) (lf 8138247) (lf 8138247)) (node (lf 25146779283) (lf 32244818016) (lf 25146779283) (lf 25146779283)) (node (lf 8389164252630158) (lf 14315701706772) (lf 8389164252630158) (lf 8389164252630158)) (lf 33350345956))) (node (node (node (lf 18094597) (lf 213273) (lf 18094597) (lf 18094597)) (node (lf 25677344399) (lf 21239480350) (lf 25677344399) (lf 25677344399)) (node (lf 5660817894048293914) (lf 15349992946744) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385173) (lf 16789875517478) (lf 65385173) (lf 65385173))) (node (node (lf 9434640309031940) (lf 216399) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8200149517) (lf 14042160207918) (lf 8200149517) (lf 8200149517)) (node (lf 8740698673) (lf 8316449356544008) (lf 8740698673) (lf 8740698673)) (node (lf 117413) (lf 6909215927991334) (lf 117413) (lf 117413))) (node (node (lf 21647138441) (lf 7469551592681488) (lf 21647138441) (lf 21647138441)) (node (lf 25681548943) (lf 27412961344) (lf 25681548943) (lf 25681548943)) (node (lf 61707915) (lf 8386818638116876) (lf 61707915) (lf 61707915)) (node (lf 6597710796861000750) (lf 8598481338927166) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 5047131659050690568) (lf 20417892376) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15718443541) (lf 14522663326732) (lf 15718443541) (lf 15718443541)) (node (lf 13040392721) (lf 6909076073117716) (lf 13040392721) (lf 13040392721)) (lf 65399513))) (node (node (node (lf 10231303) (lf 199979) (lf 10231303) (lf 10231303)) (node (lf 87715) (lf 24444431400) (lf 87715) (lf 87715)) (node (lf 8809175004832938) (lf 11013942417416) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114387) (lf 14317316513840) (lf 114387) (lf 114387))) (node (node (lf 73231) (lf 218465) (lf 73231) (lf 73231)) (node (lf 31855040141) (lf 32538676) (lf 31855040141) (lf 31855040141)) (node (lf 5840188786643076100) (lf 5991532539160588) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65397479) (lf 6486180168229936) (lf 65397479) (lf 65397479))) (node (node (lf 6203464102779016) (lf 11839110404112) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737021481) (lf 32244817984) (lf 8737021481) (lf 8737021481)) (node (lf 27567950477) (lf 14315700133902) (lf 27567950477) (lf 27567950477)) (lf 29678129)) (node (node (lf 6484940155332744) (lf 12802240574488) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 24878343831) (lf 55396512) (lf 24878343831) (lf 24878343831)) (node (lf 8458639374389392) (lf 31986892910) (lf 8458639374389392) (lf 8458639374389392)) (lf 32815677))) (node (node (node (lf 4758336132710927364) (lf 207155) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 15828877395078) (lf 26876612648) (lf 15828877395078) (lf 15828877395078)) (node (lf 49641133) (lf 8595175556261896) (lf 49641133) (lf 49641133)) (node (lf 32815693) (lf 16792291436600) (lf 32815693) (lf 32815693))) (node (node (lf 27824823947) (lf 207221) (lf 27824823947) (lf 27824823947)) (node (lf 89647) (lf 24460165174) (lf 89647) (lf 89647)) (node (lf 54366919) (lf 11429481565196) (lf 54366919) (lf 54366919)) (node (lf 62773995) (lf 8598067143015472) (lf 62773995) (lf 62773995))) (node (node (lf 11415071237) (lf 16512031162384) (lf 11415071237) (lf 11415071237)) (node (lf 5480322201191733264) (lf 14595934693452) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 14919441935) (lf 22053726228) (lf 14919441935) (lf 14919441935)) (lf 65923827)) (node (node (lf 42284685) (lf 12803044298782) (lf 42284685) (lf 42284685)) (node (lf 8739122741) (lf 28364589098) (lf 8739122741) (lf 8739122741)) (node (lf 8600134121530516) (lf 12668048011312) (lf 8600134121530516) (lf 8600134121530516)) (lf 32825953)))) (node (node (node (node (lf 75399) (lf 206093) (lf 75399) (lf 75399)) (node (lf 15143559833740) (lf 21239463966) (lf 15143559833740) (lf 15143559833740)) (node (lf 48589976) (lf 14523476500522) (lf 48589976) (lf 48589976)) (node (lf 114327) (lf 16243339876414) (lf 114327) (lf 114327))) (node (node (lf 37558923) (lf 222127) (lf 37558923) (lf 37558923)) (node (lf 6556273527833738) (lf 12805191788590) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17062194735) (lf 6486037360566280) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 6486041387098150) (lf 120551) (lf 120551))) (node (node (lf 10876099081) (lf 32540224) (lf 10876099081) (lf 10876099081)) (node (lf 23802500775) (lf 24997591098) (lf 23802500775) (lf 23802500775)) (node (lf 52791945) (lf 6626775386841100) (lf 52791945) (lf 52791945)) (node (lf 32408721101) (lf 7331431348993084) (lf 32408721101) (lf 32408721101))) (node (node (lf 40185479) (lf 19359907856) (lf 40185479) (lf 40185479)) (node (lf 16655125669538) (lf 33093728) (lf 16655125669538) (lf 16655125669538)) (node (lf 13040393805) (lf 8596414117465108) (lf 13040393805) (lf 13040393805)) (lf 33350338772))) (node (node (node (lf 43324037) (lf 210207) (lf 43324037) (lf 43324037)) (node (lf 7824008820894862) (lf 23102249000) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25685227179) (lf 16246165788732) (lf 25685227179) (lf 25685227179)) (node (lf 65385113) (lf 12942121662506) (lf 65385113) (lf 65385113))) (node (node (lf 27552717451) (lf 214357) (lf 27552717451) (lf 27552717451)) (node (lf 10559441249522700) (lf 23386964014) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 8740172337) (lf 7331424369671176) (lf 8740172337) (lf 8740172337)) (node (lf 64342725) (lf 6908254392180778) (lf 64342725) (lf 64342725))) (node (node (lf 28093784719) (lf 10877021469712) (lf 28093784719) (lf 28093784719)) (node (lf 32123997839) (lf 16520352668736) (lf 32123997839) (lf 32123997839)) (node (lf 14651005509) (lf 8316999649232908) (lf 14651005509) (lf 14651005509)) (lf 32409245391)) (node (node (lf 24870465173) (lf 17062862802968) (lf 24870465173) (lf 24870465173)) (node (lf 5552520258781471764) (lf 14527763619852) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 15192072721) (lf 8598063384919060) (lf 15192072721) (lf 15192072721)) (lf 17144231342264))) (node (node (node (lf 52236935) (lf 212269) (lf 52236935) (lf 52236935)) (node (lf 15691169481860) (lf 24997557288) (lf 15691169481860) (lf 15691169481860)) (node (lf 8809174868251802) (lf 7327988395808776) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108235) (lf 12943195404338) (lf 108235) (lf 108235))) (node (node (lf 10615537167) (lf 199021) (lf 10615537167) (lf 10615537167)) (node (lf 25413638797) (lf 27412961332) (lf 25413638797) (lf 25413638797)) (node (lf 27567426181) (lf 6695219986180108) (lf 27567426181) (lf 27567426181)) (node (lf 63294153) (lf 8597242509288496) (lf 63294153) (lf 63294153))) (node (node (lf 7330465535302792) (lf 8456225847008272) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 6588486161) (lf 33093696) (lf 6588486161) (lf 6588486161)) (node (lf 29717011085) (lf 6626363338413070) (lf 29717011085) (lf 29717011085)) (lf 63299281)) (node (node (lf 7612490269928584) (lf 20433633304) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 24878337687) (lf 28366684210) (lf 24878337687) (lf 24878337687)) (node (lf 124627) (lf 13079022697510) (lf 124627) (lf 124627)) (lf 6885977045520137278))) (node (node (node (lf 27015844487) (lf 219445) (lf 27015844487) (lf 27015844487)) (node (lf 6587436553) (lf 27681397800) (lf 6587436553) (lf 6587436553)) (node (lf 8740697647) (lf 12665894236168) (lf 8740697647) (lf 8740697647)) (node (lf 49759) (lf 16243072489532) (lf 49759) (lf 49759))) (node (node (lf 27829018247) (lf 199555) (lf 27829018247) (lf 27829018247)) (node (lf 14911036971) (lf 24460720182) (lf 14911036971) (lf 14911036971)) (node (lf 60657287) (lf 12666432155660) (lf 60657287) (lf 60657287)) (node (lf 65920747) (lf 8598479459878960) (lf 65920747) (lf 65920747))) (node (node (lf 9716666118187524) (lf 7191375148781584) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 32392961681) (lf 27413510220) (lf 32392961681) (lf 32392961681)) (node (lf 6020685853485730830) (lf 12665897381908) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 8813030826419378)) (node (node (lf 49624717) (lf 21239451678) (lf 49624717) (lf 49624717)) (node (lf 8739122713) (lf 28366686258) (lf 8739122713) (lf 8739122713)) (node (lf 61017) (lf 14317315465264) (lf 61017) (lf 61017)) (lf 29672001)))) (node (node (node (node (lf 83595) (lf 211217) (lf 83595) (lf 83595)) (node (lf 10069198377858062) (lf 14040004859934) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33334586520) (lf 14526160865322) (lf 33334586520) (lf 33334586520)) (node (lf 111193) (lf 11704634201126) (lf 111193) (lf 111193))) (node (node (lf 44899979) (lf 209221) (lf 44899979) (lf 44899979)) (node (lf 8245948290253962) (lf 12530315455534) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25684700831) (lf 6697281033626632) (lf 25684700831) (lf 25684700831)) (node (lf 120483) (lf 8597103728156710) (lf 120483) (lf 120483))) (node (node (lf 9575649051678728) (lf 42793056) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25682075303) (lf 16519547359296) (lf 25682075303) (lf 25682075303)) (node (lf 7614145052117128) (lf 8597100238495756) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32408705709) (lf 8317006091683900) (lf 32408705709) (lf 32408705709))) (node (node (lf 41758343) (lf 16512034856976) (lf 41758343) (lf 41758343)) (node (lf 8202250803) (lf 29973614600) (lf 8202250803) (lf 8202250803)) (node (lf 15187877449) (lf 6626776460582932) (lf 15187877449) (lf 15187877449)) (lf 65400503))) (node (node (node (lf 51714693) (lf 218399) (lf 51714693) (lf 51714693)) (node (lf 21650813585) (lf 14042147085352) (lf 21650813585) (lf 21650813585)) (node (lf 25416259227) (lf 15350799829054) (lf 25416259227) (lf 25416259227)) (node (lf 38427) (lf 16240656570410) (lf 38427) (lf 38427))) (node (node (lf 23257750149) (lf 210267) (lf 23257750149) (lf 23257750149)) (node (lf 25413638827) (lf 17066889342004) (lf 25413638827) (lf 25413638827)) (node (lf 11263474171670576) (lf 8388192490790920) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 122599) (lf 7331291494119466) (lf 122599) (lf 122599))) (node (node (lf 28089588361) (lf 14038120550416) (lf 28089588361) (lf 28089588361)) (node (lf 8385998717799566) (lf 28479367232) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14649952781) (lf 12116139991054) (lf 14649952781) (lf 14649952781)) (lf 32409231023)) (node (node (lf 21649238665) (lf 14039194298392) (lf 21649238665) (lf 21649238665)) (node (lf 8470687271) (lf 15349981936654) (lf 8470687271) (lf 8470687271)) (node (lf 28105874065) (lf 23665393712) (lf 28105874065) (lf 28105874065)) (lf 33355323))) (node (node (node (lf 43855495) (lf 216367) (lf 43855495) (lf 43855495)) (node (lf 7394316839) (lf 28476211240) (lf 7394316839) (lf 7394316839)) (node (lf 8202775085) (lf 7328125834763272) (lf 8202775085) (lf 8202775085)) (node (lf 104091) (lf 16241730312242) (lf 104091) (lf 104091))) (node (node (lf 27821153931) (lf 209261) (lf 27821153931) (lf 27821153931)) (node (lf 31855037069) (lf 32555060) (lf 31855037069) (lf 31855037069)) (node (lf 28642216581) (lf 11703822603276) (lf 28642216581) (lf 28642216581)) (node (lf 33346406600) (lf 8597654826151984) (lf 33346406600) (lf 33346406600))) (node (node (lf 13380115) (lf 19352545296) (lf 13380115) (lf 13380115)) (node (lf 15179471377) (lf 14045649868872) (lf 15179471377) (lf 15179471377)) (node (lf 31867640461) (lf 7330463102296078) (lf 31867640461) (lf 31867640461)) (lf 63298225)) (node (node (lf 79507) (lf 13764328984600) (lf 79507) (lf 79507)) (node (lf 33201942183) (lf 29980442686) (lf 33201942183) (lf 33201942183)) (node (lf 6128983214411523140) (lf 16377557605414) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33356353))) (node (node (node (lf 27017941637) (lf 214327) (lf 27017941637) (lf 27017941637)) (node (lf 7930664459) (lf 32555048) (lf 7930664459) (lf 7930664459)) (node (lf 8740695583) (lf 11429480516616) (lf 8740695583) (lf 8740695583)) (node (lf 114383) (lf 16243340924990) (lf 114383) (lf 114383))) (node (node (lf 7259957204161670) (lf 213919) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14914708015) (lf 24989696058) (lf 14914708015) (lf 14914708015)) (node (lf 11546532115680324) (lf 14315699609612) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 61707947) (lf 8316180115779634) (lf 61707947) (lf 61707947))) (node (node (lf 55915157) (lf 8458012553416720) (lf 55915157) (lf 55915157)) (node (lf 16516476655760) (lf 16520356356174) (lf 16516476655760) (lf 16516476655760)) (node (lf 28105870991) (lf 11429483662356) (lf 28105870991) (lf 28105870991)) (lf 16271059509)) (node (node (lf 49627789) (lf 11978420542494) (lf 49627789) (lf 49627789)) (node (lf 16255315481) (lf 28369307708) (lf 16255315481) (lf 16255315481)) (node (lf 60999) (lf 12943194355762) (lf 60999) (lf 60999)) (lf 201987)))) (node (node (node (node (lf 3412485) (lf 220433) (lf 3412485) (lf 3412485)) (node (lf 25677872791) (lf 8458426749328414) (lf 25677872791) (lf 25677872791)) (node (lf 8202774059) (lf 15349722413104) (lf 8202774059) (lf 8202774059)) (node (lf 25473609) (lf 12941584791590) (lf 25473609) (lf 25473609))) (node (node (lf 7118946179815563) (lf 211277) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600491) (lf 23379083310) (lf 14642600491) (lf 14642600491)) (node (lf 25684438190) (lf 7331012052807688) (lf 25684438190) (lf 25684438190)) (node (lf 30722629) (lf 6909078489036838) (lf 30722629) (lf 30722629))) (node (node (lf 19499129481) (lf 42794108) (lf 19499129481) (lf 19499129481)) (node (lf 32124526223) (lf 14595931543616) (lf 32124526223) (lf 32124526223)) (node (lf 61709003) (lf 6697968765270028) (lf 61709003) (lf 61709003)) (node (lf 16317982808236) (lf 8388199470112828) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7656974857) (lf 10878095211544) (lf 7656974857) (lf 7656974857)) (node (lf 15719492147) (lf 14519710525452) (lf 15719492147) (lf 15719492147)) (node (lf 13040392777) (lf 6697694961102868) (lf 13040392777) (lf 13040392777)) (lf 31779385))) (node (node (node (lf 6907426824589445) (lf 202023) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 22051) (lf 16803880) (lf 22051) (lf 22051)) (node (lf 33738815147) (lf 16246171031632) (lf 33738815147) (lf 33738815147)) (node (lf 113363) (lf 12668049059888) (lf 113363) (lf 113363))) (node (node (lf 45423237) (lf 211297) (lf 45423237) (lf 45423237)) (node (lf 23264578189) (lf 27400372276) (lf 23264578189) (lf 23264578189)) (node (lf 102083) (lf 6202226456402956) (lf 102083) (lf 102083)) (node (lf 62770887) (lf 8598066337709098) (lf 62770887) (lf 62770887))) (node (node (lf 23798817417) (lf 19359879184) (lf 23798817417) (lf 23798817417)) (node (lf 90673) (lf 32241664064) (lf 90673) (lf 90673)) (node (lf 5984586550283110412) (lf 11704359998478) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 15195757137)) (node (node (lf 24872563337) (lf 20433627160) (lf 24872563337) (lf 24872563337)) (node (lf 5588619561984091158) (lf 14525081352212) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105347729) (lf 25544441918) (lf 28105347729) (lf 28105347729)) (lf 32831037))) (node (node (node (lf 9804456457) (lf 197939) (lf 9804456457) (lf 9804456457)) (node (lf 24607805063) (lf 32538664) (lf 24607805063) (lf 24607805063)) (node (lf 16793233965) (lf 6695219449309192) (lf 16793233965) (lf 16793233965)) (node (lf 25475661) (lf 13493756528696) (lf 25475661) (lf 25475661))) (node (node (lf 23529857679) (lf 209263) (lf 23529857679) (lf 23529857679)) (node (lf 8315629705185420) (lf 12806283359286) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8036632260609156) (lf 13078212148236) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29153899) (lf 8386823469955120) (lf 29153899) (lf 29153899))) (node (node (lf 47003283) (lf 14038120562704) (lf 47003283) (lf 47003283)) (node (lf 15183667729) (lf 26876624968) (lf 15183667729) (lf 15183667729)) (node (lf 8318658068976780) (lf 7331287736023054) (lf 8318658068976780) (lf 8318658068976780)) (lf 124531)) (node (node (lf 41760395) (lf 20433649688) (lf 41760395) (lf 41760395)) (node (lf 8668024526163094) (lf 31733923948) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32940337813) (lf 13079559568426) (lf 32940337813) (lf 32940337813)) (lf 33350209))) (node (node (node (lf 13763258682500) (lf 198973) (lf 13763258682500) (lf 13763258682500)) (node (lf 5372024291182003210) (lf 33093672) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17062723103) (lf 12941309016072) (lf 17062723103) (lf 17062723103)) (node (lf 51747) (lf 16381585185860) (lf 51747) (lf 51747))) (node (node (lf 74257) (lf 217471) (lf 74257) (lf 74257)) (node (lf 8468059663) (lf 13768892387386) (lf 8468059663) (lf 8468059663)) (node (lf 52793029) (lf 6626088192068620) (lf 52793029) (lf 52793029)) (node (lf 16806894125) (lf 7331293373167672) (lf 16806894125) (lf 16806894125))) (node (node (lf 77335) (lf 8458287431325712) (lf 77335) (lf 77335)) (node (lf 7933291059) (lf 28487237716) (lf 7933291059) (lf 7933291059)) (node (lf 32132402831) (lf 12666434252820) (lf 32132402831) (lf 32132402831)) (lf 6705727163172169780)) (node (node (lf 58010253) (lf 12528167971870) (lf 58010253) (lf 58010253)) (node (lf 7664325145) (lf 28371404868) (lf 7664325145) (lf 7664325145)) (node (lf 114393) (lf 13081438616632) (lf 114393) (lf 114393)) (lf 207763))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6468b4204484f64228fe643f994a65c80163e188c93c0d01e65284f265c8f863c04f3f02a8c293c0d6a235684863c084a1270c97a2704f03385992a407994a25784f265c801601e807265998c62ea88ca4408ff24728f3e3c056b302c8c295a8dec2385992a407994a25784f265c996a3539522627801612199665a898c601c84a15a8ca6e01389723e48d362ea88ca2658e3a4405523121806a2cb548338386c652091a1407cd4e4074497121806a16984952d4cdc211f811229b8b51407c4f265c9ec26598d3e25c848612684a215e85a616a803a01c991a2d0989e65a98c611f81123708a6e2ea84f6265908a477912113cc48635884f2407994a15e8499407c4f23ff858215f901e5a89522140989e65a80167b099662ae8a6e55d56a313c8ffe15f989e160996a3588016385992a12188365a89ec212899662ae800e29b930a64c883a657864e62b829608192a95a8d01e13c8ffe160857e548d89e65a80167b099662ae8a6e548548347890b5407c4f23ff857e358858212184a2627996a0058e1664a807a6598aba29b94821a3957d3ffcd627b544f335884861268d62385848613c901e64684f265a8dc23858ffe2d0847e1699ec262799660448a6e34e8b532d484f5407c5c201a84a113cd91a358848616a994a13c883620f99324c2800e1284b436468e1664a99161768b4202998ad13cc5ae62785aa652991a11f8d620058e1664a848612880062d0896613c4b436468e1664a8486173991617784ce360996d005c48640796b220d92f614c8d4e128800e2d09972005930a16085aa64c991a20f99492d0c48635384a201c98c601a989e00e800e4bd85327b0996640796b220d8e161d0875264c994a1c6857a16a9ee2646996a2d0811229b96a213d5eef0ad930946bd00246b51c74779075407c47e6468486471901e356858212651c7120993211f991a12185324718495407c0164bd901e65c56b3385992a12196b214c849a1258d5a01a996a155989d5acc4865ac8d5a12684a216a807265298c61d487461ce997264f99323b48f523c356b37b09966121996a00599722d092f6407991a35384a200e806a627811229b96b17b0c48601e9ec12d0c01665c996a385992a1218dba36f8dc265b991a407849e1259966002806a149989e2ae865629b8b41407c48615e994a1d498c601c8b2f35384a1005d96a3858486358849a128801600e806a01e807262799666318ffe2cb8dba36f8dc265b991a15e994a1ce99323b48d6e34c4fff7bb99692cbd96a34e8a6e25c8d6238491a646a8ff23ff912640789962e9814e044991a15e994a1d1873a64f99323d48b2d7bbce8e64a5eeb3fc907d2bfc97e02a8afe35f89e17b9ce32374cdd23758cb57b8d91a64a991617587a66575edf1008cb57b1d07647790b1471c06a627800a385992a121854e155994a65a88667b150cb3b48f0d423d1e242350bf001800a1338d1e1494ff718785213becefa42f91de47144a7121800a12948c33fd90c913cc11215088c213c90c243f5edb12184a57b5c4861265ed325e807a35989b97b3cd2638d5ecb25e807a35989bd7b1cdda14a50473ff9045430d1de4224e1738592f5405d1e24304ac730287c12aecac63208ab9385c4861668592165856a65a994a627991a4058e166599ec335984a17afd1aa45e901d7aecc4a5b2ccd62f356b313e96a35a89089467d01a38ed1d64494e17165989e013859a65a8a6e34e8972164994a15a991a4058112370847e14c84861288d1235899723e48e1646791a63f98ff2422912613e899620d883e2ea993238e98c55a8cfe634150170448dc211f8532121800e00e807a01c9966631897234e8a6e05390164068fe63fc908a44984fa265883620f8baa64c99724c2ced21c952f71218d4e12652ef188851d4b8c112152814d4a1c486125449f121807a359849d466c0a61334e4337b813a14a4e3b0ad8725341d0160534b5b3fc919a3414b53384908a477919d2d0d89e19f98ae0a582064a14b3b38e8d0e39041f747e905d07cc1f200681f52cbced23c54b232c88b5a2cb8b422c693092c8cb3a2cb92ee2c892e12cecb3a5aa8b265ac4b3b2d48b3a5a847e320387e220493492d6cb5a2d18b325b24b2f4bd92fe2cb92dd7adc3b27acc13a32d5eaf04b8dda14b5eab1b881720a65917645992a174991936dc1b27a94db336d8d0a36c590f643874262c5ea70ea845179fccee79f49ff28589fe30a5ea337a85257a7cf763dc8d317a6c3be00d4ddf3788dde32d5e970eb83b200d5e93316839d7a3d1827a2d1ee4565e870ef813d7a0ccee2738a3a2d98b0579fc9ce2c35e7b28e8ab179dcde614b5e730d49e6f41791fa4125e6b2069e67317839d798c51e14983b637a83a337b8cb50e3c3a2302838d223c86e04d8529222c88e32c8889797c3c21155df31f388da1bf877d55bc3aa115538b1bf9df104ad38a04a95ca1f595894e2d39a4e287ce4de412b1fd87de55b4123048812a32d5e5b0ad8721) (ReplayFast.packedGroup 6 0x7fccc4233dccde33d5fef0ea84667fac31a1155f9f3169f9d657c81a657471b1248719641cb9664142ab01482a93f9c48e3f9519b122919936dccf236d5ea733c9ea57abc48e7ab530b12493097a8c48e7a85e771239e75128c48612849b325e89b126fc97a26f4edf2e78edd223c48e22342c32e882c1134c48a13444d712284d5147c48e14744cf12284cd132c48a13244c712284c52f5cb962f54bcb2e58bc92f4cb962f44a532608a5126dc97a26d49bb25e89b92c1ccee2c149e325f89e114bc48e14b4523123852114ac48e14a452712385252c2ccee2c24b0333b8b012c3ccee2c34b1333b8b111c9c4921c9472b12487291c8c4921c8471f124871d796c4927965e6b0c89e69117ccf2117556f33c956d114ccf21145e5f33c9e5d115ccf2115445b33c84597ddc92e7dd51d312391d141dc48a41d4e431238e417f9c47205a81567f8c03651883160e45fdf0188ab57c7c176105550f0cc8936118ccf2118550b33c9f1d541d50654395097f6ccf236d815608f80360c99ea57f5ccda05d840d7f4c42631b8ad57f3c05a0409fcb00782f97f1c306645cc4233783527ce99157cdc3027cd5fc301580f50a0c2820415fbf0fe82a17eeccd605a82f61035fb7335841210582f60b99fb305580357ebccee2738c297eac74e72d550f3ea950d7c3ccf27c35fa72828c29449ce120b7c2de4495fa30c8839927bd13627b41b306981b200d51db33a830210a513b47691397c1cc460d4506f41b9f0625b5f9f0c6846e03c83912eccb922ec5f9b030823940dc23644e91da40d5f9727289f57e4cf2e2068f5d7e3c6ba08d4ffb000917a3fe5f8b3508d317c0c3020d251930e383920c88821459d192459503f447903d452d1fa452528b1ad86b24a243571239f010d0c3562f883417e1c91e7de4bdf2f88bde1e050432e590417e0cc0a3098f5d7dfcc2a36889e17dec4ae1e051ff2dc9e7d42bd1fe47090ad7ddccf20cc83c211847b728e8cb51ecc7b230987b57dcc2ee0c88c520e55f6f3218c8a2245f6b27680fd7bdccf27bd5f133228c7a7c45e9303c9e917d9de961035f6303980da00d477f0e9877d7aecb967ae50eb31683951dfc77e21390ea43ed1ee43e5f5f2e4898a2eb50e747e90e55b2cb965b25f5b47f914f470914d7d5c09e03f5f4f7a79f4d7d4cb9e32d5f4f24a889222587127be5f4b04880357d1c1ca00d5f432de8b0d7cfcc3e2d58cf541cd11e41c50ef47690ed7ced186414d1da4145f173ca8f2634c505f7c5905d7cdcc4233783a679b84297ccc60676f4bcf2e58cd22f35f2f2e58bcd7cac1763368b6e28e8ab57c9cd4238d4bc72e58bc5463d192463471b0ad871979bde6e0d25f230c09eed7c7c46a55b410b2748c29041c10600181097c6cc5e0e55f1747e917d7c4c332115595f317995d36dc32e36d5f0f0ef81a6114515b1fd915965bcc3a2e4996d7c2d18e7c1d192446515b2e48c3a0c082d20d2904a41391fa47b905e456842a3198bb57c0cdda14951f747e91f57bfc3521d183457bec51a34c5ef724b83327975ef30e98f6a33a83121bf890621390fa47b906210a54630ba82e200d51eb47b91e9517d45e5185eef33a88e20e984297b8c6fe1d7597327e913745691ee44d515f476915d65bcbb60d2996b45691ee41359670c68395657c3220e554672e58f0a3778d31517d45e3f5946564fd19241b593341791fa442591b3138f5d645cc4233d59073128cd62f25043334899a2f24d873628d8630a49931228d8a264494f122894e1e88c2a3629041253c48a13288223ca894d0afcd2634b82be1c958c73508da562bcd46369589f35289fe36b573b14c8e3541fd07e3e691d646e8e4d5cdc53223456a316288d14bbc01664151d337681261638529473cd5238f51cb04d8cb545dc1264bb512b00790c53fdcdda3fd51033ab8d4235e8da543fc4927bb50c7124871941dc63235e9199416c44211d504302c84cd407c2fa33584153f9c12e3f950031248ed21c84ff31248eda1c84feb45e91293f9c6261494fe33508e313b0cd123498e3d385ca922ab8cb52d0ca8e32d4aa30ce881d2a2cd7234c4a6b2748035052c10e0818149296cc4a30a49973518da9264c0b2134494f3628c29232d00247443c70f283c600d48c73f880011b0d07647790b21b044f33fa8001126cdea32d42df47591a50aac97234f8baa26542a72a88a8a32d4017121801614c849a0058e1664a8d5a65a8556154989e1259949005d01e65284f265c8b422cb800e00e806a627807a65980726318f862ea8d3e64f8016385992a121973a5cd82a623288c6253883665782aa3f982ae64c87861c642ab1218ebe3b199321e187210a9cbaa34f89724408ff2410912647282da0b789922658efe0a982aa3118a6a2968ec231d91760d490074019059422ccaa2af4fe73bf82da3c0d0464734cff1218d5a1284cfb43191d64244b2f1218b2d2d0d01e65284f265c8e1664a895e548989e5a88f0233e8cfe34f99661278582)) (q (ReplayFast.packedGroup 6 0x1cc9c7987adcaa1cc9b0d879dcc61cc9cad878c0960d6a1b9877ce662758b01876ccd228e8b6a38989aa2ac5e870739e85875ca1e352806226f4a7f30d8a7d874ccda06184190bccc5203982f20e461cf0bb8cd63148bca7cb8d5e7ee840e7f5815626e80f27f88391872c52214b812617261c70188d4a28789b9160c58286261c30bb8bc986fcde683161bb016810175edcda15099ed75adcde678854a7175a5767c854271b5a0b75a9a0a75e85426955a0b151855a6825d6b7889d6a1529a3d86dc36e03d61b37219cee1549cd186bcd5a7b6604330ca04186ad03e46561a701a9285438d16a4388761868d9fa7458556725619f3798521866c4ae6e761977159cae15299d9864dc9a72c874e6be618f676853a71e618b3569ed52b6cada861cc6233d41db07681ce00d618301c8bd585fc07201e8bc985eccd62f1617706784317d1c3b610545af3b48d523c3432f84e85ae55b83aa11682f60cb9f4585ccf0e3578bc985bcc86322889585acc220cb8b06859ca4a00d61632c38b0a3088cae11850433129041857cdd6294615b1498de63768eb9855c06601b8bc97ffccd60bd9ffd801ce4a2728a368018ce5854c3aa10541b384e81b17edde967ed41b306c9e9b84e845e116832e7a6614f06a81b600d45af335956e84e83aa302832e116840e2f2811e01b8035107c06a16b440b1028c8a10761172d5a115852cd121c751a30a6829e05a91a1851c3aa3368411850c3c211641bb27681ba2c1613f6dc9ace1ce9b797bcc8b27bc5fb305a9fb17eac3ba7ea613b0c9956d84dca362b650df0b490dd7fec32e7fe613306f8459832c5ca7ab85b565bc2d2832593f0eb8a5232d50f364f90f129fccc62628a7d437ccca65b475f2e490de1d75ee34379ee184be12e72099d61509c5184be12e674854e717612f14e85366785fcb0019fc984ac072849cd627b66123002802a0be5f372459f35847c1861725e6f0c09e6e476611b071829d845c0be64561133318b91281ca222818c29843cd7635c8c29842ccba2e461076e49b7a1cf9b7116bcd5a16b9ed9840c2b60be60ff2628bb183eced679660f73b49e5983cc8927a8888947cc00a149515f45791f23e560cb332a0c983bc58e0d560eb1e0861233960e71448d31459c0660be50df45990dd7b8c8b27b858a365d98a20869a6d641c9a60bd9905838c0ba0d060cb0c18ef283260df2e08295836c7123c660d700280f9800cc3680060d304b8035833cde61928525832c7d665b5f3b0d29f3a82c60c70498525830d0e641260bf39ba0bb2da8b097f0c09a7f060b7030823582cccba33d60af2629e2982ac51612f8035829c91a828c19210c609f243842d826c06a7b6603b065a03a2b6451b14688954a2c0ba4a2516335589b92ebc9e230a4a7f2eb916229f60973da8c75824cd223c3608f3b38f0d822c9ce2c060870c78391820c47203c838d81fcb8205d8abd81ecf263b760773018c260e46073309839581bccae2af606b35789bd819c19610b5f432729f41818c9be3558abd817c462816c1ca075803579ecb6a79e505f4178cf5815c31a7c38db651860531c48edd359cd66270604f309839d812c31a0e760438108b91811cbb2810de8a4608cf580fc9060e99ff57f8c31e7f8603b31b842565cc98a33199722ec603701b89b980cc1da7a943470b4834680a602f01d840d80accca0b48ef22e460272fc8351808c83623449a33128f0a2688bc5807c09203e410b0288109806d96a0d060170488189804ca463978b0144dc05a03e49fb27e91362eb600f059a00d2becdde2be8a51803ca422ad600b3548e350cdca3e32d432b0cd83297d9ccda05d9f65801df5a2b460032628bb229c9163451916127bccc626289ee2ec5fff05a841d7fec32600d5fdb11483c224f5fd335789b93c7ca3a2c04f133c78d123c45fc731b8ad57eac3260b05f8735289b90d1d96a0d15f4328d8ad17cfc07626e5e6365a8bb1519cd4a26c501b00090194a2c7e67f151fb040805a0188bd147bc05a0188bc9478c336477c09e30a51d726a8bc50cac32a00d51c329c8ad244fd14a44f51bf3c1946546ccce27f451a311a9fd945ec48e79851773c89f85456ccea4564b531528b51447c7527ea50bf1a692893fdccee7d04cdf3379f3d3e7c48a3fd4bb715c917512cc48e42f442f33a842d11ec47a12c470712087051c2c4821c24703120870112dc47a12d44bb11e84b913dc47e13d44fb11f84f913fc47e13f498f25c898d2b5cce22b54b932e48bb52ebcb922eb442733a842510cccea10c4ce73398f9d2b8cce22b84adf3388add2b4cce22b44adb3388ad9438d11e43840034758001402d1d640244f347884f145cd1e246851474709145428d1c2428503b47090393fbd1ee3fb514347b9141435d1ee435509f47b909d31dd1fa31d50f747e90f5441d10646f512f441912d409d17a409500f45e900d231d1de231516f47791b131dd16e31d4fef45c8c75000cfee0005ff70c4842b33a8429) (ReplayFast.packedGroup 6 0x53d63d73fb90613d9cf663da95f97acdeb245e63c7321a3c58f4c8fe23d955d8f3ccae1064b772dd9e7d8f2e3ca57b88fe58563cb23889165a263c732c84198f0cd0e38a852e16f63bf01aa361824cd0a82449d30ca89d187ce1f272d63bb36184d18edc98229294618ecc11e8ea63af0c887c18eac09207953571f087b23cc8725493d356030924d359c07a35963a701c84a1215c47e12088557abc64e7ab63a301ca1ad8e7cd0e3448f798e6c2b61c9639713184ca02b8d850f5c3d632d639304e852d274c9d2296638f121848e16d5f872839f858e2cece3de63873438d263c3638302480f58dfe1e66c4637b2ff8cb58ddcd523558bd58dccd123498e31825ccea825636f37685218dac1c679f60ab0498189481c48e51e920682a636714388958d8cd6212863377aea3358d7ccd632d635b39b81c62c2635733b89ce296617385c96c98d4c1de00d524b2cf8b4e49244133208cae104634f2cf8b4e4a963072dca3058d2ce2234c4ac73018ac58d1ce060518a798c5cb728c560a30c0a0a17e7e0567e763432c7965d8cfc09a03f633b3588f0d8cdded22f5630f314a30d8ccc9d28c762f71ad86be49f55bf23b88e256f623388ca2f6502410b292810a079545f001800a079516742f86a651746ab1ad86aa5174eef0b982f600d4eeb10491661054ee73bb8eea3b995813bbd58e3bb967564fc97e2e68c2905bc02a2e8993d056c15a05b80357f8e1c23149fd28c35d833029fe168bc62218787c1438d0e2844599368b8baa6645d5f757855614e9d81757ddd61529d5d8cbcd0e3478dad81ccc0681c611b1b78b7a846632b0ec8a4a04f6327124848a1ef5dc376c9dc22ea9b2d6d2db4a7868baa78963237889e1a2979e1d8bdc8e28bd631f28b8d4a270631b024805603f631739ba089825c3a682542f3870a30e0bc9fd18c4c31e03883918c3c2ee5b2630b24ca1418c1ce6e79f63030cc893611762ff0cc893655b62fb32b845183fccc683f62f723688e6500584b1229849873c47287350df3bc90dd0d1cc3a0d1605711aa0552becc822be597330d997127bcc3627b490b23c8909895c92689561b7016a1b5810ccba81045ef1d385ed829c312829607f336a07d212cd5e2125e872929e85803ccda803602b30ea0293e7c5763e74bb71238bb5811cc3232ea04536dc46a36d61672c38b0a276a1658bcc3aa1198411296cb962964ad32ca89ca2b44c7707d8cea3da9eee0e98bea31d62ef32d8afb04c8af9659c46665951c328d91c18bade0268d8a6e77e613311a83aa84c5f1f3369f1d8b9c97a2608cda05d8b822ad5e3778d9e4629b9a518b8cc4e85e61c3335a1c175ec0b60a35c6b75e9c6921ec87a32d6067245a065870cc5287062df0ea8cb5451d14646262db25e897e03c8c5a28b62d72c6a0ad8b4cc4e3358bc98b3cc4e2f241af06b8a4a2c1484b2f089bd211c84a31c884587dc12e379a1f58b2d7f25f6855260358672d19629615ce6a3988d315e0d7826198baa61562c73ea96658b0c00600281f98adc51e148800a8ad628f8a3974983bc12683b62bf37c8d317b1cd6a0239ec57f0c26a7f062bb34785258adcd0e7b662b3049851d8abd74a5f4854a60362ab096863a07c62a71e5a2a335e84c98a7d74a5f6854e5fc55135448fc2546629b3518dad8a5c3a64766293353805e7b6628f5fc855a603628b3ab86f55c3d7223f0970d3f4cfd25a1969e3ee968d60fca2603f583b60e983d483d22a4888faa483628735e84d18a0cfae5c6622f33ca22e8a0890a888e222507628388b8cf24ff95d289fc91656e57cb5f697ca13697e92d4cd3a2d4627b35ea27702684d189cd69e392966589bcd82132626b3d78da5899c0a6131626324995f9891d7da5f284de5cb60b34b68faa4b24fd38988fd282c8fd65c44fd33f4a245898cfa63eba0b1897d53a0659291896cdbe384625723f892254b62533f58fae557624f54f8faa552624b01680fd891cfce5a2584b35e9849890d7da5fa84da13997ca88d972d88fc09a133623b02684c588dc09a4f5cd7a13353cb4f28cee33c819a06493d588bccf288ba23323f88f223993f988bccf288b95be238940188bccf223688ee502583b258896660e584b133802634c583f612896a60f622b24594c14f7c8e64f7490b248890a501622752f94c23ea94b112dc08a12d622324195f9887cfde3ef8fd25c7621b3f68fca5c75d8b33b8cf20479d89885c09207e5d8b08f9d89884c876250620f023861212d620b0268035527c8fe52760b35a4968e3ea967d12dcd6a12d5e7733b8de635b8e71795c12e79d547330ca0b14f2ccee33c93ca06594714a0d28249d8faa49f5deb52c94aa2c794a5762c09207a477b3609199180c0a607e45ef1d19ce5175c5d67739d661809de9175c5d679585de75f45d717585ee76247771de8bf61dd62073158c5e040620304b864614961ff37685763f961fb2849ed187dc6561495ec717986ca7b184b587cdc9a1ce9afd87ae1ea73061ef))) (q (q (ReplayFast.packedGroup 6 0x2618c6254149d333d834a8f995f227d8b3627449f78f996623f096f1274e3e67df9f3a45f94722b589f63f089d157cd61a3f095f1645e49e3f599157cec1960e9a0667ce842d7dfc1f68199fc67cec8e25a651d73c28c4e4755e6f56fa2312beccae2be5aaf30ca1095c1cf3281456c330da0fd58cc23e8c6551b316a31148fcdee8e452133639f7d341c04e34151b32c6a00544cdffe7ed50370c9a16927ecc3627e4fcf3308cdd2b5cc3e2d581962b54cf707fa4952f3c1064bb4bcb3b48f1927dd70690196c1274d67290196310d2c34a274834a3f5a4a90d2c34a11ca3e62f28cf648f92424ce969e5c98bce5bd81962cd8da253f96c61ac80c230f89ca40d89f52b5c9ca2b54cf72f28cf63f3a4ce3f092222f396653f3cbca8f9991533dcbca0d284728f999163f092d60658b3636894be5b180c230f89ca27d91324528ad23e68add318ce2e2b04bcb0d284728f98cc23f58faa5a6922a4b692262f3966a2cd8bca2f88cf6461913a36894c258e80c27e54bcf0ed8cda28e8b6a9238d9a9164bcb46ca4c92b4cb367f1499b24a87c212f80fd0d2c34a26693c63f0939d0d2c99a0d289d392a8fc23f7972126ac2d2810434b266a3e6645a4d61088476266a4ce274a3e6645a2e631083027ca8cda0d2969e5bd87f62ca89ca2b4956226a970a0b49f392b4cc420c088f60678fcd26acc4e8b98b8205d8cda1b78ad20f989a92b4c3b610682f690494fe4a1951a1a69c8d0d2cfc25998ad259d82d26ab83492b4cfc22ca8c625518c4e6ab834a0b189ab2f28bce26a8f062b44c63310830224992112b4cb821b798563ae8e1e92c434b2ca8c420c0834a412905245291867fc8c663189e6e3e68ad1935cda25b149d38b98b820ed8cda27464d352f8fc253f64cf486a4533f0923d5b1d6363f096c5645d6963f09725484ce4a067a451266cfaa3f593a20c0899a3ea8fd67ca967a93490dd266c99a3ea8fd64e851b32cd819630f8cde272917e2b5914a46c4fcf2b58431266cfaa3308fd63f39f2a0ed8cda8f9a4ce9258176484969292792268768b823cb966a93499162669639934c7fe53064cf3ea8cc23f58fce7ca83b6336a3e692592125a4a49e48995d287687d659a9916932cda258e59170c08b2a64580c653064c73588f19930c5c233f85b5531c556678527349c80be53164bf21687c192ecd523c664b7260897a2b05aaf1ff94bd661d9860869aad929cba22e787217cae4a63f08fd656d55bb06795b9274df2a28ea48e9168d5681f499b2668c9227464b33638d3192bc51604f64ab92a969e3f3969192acfba3ea968d929d5923ea958d928cfaa4e7649f5a6a49b3ea9695925c42211d53274c98fce4cc51771f99175914e45210c4bcf3138bcd923cf7639793697f1d14a07d819610c842e2fc9fc5903c30210c536b33b8a3a2daa40e3c747ef1fb936a1f693817d3c92a9189f4d367cd9e92364131b585029048cfe17055bb23d8431243c90e56e64931a48235923cd9234c648b2e0a401921d2ba920cb36589647f2d58b2a4b0647b22b95f58fec3b68fe6477919a1d191ccb3659a646f28e8b6a2af646b130866982eca3a82e61db2e58cee28e8b6a877a1d91edccee1ed63ef26b8bc98d4c18e8fb631728ea31582fca3a82f41d3074a351919ccda32b83ce2b06463130867580ec19680e8bf22b7645f7f78419827c3a6827618703089f52d9ca3a2d9a0892b5d06a07d914e45fa1862b5645b33ba1de7d463e73ec8fda3f1969d876e1da8f95f5334c9e9e7d464573198cf5914d06a07d914e45f8ad9827c19282749d72758ff58f3e3ce2ad49cf273a4311c3c70e0b0644f853828d912ccae1035f4b305831e7d263432d2a341813cc0681352138b99211205cd562704807201934e2009369201c806205947d4eec98a4ee644732ba061212c076212516723b91657f4d106421549f238949d4d1cbca7f49f2d204c0724a1480f1fe880e2049345910c31223b8431904c6d6904643f1b5828d56fc8fe56f643b13784b590dc492123888990cc1c639b8ff590bc78a19d642b38b86e2172642702984d17dec3122469f79908cd563548bc5907c90e552488f376888d7f7ccda32b9fde7a5641b32b8415266cb7e2668ab5905c09200d641314085b54c0d3164bc898a4c060638188ab5056c0da05682997afcb822ae552b7af8e11345cd1600d516723d952942fcb820a64b6f28e8b6e2af46ab42f91661aa9279819c3a6819615702981e5269c9a647ba15685f807d7d0cb1a7d06407266a1c1821c8ce90143b322996110ebe1ce31482ee87083b20eb89ae00d9f62821640f3038cb5274c99a410a00e274640b8758ab9274d9062748eed901c1861056403234a27f38b81862af4923248a27d8ffc6b253a63fb23384198fdcd5626c63f331684720bb99068c4a1c225e9e9687363ef39b8b098facdee29463e77a78cb58f8de2a29b9a458f7cf127014a6b07a866525fc97e29a47ef20187ee55963db40b82318bde2f6) (ReplayFast.packedGroup 6 0x21084fd03aceae1688b3a8258d7a3ab8daa2df85a241d848a38d8d2a05d829202680ea7d9570312092ab3be9b65469c5927b5483f20e883e6ef4efb35384a27b5806a1648409120c2de6b59b9a6db8e8a1e284826f24e8b35e8d4e134882b00184a1120cd4e1208d7a20a8dae369979a5e5879e6278a063a28a2a7e9448312084a13a2d8d66f79bda1289ed601a99b20a8821e29892aa301ce2e2ae482b35e979a5e58f3a3d48f5a6f987a21d9878a6f29ec21d082ae3b19bda1c18d3e2ea8ef91e8c99213480ae30a42df3018c263d282de1e8a0060e488290b7cf4a3098c060b7839220c4d7309e86f50b7cd723d29b9a6b4a09e3a282de3a891a50b7db9a3d28d727e39ba282798c66ea8d3a6eb970236c8da61bd8a2635185326e99bb229782aa0b7a0195c0db9a1b69701827cf4a35c91a61b897038a49b65469cda63539b653a2cf4a35c9f8e6e898c66ea9ad230191a66eb8ea236c8da62898d466e98bd26ec8e8a3e08baa5c051a73d28d727e39ba26319baa34e805246958c73ab98c5469c6f21b98e763ab8eb614c9baa6e98dbe2978e124698e3a26382aa279a29a6ec5f8f2879f8d7f6dfda2526097168a289619d8664b2609358a8b3259660671e68f4a2085cb38199cb273987427275cb31ce875272c60676be9b021cf9b15814c20a66c603b80e8fb23f1933980ed3223e8931d75ac01a00280f5695dd6a695855a15199d1806ce7e89660071e8a2797f1e3820249fee07a5fb70e28a2a0414a233d68a2236c47073b18705409c1a240990997e5c19e0c484317e3cd4a36b5f7f32f8b4e7fc5f6b316a31d7d6ce6e3ae42570959f3b0ee84517abc46a7a95d9f0cc81e257cc3aa118554306595f28f64f0380696c13bfc2d2806a0290bccc528fc84720eb82f10b5c2ae2ea8ec60b58f023bf529f3518f423c352934a486b21ae95414a4d29e1ad92916f8d0c61c682ba0e45bb71ce9d9d5bbc2ee0e356e304b852d5b1ccfe1709285345c48634584a15adc12e14756933b4871d59ec17642f565f3368a3a2daa27d0ebc4720eb565759585ca7ab85b5595c07233f84a21708d0e04b864e14b563b0308b4600549a731289a5583cdea14a560b72c9ce61cb9ccd581c7f643755e7360864a579a0cd186c4ae1864b032c08b0a27681e5579c01a13354e33178f5d531cf1a8b38f0d530c05e2cb4e1b34e8a6e013815240891ae3e28e19012c04a662805267a404b012804e6c2538b6bf8742733517f0ea8459417d05e45f99d61569c8145fc552531505f72499f21539cdd3f3db926b38baa6e04f1f3618bad1f8c7e204a4d0737a852133dcece8e78f192fdcb962e78f192fccb4e417a0a52facc22114442f10c842e2fc8bf631b8c722b89f5a3394b5f45f8be913ecf52351a09236b448301e9bda25c806a66c805e63580726b5803a00184821cc87420ab873a6f39be66f48d623419bb60449ed614c85aa6f88dc233d90c223184fa021808a2109a6e6e69bd61e58b5d341c57a7b54cf729b8d052f8c3b64074b5f19684c5274c0a202a8c2a0de9fca3138825135d0c61c7801e34884d5109cdee149422f33da3e6109822e6458c5e33b81fe92a89d20c88f2e2068da257a8b5651c96022e5a1c20bb8c2a26b9f6a0e649d31098cf692a8b6a0d28b5e8f9822e64584222508f1e2418fce3c78b56337947233096028c38f06563871e4e2422f33d89d245f81f62f8919640f918644e8426336a4aa08b94ab2d58fcf36895e910ac3223cb842908be09e80f83a628ea4aa2da8f1e0c88f2e2068da257a8c3e08b89163ea842e8d4954508bc22e5524f1f57486633ea95cd08bc66258e8a3a2da8e6e3c78b0a271818e08b94c12f8c34a2d7d5fa3ea95f5198de822d9865e19887c1274e3e6645442727484262cd8b562d78be23f08fd62cd96f5318c7ce25b4be35898da2597442b206a325109ccf6109842a51c8be23f096e290196f63f396b52f8d65690196663f3962510ac34a10989f6274917e46181f644e8c620e9842a2f88bf252a8fc23f796ee36894e286196b552ad66a3ee965e36894aa8619625318c34a10995e63f0960527dc9f624588e259a49f757988fe581422f08b80c27e39691109c19633d89d207f834a109947227d8c622fa8ad657aa406580d6023f08fd65c2560359d8faa59e55eb5b18faa3f59639318c916238890659e8c6257449f710994720658cf627481fe0d289f657a8bea2b59602368a40692a8fc258355eb318960e23f95e927dd472065834a27d8bea2b59602901960e57a8fae58256035808faa5b14beb10c842e2f8a455109c196274917e461919607d9fc644e903e7ce83a681988e2109969e2f88bea2fc8cc28258a32530a4aa3368da208b96397ced17e7f188d62748cf631781fe0d289f60c88f2e20687ba318961b3d78d462f255f345281f680e55bf1aca0b5318c81a3cb88d60c887ba317a1c28c3a4060bb89ae3c187260e6801e03f49f756f892257e422f030823608b89f21a78142)) (q (ReplayFast.packedGroup 6 0xfe9ace81c8b660149b6675a8d6a448916e3944003015826a5e4978e25c847e04180fe58c801e020809a0c79a6a0fe9b667c6811617d9ace81c8db2014870639d8ea26e19b8e2b38d6a39491ba46d9eea0008b5a42384ba0ab8ebe13f87666dc88361ca467b7ca978e5e49b6e66998d2015826a7d29fb61bd86e60629eba04180fe026867a4fd5ebb3689d9e7ae5f2b1259286017988d43ac4062f54b6709a809a7f084d203f832243a418b015826a047963218f9f2a2d9818966bcdf666b9eb17ebc06a6ec59af14ca1a666b5f9b14c849d7e5dbe66da5f8f14ca29119ecea219e5f4b025836a03d5f2b18e9fc57aecea228280ea30a84aa19ee06619e5d6b01585320419d6a2798a1e0629b82295898d6e9e1d6287a30e04159cb4048f528708f11404cf5220c40d744b901203559af6e999ba66b85466725eb36da9b8a1519b79568c06e26e9eba270558356895823f295a5767c37620c52b33f092b1717cd2635488d23c68cd60ed8dd170ae02213f52df298821e4b75c276da85426de5c233498f19707cd4e4695c0b14ca1896f9c5324bd5bdb35891a56f0cd626efc5327b55bbb01c9bb314c92856e9dba66f085427055ba7156854a6ee5ba3669853a6da5b9b3b687256bacdb67ec5137335840d03ed13603e8056103407b01ea1816b4dffa30a49973cb8c5e2658f5d69dc2ee31483992b7c9ca2cc8add56fca368d1559386a95bd561d58656459b358c840d56dc3aa336a146103818623455af56d95877ca95ae3eb958556ad5aa56b8fca56155b756c95b63f59591635c6b208d58c73928ce5627c69e7e657c78438da9095c31a11b9f0e0959f615f0c55665357bf25b99327c84de33788a515eecc567eb579f317815605a979a0369f6251883167c6579b760839d5e5c17633683aa815840d0ebc3ae8fc9fe14f8ccda4f85703336a41a2b056f385b9f455a5cd628e9567330a8a0a0e74fbb124848a1ec4fa73ee8fa653b561b1199ea5563cb3e51c557b3cb881a3179619186c692186557384b85b65415557816864e84e552f0c7a031549ce4237691ca14a551f2e78725546c3221f0839e0e593fb026a2494f8c3b682146af05c85bd1aac2ea05a840d1a8c6aa54186a252d86ae49a46a31a786a24b341ef04c81ed467d9b208098d5459ccce8d148db45988da4fe88de4f848db23688ea4f940cf44b9012033414f467814d4fdc31e477516723891654e9c54a7144ee73b9969659c8ef25625317122848e19b531354c93ea241952d4b9c3167d252c72569c094aadc82737853e71752731389c3d447dafe4479ccd493c73e58251ff72d873672740e303880ee00d83c68d951032d189fb26289f9434ce5e82250cf03680f20da8bad0e1c4428aa43670e1836630a509b0ed88727ac5097164a291253e3961e7894d411c5ea3944ffb0c887b93becefa4b14fef3cb832231794e21f087ba4c290fe12f800e03f83993bed3123f593152f9d06241a8fee4538be62b843370cd8d313bdc0b21334ec723a896e64c9f95389c9367674dc73fe909934dc7ce41b9ff534acb6a79ea0128778cfb3898d31312d1ee4d14b638dd8bd67cb8aaa312a0352cec64635e919920ecb9a2e78c9e328a2bd20bc82e6b89c1a1d39bf920bc82e6b7874a6ba482f1d18752701470b1c2927203180ba4b9470b49393a5120cd4a26f42df29789ea26340eb0b784823be80ea4aa870a20b8d7a3d6979220e482f20b8821232cd425ce483b1e8882f1e29b711c2d79e1e2a4a503ac4823be80ea6b342db39f883903ac2de1208efa5c08d7a03a870a0b68d4636b88ca8a1951a20b48cb1c28d7a3518da636b8ea241d91fe3ad879669a9b7e6e39b863e68ace2ce48c369a9b7e17f9b6920ecace2d842db0b69b911c1ceb62818db10b6c83e03a870a35e82ae20e84ca13387661e7809a1c190ce41197925e398d262780423f382d920ecec641d82ae173862e1878839210cc0a1e787a120eda6a6df9b6a3708cf91c2cd7a3ce8f523d6883e20e862e1879b922108766264a28602b8709210c2ae3b188ca1c1470b20f82ae11788c23b188ca1c288426da48cb34d90d22328f823bd48c35f097c630a483b3d68f5235e84ca133a2a61e780b220e483f1d09b9120ec45e20f8c2a20e97c520fd7c220ecf8256d958e23e9525117d7ae5ea8c2903acd7a1be8d2a03aa13e20f84ca133a2a61e780b211797ae5ea9c1e30a8f5a440445f8a98d2a0ab8dc6230883a1174dc735e90764408da636b9a763a88eb647f9c2670886162dfcace2df48c32308eae15d86e9117d0768a98d7a132879e11786fa22293f654788f655c483f1be8d2a03aa13e18b861e18d888a20e957a6e38f9a6df483b20f883a702470b1c287023b187665f097c61e8483b20e88426ee4d2b3509b8933ec11621084fe33e870903ac0ea6e24b7f3e695552ced6f259a8fda5ba48c341d9a765ef97ba35e8f523d69c2a1e887661e787961c1894e70788c2173861e18d90966f09c263718116) (ReplayFast.packedGroup 6 0x455d5a6262959538ed57e5678fca5664a8b44785ee1d29b1521ecf2e25242df21f887903ac08e03a42db0b789ea38e91560b640eb184810e03a47a73cc8a89135c7a619684d5664d99268859b36779c7e14e9c5966bdba26db484330988414c4c8da4c4528b333928913bccbe13b4ad72cc8ad50b7cd3a0b752c725992c51aac4721aa408b373808954bc46654b50d329190d14a7ceca4a74afb3278af965ac05e8d858d7165a1a5223c58a223550704ea3e9109c13a10951d733491d51a2c6961a29505623c6464668d1e880521326092114c5d3167d351a311a91a15c1ccc6800480f05ea429201c80e201492323f89215b0c17211a84095acd4c20a855935648cdd586c4c21f055bf3dc9705417d05e1728115568ccda33589c11dec65e1de551715599a5544c4de13698f953accd28fb4fa753a8fa653c547b06f96b54e2dcc615599dd4dfddee1dc9e0d4dcccf232d8c16115536f3439c21116daf66629b12155811500cc48e002803204b9e990efd6b614783be116524b49292522d193a94a2cb2656f40ef31680ee0e452431959e5548ed23a6eb85de6e5523b17a85d26f1523305e8b82301a1d60a551ab11a9ef5285ca1646a522b02e98d5301cb8205e8c05488c19a924518b462a1921cd9389483da5604551bb3068f5d46ddc9a582874a47f51b30f69edd46ad1aa4884983260920d46acfaa48a49832608a173f08fd6490498348e8fc23eb923125ec97a2608a15464c3b6250518b8649b161cc9ccd396cca23258c29395e03a4cd4d033958d02396517745d99165c65177886969e3f19689452ce2a8d240eb36f80e9448ccda105434f30d834e5b05103081988d43ce14a12850eb63f84de70f50c383c85263498721424d1e247b80f5423c0be3c7502f11a9f1d409cc4e5b250170639f753ffc31a5864fef0c6845611481be24f4feb3c8891e46c4f1f1fd88c13bac7f60b49f013afe17e8494e7f1f38ec5371d6b23c74db33c994e10e8c3a22274d733688f2e53883221ee8fee43f84726574b5f43f87bd13dcdc613d4ad70658ad62b48b5d2fcdcc272384da7114b7f33b8c292d9c30645d4b5b7be86712d0cd223cd87261ee4adb32f8bf128acef20b4a02a1f59ee1285ccda2ac4a0b0319f0525cdd226aa85f675648c72e88b963298ee9230c2d23c0411704595051dfc31a1199ea60ea99b20e4472b334a1d91c1df7a43ca0a51c0c37a0d78c291bbcb7282244ff030847d13bcb4e4a2447f33191010d3d96a0d3407b3ff807a4a1423731080ba1a48b36066823640b903a452918a2b6447b1bf877d0abc96e7c29471045d5123f58fae545408b3508e9238d404351e946a3f59475000c53237d9f9614f854a000808a11e978e5e49eb26db99a66dd9b8210183de0fe9ace2348042218885a0ab9b7209a81761cc98d20e3833e4db8e064df404337d847a7ac853223488367e5854a669808a14f9b6e6dd80026e083fa6b383de10197925e38dc21bb886a0ab81fe09a824609e98d269a88c26e180860cf804204584ee13f9b8e424847e40280c91bbc47a6df8df67ac9f9615299a60229b760fe9ace6dc873225595851baca9a7e1467b2c28b7d18dcb0639c44f3352a03511fc4e211f86366d944ef04586062b3902613f447f3a886e911ec0027e5854a7e69fae670408b0009f96152853e1518df614c808a7ac849e70340d703581a1022c67a4bd99a60229b8103ace7e35a8ace0688e52035d10640a408b6db97925e38dc203586f61b98e763a885ce6e383fa03a808a10183de0ab88d235a886a2189b726df8f9a1dc8e4e7f484b90abc06e2d0a015035db6e0ab9b8602d81fe0919a6a04580860358e763a89b8e1818ace068902a4418e5235a83fa03a40d711e80d60fe8f5236c8a1646440d735280d511ecd4a40480d70fe817656840037e5854a14f853266b800203592f60118d3a2618dc26db99a60ab9b8629782de4488fea43091aa11e86f61ba82461739a6a0459c2911ece763828f826729b91035c00202d99ae7e5854a14f85326f99b6e6699b761c19ace0e3833e0359b6641d9a6a0339b860abceb635c40cf021804634e89ea0b7821203340d76b3833e15299a614f9b6e0118d3a261897202284e20ab9b8627a80d60b742af6b3833e3ad827a0ab9b7211e9b923f390ea1d3937111ecd463b4840653142af13882ae1cc847e14c808a1da86ee173847a41e901613c84ee1c047076f99f9615299a60fe99ad020e04e8eb40037e5854a14c80027e3a1a6623400314c9f9614f854a66b867a34e8dc26db99a6634826a015800228a8082062a3820fe99668ec40837e58dc234e99ae14f9b6e15299a60008a266e18a5e279805609a897211f9a6a045808202580f60d683220c59ace89e80526d9898e02385f644890c223184fe0ab88364319b71020c5327e5853e6db854a669808209a86f5020df963708d3a66b853e6db854a669800228a978e282979230aa10e69a8a266e1805609a8e763a89b8e2b38606)))) (q (q (q (ReplayFast.packedGroup 6 0x72887326c1581f2628b3e811581b28d97055f3c67e089820e661476b1da9bf15edc502045482f3fc882e53e90fe5ec482f20b8ff35ed97ce6fb8ff21d29b725a59bf55f3c7361cb87327069b7a5a59ae15eddbfa6fa9b761ce873e6b796967014ff36fa9bee1d19ad9222c88a3fc88955ecdb7a6dd87466b354fb6de9b921d29b7520bd4fa20b930a003a36153ec0728e68d121284fa73e994f63ea94f9039c0e60e3577b1c796923b594e15d3c3aa7ee57430c684660e453134609c91243c52610985220f28cb51dcdb666df87726dc48db236931224389022469405243c90e4ff572b73b9c6215299e55abd9de1529c595aac3e655b56a78bb84611dfcc5e1df513b0cc89368174ddf3048dde7c549f3311913a414a02627c545734e804e26342635a98c2a51582620918c9e31f8abe5aa859a12756ab096978d515cc2a5a9825a3298c7e0918262094a02e2e5a31e51556a7096826230a97b630a96ae5d082460988c9e31f8ab60948a2e096972a5ec89ea29896aa5888fde5a95743091825a5d056af0968c2a091974230a974e094826228b8eae0918c9e31f8ab609688125de972a5ec89ea5ab577b09682625ed56af58896a63f096ad5d3cc2a31f82620918c9e64f8e5a5d38eae2af574f3278b9e2e58ea23ab8d4a5d389b22708df20048d9d5d3cb9609882463278c7e2af86e23f98d0e26c97333688b015c5c0026e2569b3138c29582d9563e0994d567cc4e56755ab3519f81567cd4a3518bc5565c00e03f557f1b8811555ddf620e44d7f35f89e1547cc5285c548b01c8b2d4d4c5b6469e12e045515716e92aa045512f2e8951d3e4cc5e7e44813204915661f4f3b19396b53c5c6465ad4e830df8105384cd8e2c04b9b17c86c9162c58a04548ab3a08dbe29b8e11226c48e2e78b9a3769f8915ec57a04548132988f3916ac5aa04542ab5f394c25f3881222a98265cc889a6078d4e3c58b2e60d84964bd9ec28e9803a5d3853216a982e5de821a60c8a6e0aa912e408815122ad7325f388121f28f925de833e2fe8c160e6889a60784e622a974e20497ce3278c7e4bd9ec216a982e2b0983229b93513e4cb962e88c162fe80720be83e60e746c356085ea13786c1284c24e8e04813204974e22ad5225f34813050889a5f388aa01ca4c220448ab0508ca631f8419226d7ce46985923298ca22e78ba2284889a1c987221e18895226d7ce469859260a98223e48ca2329889a1669832165974e3278c7e7b0982e2b08a6e55d957e31f8c9e7b08ac222a959d3e4d7ce1ce873e5de969660d4a135f391a61669832164982a60995aa60d874a3e4948a5f395aa6098a125cc84863048bfa138981a35e8d4e565a26956ad7ce46985961648ca631f969610651a746988125f351a75f38ca631f8d4e86991a61064a135f3a2925f3960a5a5983656a98263278b9631f8596164859a60a98321d28f9228498325d38c9e31f982e2b08a6e567560b5f38ca631f960a8a497cd56ad7ce8a497ce56a8ca631f960b16585921064a133599eca2848abd56ac05e2e58ba20dd82f9569c06220555973ab8ea220e558317aa4392c0c93a2c04f172e78b963518f523c540d3021820e03454873ec85bf16f8115515cc9e2e58c7e81889b5511c0562e68ba2047a4154cdcbfa8de42db08482d903ac20a03a42db29782d94b7cd6a8838e537f48e514a9c46e0a6524f14d9a4947fd1fe4939a021519a1d493c55a1529d5947fda2a758854276e5183460855614e9c6d460d9f214f99d145dc55660251677b496962f1515729b98713eccd522fd480b20294853ceca6661d4e3b2e5a35d24ecf3a45d893a3ec8e3930dcc367d7511f5118fd65154b0324e8b013e8d41e5048faa5064e3b3e896852c0d69a92696812bdc3f632d4a8b27a92dd29dccee3038af632d493b45d8fc23ed8fae5c541e704b81e51bccb4645943874cc82333eb9335042c442096863a0e186f23ab8eb63a88a8a51784762c08a4a2bda3aa0429f6a110863a1bc8ea22c0894609683863ab8eb62a2818e320810a1b98a3224e867e252959638e958233195aa8d3911e51c82c646091968fe914240f814229d823226292a5447e34e811a0424558fd63b94b030e186f23a88eb618e825a1108b0204b811e3ab945e2cb86e644785c52a2ca3a2c0811e3368abd24ec442096863a0e186f23ab8eb63a8810a47f8a8a3668d8e21e924e11d893a20694e12a2c442096863a1b98a8a447c8ce2514a8b110825a18e83861bc8eb63a88eae04291fe1b9945e2cb802a2a283e20be85c60dc812e46d8b0221d923d2a2dcb217b878620845ef4478a8a17b9b01566d62a262966d47fc44218e8f122519596252410b5178cee2e584767f8a30e31686ee4a7810946dd1b647f9609565c6f23a88eb63ab90760e1863a09684423668d8e21e924e11da0da3d483221ef524f26095960798b020088a46493559700b812e04c9e9e37c924f34c95be252402b007802a07946f318e825a1bc51b749391b5) (ReplayFast.packedGroup 6 0xb5498f0838b99053cf4a27f404f013814e263559b0df8376102556b355a03554fcf4a1e854cb35284f27cf84194ddd5c654f84ae52c47df4dd87de55a46bf30e8ee91aed59a59046b71ad86be59f86ba52c46b74c686b64b2470b2ea87094eecd0e8e953b302e94c94e4c0568e046f714c86f54b0cdea5b852474919392030934d497d25e897819206792c1497d25e503819a4fa53ab4ec93ba4ea54cb02f94c97b9c0c64ba5ee349480c24ea5edf0b48c3a8445ecf0af8cb57aed79e4915eb324588fe57d5e9b0e9a3d575dd23e1264d133449ecd3decdea3de58a31ff87d55a3e2423bd499735e8995586c69e6db4f373cd96194d5d35637f8e0259353575a38e065914b434d58b4213350bf1b8817a42f579f5e7926a03192b95e7c0be02e94a12bccaf230a53ef8f493ee51356a733c96a55e5d92276d89ea76c559375d931d4a6c6861a99299172d16217252a34a8929a1a5868e49d415b056829d167c59e0454ec71a18ec5411cb5656442d735a9045014c0520b5574f260a1654decf2e4de42db01182d9231cc7e231484330588413f4d70e3f4567311a974d515ca6e51550d3166a1891bac06e1ba4d732dc90d12becc922be49072068d71038e436038447b241847934acc5a59c4a3b28e8d294b9c4725e7509b233909934fcc1e4b942d734f82d548cc6e248c55571199795467c48e5555103628919e08391012d6d8569188b59685cd8668543cb0f28a427d45e571fd83412b7ce4a2b75e0f7ea9575397ce5e1448a4555dc31a11b9f0e55d5dff2d0a23d34dc8ee34d51db7a783a234c514747687f641b4a734518a7155ac7f655a5df73f58fc24ce5def70a93212d6d8562d651fb6fa9ded478cb9647891f96facfc26fa5def711944d76adf629135d7376a9d71424cb964245d771ac94ed07bc3c233c81ed1afc6be8ff5baf3929bad4adcfd64ad41ef3cb81ed475cb964758cd20cdde9e0cd41af3cb8c4e2e59d761ee401306b801176acfae58096f9761cb969089ee575dc94e1f15d7358096fd4dfd37e74d5d6b122848e1995d672ae9d6338b8115755c9828535d1b7ce801125bc7f225b5caf25a9df5726c85e21987b971bc7be2fd8ef5715ceaa3ad905d714cf2a3c991496facfd65165bd36fa9bd1711cfae51253ef23e88fe4fb5c2b3eb931d540cfd64ce54772d196d54a8c6b21a594754a3d28e1a586a6540528f4a386864a85c237088fae3f096d5708d6da3f596dd706d5da53c84ae55755df3eb9c19575d5de3eb8fc25755c1b3f093bd577d5de3f595d9701d3c63f593c16fec69a53c41ef7dd81ee30a4ffb3cb8ff96fdc8f23185bf30c780da0e7445724d83321154ef730a8d863bd570f887970d5c4cf2e0c8881a55e87b95c3d70e3f58fae5c45bef2728b1a27b5beb25a89566f55bd36f3895a6ff44a712985256f1daaa7cc9d596acd9367809dfa77f80ce6ac5baf066861916ec5ba54885c16e8c01e0c58bad4e1d3866fe5b9716ea3be17052ab16e92a96c8d18216f538725a9bd14ddd3761f3938525bc69a25b5b172818dc5168c5a204546b71af86b649d57c70a18ab937ccd4a27f97c52b7c19a2b74a472918df16bfc4ae7555ae32dea3596b7cb464bb5adb1ffa0e168be32e14a4c078758c05387c21a6f3415f0578a420f281aa92b4cfb3878cf95b4cc067b0880d5b3ca9a17256af078867158fdf1630a47af1eb963d4dec3222069a2d1ebd6ce3f596d11eac7aa1eb8dc54d7c87221b91675418cb5399e17e459a3628cd41ef02a8c0e32d8a7607b49d739989d5482c05e33f4beb4f0880b3eb93bd06ed20a2024013070846a2de898200481ba4d78ea22fa535f0a780560a6534b889934a53f8fc253b534b3eb8fd653c47d71f587f61f393491f5d48e1f5934d48dd3a2928939548bd60259b520b20187f61fc935d004c46a0708b7a2fa80123a8829d004c48600480220709ea60cc831a2078102368937a6dd50375ab9cc53fdd22e48d8fae4824beb0708b7a2c28ff632b8be906ec1c200d90368be81b94dec80604a480b201937a202958967edce6725854e67e5a576bd875272550cf0e290cd60ad98a60a9af5676d9da71e855672b5a3b05a80f23169fe68fca33168ae18e7155a2375d85f26a75a1b35ea425685d85619a5a136de9b6e14d9b694aac1164aa9a1214d855271b5a13724854671451ff47f8115681da066849a1a1549a39684c55a1539da9681dda268d85567805a030b4834d674cf5236b4c373318c35672cd6e3ae58572609855493c2964908eb947fd1fe67299d214e924d674d9ca75c854e68459cb154855614f9a05179c5e674659c31d39b911c5c7161f155174d587c20ada0714c4db6e5459b89460d1824c456b714796b604d8451663db22155998d64fdd6668585567614ebf3af8bc54e9cf2e7e087c14c4d3124e999d561fd9fa14e9c7561dd80e15597d960dcf2e1f058335838cb560bdc7e87b9af55f7c7365f7538b4e29c7d60ac53a6bc58270b487fe6bf5823)) (q (ReplayFast.packedGroup 6 0x626994e65489c2651945636f8a6e34e912517cc70a626994e65185f25828a6e1ac964d1c2c21a5d59a4266e999a69483661c24da749a92be139a2e9316dd328ba84de49b4aaf626994e644993665184da25a8a6e5294a9f626994e29b99452a1ca2262682220054a573a18a562a18a22089821a2b28b8e6914a874bf92ce25aa2e9295d89a6539936651896a29b9645288c21a6939a4a2ab99fd083c20e626820662a45c317091fd270d7c2626420f083821a66042d77919e4a36f995679282d675248435828f820869a491bac95a72b46d303f810631793f51b3c0a207a46c70899c1117cd8ba58299566518baa53940bf17c93b202f8faa53345f34d68faa4d9449b61898522ea977d08cc2324cc8fda4c742333f28231104d2d64b48fc64b24387651a2e2655960a2ea967509de24e551424b1ac895a0929329099d522011424b7898f82788414f35e8f5a54f406f68885de1769ac5011dc82011905e3a1814e14ca2ca1a7806e09d838670f84da72d826673797ee41791560928eba4c6932a3f18f824c98f52739424b04980560928cda7d29fb62a18b9a289809e0248c2a19d8f4a0b79a2d0e1c14e01b82768b2905e45581760268056049848e03d80fe9018c5a26080367a594622e883160b0a3ba55e8b0109dd05e02d8532455826612d406f417806e05d806e0539ce2455804643a98fe1399cb61b2a1b23e6a2ca35e884214c988e1a78e8641797ee57c9b7a4cb8eba2a181263a3960e498834a4c8406f0539ce2455804643a98fe1399cb61b2a1b23e6a2ca35e85326239a8a737869e41783866de827673682da01b9cd50e1d3063819339053d05e04581860458e86011905e0539cde0e19c3e1369cb68719cd617c9a8a1048eba1269cd917cc05608f80921b143870e1814d099c2666de449b0858a5e05c92fd104c26e2e68a2602781060dd837e2e284122c44387417967e0e1414f738804643a8d7a4558b3a5fc905e1268eba5fb9cde73698fe6a284e60b69cb6735884235284f20538da5126c04643a97f23a1905e455849a1b497ee73798fe6a28dbe139820e17c9cb61ba8d7a2108a221b29cd67348d3a3e6895a1b390b242d916e45c8d023838aca3e09b167398f4a62b46d3126804643a8e8641791561ba8d7a73798fe7359a8a36f84e634e820e17c9cb61b29cd23e6895a1b390b645c8e0e3e09ce63518f5236b8b8639546cb190a2a5126c04643a8b3a455404772080460e1ceba3f44047417849a2a78a86011915604986ca14ca2ca5fb98fe092838659f97ee04986760b7960e3a39b791b2d05e034849b7388046417849a09d826e63844b782a805663f449b3a180464179cde63f8dbe12684b66a246c703d837e6de44b717c967e2899c3e4b78aca2e2449b01198fe0e1c0922e6905d011c046720424b3369179034c1860454047011905e05d824a7368226034424b7208e86011905e2a78a862a68a561b19ce20929cde7359a8a36f8d3a08385f20e19c3e35a958241e9086471917244190b23828e4e3eb86d10e1d05e2a781765fb81168b29156417812645e864286c8f9a25692d9092c116738a2ca3a19156417812609297ee737838636f9c3e12d91790e1cf1688083860f084991b1e11e0114387191a155011dc8241780463a18eba3e9406f2608126352806e13c89c239ea0aa79f8b960a795063a340d33a18eba49e40cb089820e6af404772086ca1ba8e861b180ca0e18f52738a2e256090824039cde7359a8a73980463e080d2535898a53946c71ba86c609286a2455824a0498e7636e8aca5cc8b8912dcd6a173864e12d907e86c4e5335a8e5212d4e8f0fc83ce32d4e7b1239e9e58343877379ce26a28dbe35a958217a820e42191c644190b239386d23ed9b7a09d838536ec1164558e7a790958217a82d64218dba4418526340864e3e6a1b139edce22abcdbe0b546c77378e8e73785327359ce234e8dbe35a958217a907a42191c645c910642c8e0e3938fae1b146cb1b28aae04590ba76e9dbe39e900a53450bb3a18aae04586ca5349cde402ce0653d40cb3a19cd67389a8a72d80460324aaf1b28aae7208e8605c898e49e4e873a38e8679046cb45586ca0459c827379ce270f988e6a285f24028d7a8a884ce8ac84b251b801e3819205032c08608385f225a80ca1b4500b190a1b23e694fe38194d91b2caae1b29c3d263c20e6a246cb14c8e761ba915635e926617386427209cde7359ce26a2898e73486ca36f8d3a011895a42e94824028f820349ce62798d4667446cb08386c9499dc827389a8a08385f205c92652abd1562ce9c3d263dc827359ce272d9a8a08380462638086032d0ba40280ca0cf9b020f89b7928ec62a3798571068c08608481a115cc57283143c72ab8a9247482de376848e83b81260158aaa350931619d809208f83c63859f523dc8d767c98a3a7f15317350848e83b809a89e8b3a01591d20f1931560fc37686e567f0268b99283ca0e7b44b9b015826e60f42d75609fd2) (ReplayFast.packedGroup 6 0x35803e263856a0e182767b08eb6210870a78b498f4bd80d51c2c8421c28a6269248ab1a880d600f86da1b7849e2c088aa0e1496b75c922d22aceb68a48da22108a9e78e9a4a2a29e2d1a8c0d6635803d035c0d600f40bf054928202f86a11bac4c6132801a8ae404357a80423eb96bd054c6ea05480c657a92e91bac0c202e95ea7b846a393494ed09dc276894955a3f09561140cb965a644f3735849b126898a75c40d73ad80d61b886de04584f2171a28e140985e78e9a4a2c08d9a36883862989e2e26c89ba335800a45e450322a84f303582723ad8b0236884f21a88385035ceb639d86ea17185021738626188861e25a9e4278e9a4a6b09e22751820a0438ace0238f9a0358d0125ac96a73645c7171920d140c6e61ba8eb622a9e3a692898e6b0820a08c8d9a36883862a18a6278b89b226e9f3e3358c4e5b2800e6d4a3fa1408f524c2a1e5263ceb678e9a4a2c083863668da22989e2e26c89ba7cf8cd651783aa10648ab22a896b0e18a6667848ab3ad9cd9210e3e22998a5e69046eb7378eb62c0838636884f21ba470b78f9d6e18185fa6af907675046eb7368a5e735403f00f8fd1013ca6e013404357a96b900fc04200f8e9e76d9dba7209ec276c8a5e0b583851b2c2126aa46c70e0836230a46a37059c0e2979c111a5ce9e54886951a2cf0664645233bc8ef9104c172045426714c8521010cfd200f804209982d641742670618176099868a045915687d865286c895a2a18e9e104468b1a88a861a282751a8c1164a38fc24a646975308295140d2b24ab415349692563ea9251010c0422c0815200f449b021898a48b433f8b19669092ca8677d9ded054c5c24178e9e3668da209289b20e181525ac846a0cf8e6e19486568c88296256a292021922e140a2d627d940d0cfd05e11c849a3d496968ba94c20cf896a48d449b11c905e1218d9a1708de63a789827c58d6e34c849a530881e56f924d126cf5e8ba8c0225a849a48d95be6289585054c636256896a75ca3228ba86523d4a3a64a8815257a8b3e78a40432c0803e548804118dca8648b80862d1a0ad179ccf26b4452b1a78a8511edffa7a94043455848e37981260108e6e39a865226095063a783863668da2615a0367c58b9e8c8895a11e8172045852a39ea2ca73583b638e86ba48b898a57a447b2569156195812611e8a8605f80ca04180fe31797f24fd447b4558652379811614aa1b211e895a2a140434558de6123a1ca86f83b605c817e3a799ca0e19e763668da239c86361798c8201086a27d58b05010d19a58c90ea01092821a586c652894b22cf9949179c5e61a8810603f8c5e0098dde34c8b9e4fd46a303292822a190ea4e1a2a64b1463739c83b60fc85e618d8c5e2608dde7a78d329168d3e2e78af118dc10611d80ca7dd928289b90e9179cafa46696327d490ea17945eb7fe8461179ca16480441373682166a2423308c8411176c5da6a785d26a645db17685e512dc7c63cc9855126d242379923e18d447b4179156195850226384b5032c0ca652821662a403f00f8fd1011c32a1ef403f01182d6011803e3ae8a0e76c9dba5489a1e29b838770884990b5c2660b542cf04b81ea1b38f3d00fc2ce00f80460b5c2d67b097010b5cb2e7b092f601ca4750b3c03e01182673538186826420f0c48479052dfca881403f01194c200f408757a962900fcfd2011820e3ae8b867b48b1607f8d4e09985c23a18b0209285ea00fa3a63d4840a11c825e021895a75c9b4a1b28a22052815270842cb3f58fc25b741530b58baa78d414b6909e326519e2e6ae85561379ec5021d22e12692360b59e360b382ca0e18baa6909e2e6ae85563e08086043814a4879216406403f68d9a0664d9e06780a2ea77e803e0548d3a40891ae22a45eb7b4896a48b849a17a948a10245eb25a847248d833e0b185ea52c962a139997117ad81e57a449b59396523ea96410cfc2d60cf8a9d0b5db526668a6e6d3424b3138cd6399420f0118d4e09985c22c082d62798c56368849a3d4a3a67b086a214c8e862708bd20838efa49e92ce137868e4a4824a1908a21083ce86083821a2ce9a4e6929a4269499fe36f8d3a21084de17aa2f6520449b36889e67b08e8627086ea0869a3625a84e652d42d70b58b020118d4e09985c27b48a563d48f5a8e98bd21c28efa2ab97821268a221379281288dd4a74f8baa6c6470b7b48f5a353a3a63d48bd23d28a2236a8b8e2c88d76005985a1c24a570119ed20b5826617086ea0838b3a2958a232e28eb90b5cb0201182660b585f33688fd10b5caca35385c27b48a223d48f5a3d2a3a62f485f20b58aaf651960a4c042d73d48f5a2f48cee2b28e8612682d64a084de7519d3e3e093012a1e0b24b5449b3d48f5a2f48efa12686ca0539b4a5c4895a7ae45f33538aca7b48a228e98cee3a1820e17c8b3a2bb8a85288ca221bac6ea626994e64d994625a8a6e4af46eb369896a1baa2ea316864249b868e4a54a233a1820e2ce8a222ab49c3))) (q (q (ReplayFast.packedGroup 5 0x3768d4238f8d8e2268eae3aa89820f1848e2858472363889a3ab89820f18dda1238d427c58d323688a22313868a3c191e22074a233368eaa368a1d62ad8cae7f38419285c29a7c780927f745b7368804235089827c581061b48c5e4fd805601685b638b8386283cb462cf897b77b8a8516dceaa2608d4238f8577336a45d061c576061934915dc03e35082d63768eae15d8e350b5c5b653082d503fcda203f42d73f4897a2c0803e16d8d5a3aa8da24d280420b5a3a63d48f5a8628e2e0e19ed25e58bd225a849a28884de651498f263840927dddb22989db5270d99a6908baa69442d70b5991274c84e6748497b00f90d216d45db58a8b1a59645b73f4934a16d897a06189f609d85da270823e1a3957127dc97a16d827627086931a386922a149c37489d5a17e9dbd16dd34a00f8eaa736897a27085b619b803e38b8b162c08da258c956a01090ea5e549c325e866e045a12e061973258c498f10683aa11d497b3f489733ab803d20aca260a046cb13284c6342882901bc06e6f140cb03286ca64848ab3668b01212c4da3e446cb1b29db5025c09647745db1768971136cf423d384d91b3cf4a3d69f4a136dfa61b442d70b584de13699350b5d9221389da108cd2d60309635061d0ea72041837b5928634391f1059cc86422414f322a06d035df6e7d140cf8b48f19021c16663f403f3f4803e0b580d500fc0ce17180d600f80861238cda92d8eb62af8aba3248cae28f923e106973201d8d4a2c0884a1208d8e7c591d68c3991a56f881d021c0ce171848e035803e1b786221898cda92d8eb62af8aba32b8a42105841a2c0807636885ea120884a8c38475010c04202140cf0338ea200f40cf5cc80d600f8eb6635818605d818233686e627088aa27d80ce1228d7a41d862e1879cd27369a8a0848232366883a2a1895605384828c38f5272d414f0ce8ab26ac8c92206814d033c0d600f89f627088aa635818203384828c38b024d28f52059d27272d40cf035818600f81761b988aa3ad897a63581663368ab279e8c9e3248a3e033863a7fb81ea1b38b0200880aa26340cf0ce9cda6a29cde0339cd527dc0d605d89c202f88a9270c0d600f8176635818203f8106008831e02789c21209ba62e58bba2c08f425fc8c29270c0d600f8eb625e8cda2ac8c9e3248a3e2c0898f3668c5e58f48ab00f98d663f40d700f8ea203548431e1893d1c2dc9e1cc9b011a8c80606e87fe4e6456b13284c634280067b640d722a86a2) (ReplayFast.packedGroup 4 0xf857610781861228da20f384be13c9316015867204087964b944f312f8eaa3508982122829e5fc816a05d81720fc9fb27a58e3e2e88dd10f3cda20108eaa107a27a0a781760fc83ce0f894ca0e1a2d213c49733f48e9200f45773f4897215d4aaf17696411b1cd1e38f457715d86c60458fd22ab818600f8d423aa8296026a29289ea0064d497ee8a7879e3768b0238f8f5a82e92111b1c5763f48982061803e2c0848a7148d7a3aa8f52368914a0a5809a89e983e1e2a3c63b745772ac81163f48aae2608186122803e35e8d423aa82960a6809a8a4a27a4d497ee8a78dda1e98b0238f8da282e89e21b1a1ba15d4ab300f8fd22c08982061848a7148da20108e2e0e18d7a3aa914a0a5868a871849a5309cd52abc18600f8d823f48e9a3a5829688f864a4829351176c5da2cf8b1e5894a9f2c98b4e5964a8b0df881d0aec2ba43141873f4803e3a48185295ccda8f349f727d9a1d28fde1e68f8a627864a233ea9219285c3267ce45b70ea9191160c01a83543c700390c50b5c05a60fa1e27f2801e0278502326901d061c2d6061858200f41873f48b02061803e0b58dda1238eaa363889a5fc9cda16d83c61638e2e87183867358a6267843c700f97f2)) (q (ReplayFast.packedGroup 3 0x3aa83ce18d479f01b81c6225818619193521308b023cb89823f4865a029848a00fa18a7b08e2e45289721e2879e3688f523d689e23968edd25cc3863f48b0200f8da21a28eaa03283ce1769e29225c186686806d032c1020e1406f06180ca01ba2351b1cd0a1b145773f592f113cc3b622543cf0e18d6627d895a28f4103126804101bcb0200f8fd22608eae350818635e806e1228da2032809a041a27a03f881a3e4805e0159352376864234c8ed23fe40cb00f8fd23ab8eaa032824a01bc57601b827200f841e6de406f040803e25c857683b806e09d41032c089723f48982) (ReplayFast.packedGroup 2 0x1b80a6122803e0f3841e04788962c08fd22608da209098fe02f8c5e20694627e842430909b790f3c79e225818601b86464d484c22c08f2e2608fd2196934a122803e8628cfe7b08e2e45280720e183ce2068fd22c08da23d48f5a01081522f4849a65143cf0e18fd22c0803e368868a))))) (ReplayFast.packedGroup 0 0x3f00f920a02fc18601b80a64f58186))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(4,4348802641728185489),(5,14315832778760),(10,11978433962127),(12,13079693835915),(15,25279154748),(16,102472),(17,1163494810061402775557252),(18,13491068016645),(19,1967092831817308682),(20,2237906735346757653),(27,49355836),(30,29583825061),(32,3429222239252329096),(33,3393192273727485993),(34,62773932),(37,8670640303837831),(47,25279139900),(50,28507738181),(51,8777777462478996),(52,53811756),(53,6697975103963276),(56,605413898233909788423824521),(57,6484940154806917),(58,3912966606691853),(59,7083074480842885),(62,2032750367912719618694),(63,8777489407347844),(64,28506626629),(65,26883465353),(66,25682068111),(69,88108),(72,8811378329066123),(74,17066897764409),(82,4493234826573582980),(83,16245767616140),(84,13764334211593),(86,503830906493042760398480014),(87,14112637395595),(89,17280318675596),(91,4511848055745124499),(96,23399061157),(97,49368124),(98,6239682891160201),(104,4866742897996469257),(107,2300626340998508272790),(108,3501489495608205956),(110,33325875769),(116,3735818307338051204),(118,3735817413582200452),(121,6133853018201734),(123,310088095796177361099995032720),(124,14179607584911),(125,211743),(131,1127379202644706617887),(139,7223873149877777),(140,7046786682212873),(141,1985002155293291025),(146,73744),(149,3771846210603000457),(152,2272956330990003364495),(153,16105367754285),(157,89134),(160,14389256466569),(169,4511953607518947994),(170,55399466),(171,896201130673089572912),(174,25012299415),(175,31590016667),(176,12252775786643),(178,27405883457),(179,1163753641891089874493583),(181,603208608390505676856957065),(182,3912966614556169),(183,4006951489216804523),(188,7507624616864913),(202,6838365632402564),(203,3843905730936127647),(205,300138674135202012910626620570),(207,27674319936),(208,19248976242696),(209,4403894786731016),(210,14112633700895),(211,785376304128700459016),(213,16309915047562),(217,4439367421650092697),(225,104524),(227,12665898739848),(232,1182763120097559780877466),(235,7507624616862340),(236,6552827325610549),(239,3429291990329409695),(241,25012299397),(242,566865534806482019595142283),(245,4511425704497851021),(258,25274951820),(260,38083116),(263,62212749),(265,27291900075),(266,33468270233),(267,5156593958729039374),(268,19662099983374),(276,11016497343630),(277,12599194369690),(278,4257602339525957652),(279,4439155489703537726),(280,13078081645710),(286,3500504195612087428),(287,4087238671737352),(288,28506688132),(293,49629837),(295,51730597),(296,59853444),(297,8248834508543653),(300,11980319313541),(301,583832997001668222795728022),(302,10351222040579590),(305,24473325190),(306,30917876903),(307,30915776134),(308,30917873286),(309,13150431563407),(310,2301040990193526575748),(315,3418182885061137),(316,17205419931306),(317,256604375015433278239280132),(318,64327865),(319,4087238671749649),(320,8777843493670038),(326,4511881036793994906),(327,12805221734026),(328,7468999295396368),(329,16103756617354),(330,9904207452713),(331,16105367754378),(346,12530343825061),(348,16104159794829),(349,7046783060443664),(350,25412061740),(352,13764334261897),(354,31859234348),(359,25413622316),(360,31859237420),(362,31859231276),(363,33350343347),(365,50162843),(366,16243075668650),(367,8315629300946988),(368,16243075667084),(369,16243074091148),(370,965210992376064790042756),(373,4403900197238269999),(374,14183077026368),(377,1163698193149439382459524),(378,1792762621682010100868),(379,8597930790430773),(380,127689),(384,7259960295104138),(390,2787442124183145030158),(408,12524015878198),(414,576432808625660978265873423),(418,17144231078584),(420,19340221993),(421,8495881293996686),(424,17062846294569),(426,15138994594437),(427,8315629705185425),(429,32250052657),(430,7473132524833344),(431,9857474078457369),(432,2001853407536357385),(433,31870261420),(434,24473325221),(435,4493410615422947972),(436,2301059004598746944132),(442,12530343827111),(443,16593392080073),(444,5985183653010102801),(445,32258727981),(448,4439367421650088597),(449,2127673134846066193),(450,3392981027888591413),(451,6592073953781907),(453,4440104917056171155),(454,25012299413),(455,32529542323),(456,32528492178),(457,32529540754),(458,2226677025043123094682),(471,548644650502140644844564),(474,3429009538486136359),(476,6697285086953527),(477,10911423485731878),(478,62738063),(479,8776053820306068),(488,4439649723683007655),(489,8706650916089506),(490,2051487105161052909223),(491,28507678796),(492,13081444705446),(493,8811239547181722),(501,12527360829992),(503,12527371059769),(504,17066897736249),(507,12527377612857),(513,39907897),(514,10462431314456),(515,8493546444507281),(516,8318039591262733),(517,16315023723140),(522,28093788297),(523,12944274440245),(526,4295746193206367394),(527,8596278272615957),(528,13150433142446),(529,11052161512006698),(530,1177920632299684752331396),(533,11056284949038618),(542,17144351644830),(546,3429363253768696978),(547,31859234459),(550,31870002859),(554,123621),(560,1533938094008709640),(561,28369305752),(562,32274502701),(566,12806295993407),(577,4494077744247561881),(578,12803062398519),(579,2310066204542032763051),(584,12806283623967),(590,121),(595,7825802245004455),(602,108628),(603,5766898775894546985),(606,37797904),(607,7085755747341444),(608,195),(611,7753501561135244),(612,52260007),(613,4494043246801800857),(614,595737704638642486757102212),(616,17141943347913),(617,15146926024837),(618,4088064381053465),(620,15696548434117),(621,14595962014340),(622,15695473642116),(623,15696547383940),(624,2254040223951671818252),(627,16589229743761),(628,2272956118991088459399),(629,16592452526734),(632,15833181032070),(635,2996179539627028),(636,7586881547922321928),(638,2092913041245245960),(639,8670639496202902),(641,8670639498302102),(642,9856648233628182),(643,19348625993),(644,11084274406020),(645,21516592782),(648,21910831680),(650,4403895599917593),(654,32124524173),(657,8812479994764970),(660,16108059989642),(661,7332463243241612),(662,8670639898856598),(666,498976313784963450101896326),(668,6362888918982235204),(669,8811239142405263),(671,2093475991198667276),(673,37781520),(674,24878072457),(679,14167104061457),(680,48589849),(683,7262026292306496),(686,16245767637132),(689,14937676148390),(692,14537822081400337),(693,3418322745441809),(694,1750498178957590033),(695,11760318273576465),(696,11759150042745870),(701,4511425016225940122),(703,32130567823),(704,248),(706,16383207117966),(707,16383207115918),(708,16383071587470),(715,84612),(718,44912271),(720,1755797851648692921478),(724,3948149370017293),(726,300165270244437875010446378126),(727,2273369605663295614101),(728,8601302889474189),(729,10915890115400217),(731,8318657934729868),(733,16383071298190),(735,8670227180915862),(740,11970670340647444),(742,28088537734),(747,1163827537165161588665478),(748,11969020535539732),(749,13150431041165),(753,16797136956100),(754,32943220915),(755,7332113728708616),(757,16797136160916),(759,10913279717174822),(760,1737368275414902446212),(761,1356446416869584292819982),(762,20426293784),(764,3753480931387678761),(765,64342227),(769,8494029762536073),(781,23380213668425),(786,3970782161138690185),(792,5766898775895075376),(797,7444350963068204575),(823,24202299085329),(825,13449173917031486),(829,33752983738),(830,4367980190407951522),(832,12886153900104750),(833,17273598859435),(836,32677943980),(837,11358345694340),(842,2272956120090871411350),(845,1173050752139017754),(860,32408182473),(863,16451656322694),(865,8142874722520726),(871,8531210899129506),(876,17143962628249),(877,41755271),(881,2272956331818542517910),(884,8354875116201114),(888,16451657373322),(892,4440001567403903638),(900,123623),(901,4511953607518925965),(902,2021452479462383629),(903,3320852777869253129),(905,27831131807),(910,17209721459866),(912,27295045803),(916,1035021001272032513545),(918,17281662946454),(919,4512095310435940013),(921,7755433908474021),(926,4529722125584520842),(927,729819441663666314783),(928,13768767905929),(930,47795877),(931,8811376984801933),(943,7755433906362533),(944,32677140652),(945,729819441732653963807),(951,17212950832818),(953,33341631040),(954,5047133657292357145),(955,7507624615810182),(957,4439367835574685334),(958,28491950096),(959,4403895196725768),(960,1533938094001367048),(964,65137364),(967,1533938095216669192),(973,8140671397224086),(974,13150429730447),(985,24997328448),(990,33752183979),(996,33484271257),(999,16311526971047),(1000,41451550),(1004,64346835),(1006,25549696675),(1011,8598477860841557),(1012,240),(1016,32274502860),(1017,16104159270543),(1018,2292126543291641391),(1019,3357092694981161617),(1020,12944004431925),(1021,83552),(1022,8773990094824601),(1023,41759374),(1024,32931145362),(1025,221977),(1028,64320152),(1029,25146768911),(1031,1736881675548913899652),(1033,33484286612),(1035,14112767423633),(1037,4257883677061574701),(1038,217873),(1039,221969),(1040,28642218644),(1041,1750638642908635662),(1044,215833),(1046,13147069030543),(1047,16243075664012),(1051,10102389892739120),(1052,221983),(1053,46485135),(1055,5318195852086902318),(1059,1533938095216669201),(1060,1163753714160272790331529),(1061,25413634697),(1062,4006951487470918827),(1063,213805),(1064,217901),(1067,196399),(1071,8493544427823758),(1072,460281344407663923742450826),(1073,25012299410),(1074,33350338739),(1075,1163827536953777647329929),(1077,213813),(1079,4403895196725782),(1080,1071499419315083438612),(1081,211767),(1083,215863),(1084,12806297307780),(1085,211771),(1086,213819),(1087,32932193941),(1088,6203463699599377),(1089,208751),(1095,17063668122142),(1096,14112767685772),(1098,25012299399),(1099,55407795),(1100,3843905591751811718),(1101,14658763827340),(1102,1792636978496113550468),(1103,171853),(1104,213837),(1105,600638189814056498201),(1106,4367980190405057186),(1107,217935),(1110,2092665373828857369),(1111,6147316337618237500),(1112,16313948932740),(1113,2309849960703451027098),(1117,8318033647131149),(1118,4006951485453719178),(1119,25543392910),(1120,8315629300946989),(1122,8597655107217461),(1123,220001),(1126,30915776143),(1127,3500962348502163076),(1128,3753832774570418830),(1129,6626779710703756),(1130,25146769041),(1132,8811376984816277),(1133,8597930794108981),(1134,17143957401784),(1135,603204246493442935081223322),(1136,1016519721563463126084),(1138,4511425704497862283),(1139,16868142848172),(1140,31858448013),(1141,603189996239213113683821722),(1142,153671001157223430222937863046298),(1143,4439367835568378503),(1146,213885),(1147,15147331818117),(1149,211839),(1150,41452062),(1156,1178142553051450968714374),(1160,4902736579503858184),(1162,4902735616621683214),(1164,8494029762536078),(1165,39878680),(1166,8385585190298159),(1167,27295046827),(1168,32126883471),(1169,7047339122372617),(1170,7047339126856216),(1175,7259959083433999),(1185,45173380),(1186,11689812091492881),(1191,126709),(1193,3753198286430084236),(1194,16243075667108),(1197,6554201849361424),(1200,17273598858895),(1208,9436912354597380),(1209,4492423663213421197),(1211,27952979976),(1218,32932193938),(1220,8315628494592045),(1229,17209454072986),(1233,3970782161138690180),(1234,40),(1236,12942928595084),(1237,16520083439661),(1239,2051559162755627185835),(1242,4512095445861636762),(1243,64345812),(1244,4511354096107732634),(1245,12530323849255),(1246,8773508116862617),(1247,2180145022593368354871),(1250,4257884089378435117),(1252,10464725375625),(1257,8777701752139430),(1258,3826243860237945368),(1260,13756786811401),(1262,61688469),(1266,15347807691279),(1269,45698694),(1271,5563606027227166),(1272,27563743904),(1275,11978420552255),(1277,4439367835569164935),(1278,13766348841097),(1297,14521590422153),(1304,6836921314907270),(1305,28507738309),(1308,47270111824),(1309,7186146027409937),(1310,6556135951508111),(1313,4420963654821812268),(1314,84629),(1319,12790563360799),(1322,17143521649169),(1328,84617),(1329,8636831934548116),(1336,17144231325849),(1338,14872049166469),(1342,8597930790436917),(1344,9912541544976),(1345,27702433451),(1346,25543126161),(1347,12599194104974),(1348,6485212725006887),(1349,898968500044476524343958),(1350,1163698012723294935003792),(1351,8742383975215764),(1352,84621),(1353,2310120247737564354731),(1354,4849821353400899628),(1355,27824829063),(1360,1984404021099373068),(1365,7226149641728657),(1370,16313948932749),(1371,25543392918),(1373,1995748864086720455825),(1374,17139651929753),(1375,32392946220),(1379,24202297252425),(1380,9912272847409),(1381,13763663172230),(1382,12944132085897),(1383,33480358101),(1384,30659676804),(1385,16315023723145),(1386,33480339607),(1387,52),(1389,14112499252884),(1390,10068167992557078),(1391,32812922551),(1397,47743542),(1399,20434420248),(1401,32123213479),(1402,52478536),(1404,25543126158),(1408,55624276),(1409,4403896404685334),(1411,17273598334602),(1414,6203740968473105),(1420,26881104521),(1422,3752809667569668625),(1429,1765057322370140020364),(1431,32400841389),(1436,28630131333),(1438,8493544830476942),(1443,595813474639678891703217193),(1444,32932195507),(1445,64309909),(1448,31859242155),(1449,1182799977204654135915670),(1450,13082109488277),(1451,4294723090647962783),(1453,3356812046250360470),(1456,12942523050129),(1457,6626779440945284),(1458,32805857940),(1459,2180488036345503111844),(1460,16588957899409),(1464,16105367754383),(1467,14661986628232),(1468,6697975101866124),(1472,8317625661735052),(1473,1948551218563944980),(1475,122945),(1476,17139653766809),(1477,16240656597037),(1482,4258094783294110765),(1484,123593),(1485,49640493),(1486,16524545476653),(1488,14864787777672),(1491,4294759441364491396),(1502,8773715216656025),(1510,1021823814835202903576708),(1511,13763239490057),(1516,6627328390146101),(1517,25144677932),(1518,8777841881485974),(1519,600638190227451559449),(1521,4258624337328019593),(1522,7858783025449001),(1523,7328126363509257),(1527,7436156620010037),(1542,1948551218833166868),(1543,6677217972756),(1544,3429009824908079669),(1545,3320429744672231961),(1546,3176526770819062292),(1547,3320924260654934576),(1548,1050398291188904394306698),(1549,8773990094818454),(1550,15349724569665),(1554,16661580176551),(1557,8531211577286306),(1561,7046782928591424),(1565,8318859921611277),(1567,4401505868383805997),(1575,4902736166918562316),(1585,6885977045511994415),(1601,55939717),(1603,4401293662086260232),(1605,65073249),(1606,17144231340728),(1612,164639),(1615,2254760379191422638634),(1623,17135753573012),(1625,14868144796308),(1626,64309897),(1627,8601357543961),(1628,2996179539601416),(1633,1921636923615767436297),(1635,1626381143155489920020),(1636,2254039801739206746124),(1643,6204153852401709),(1644,3320853479591800877),(1648,8596278273665557),(1650,16593129939120),(1654,4257672983145899053),(1662,4402140014942677037),(1664,785376304132459342856),(1666,4258096021049998381),(1668,6626779440693293),(1669,78686528399136379588796372797179030),(1670,47795855),(1674,3212767088534905901),(1678,1922143406373879489165),(1685,4401716975675664944),(1693,14661984791688),(1707,23380216818196),(1718,9855271826630673),(1719,7327705597223432),(1720,16589230005905),(1722,6836922119430797),(1727,2253931361294928862761),(1733,2272956331818946743958),(1736,16241463478412),(1765,8636414237432490),(1766,33737500306),(1768,1163827537165161588667027),(1771,2787748967574243398161),(1772,43321389),(1773,2253715540356401225749),(1774,43330093),(1775,59853357),(1776,64309805),(1780,13081442861121),(1782,32932979365),(1784,3897666902268392072),(1785,84525),(1786,21231862302),(1787,5851778945556),(1788,7612490269926023),(1789,5769080413123013168),(1790,8671556035117),(1793,20434158104),(1794,62212653),(1798,12530331729959),(1799,49636005),(1801,6626366317419021),(1802,9912675500560),(1809,10874748174878),(1812,4494292362021395106),(1813,16589494765708),(1815,4421882509936655020),(1818,3753621256284446765),(1819,595950589974333982390181014),(1830,4438204754943628950),(1836,8597929985124405),(1862,2226567281819565497482),(1877,6168417304649348),(1879,4258306302629927437),(1880,32408705580),(1881,8493754890655788),(1882,13080368858766),(1885,2171499380147937171098),(1886,6203464102778889),(1888,1792258147742279864452),(1889,2217886527369828997274),(1890,29968112265),(1895,33334569609),(1898,240586737421076591981301404804),(1904,2254040225876890908720),(1914,14183613890600),(1916,5588619768545176086),(1917,19352814096),(1919,898968500044133058552969),(1923,1995749427243638925457),(1941,9856098070964232),(1942,32528492181),(1943,13081841319574),(1944,9893142582298644),(1945,8773574548860040),(1946,17135753573000),(1947,12806291751487),(1948,10103969626205192),(1952,27836912270),(1953,14247790450827),(1954,213845),(1955,181077),(1956,7084724688596113),(1957,13353362459780),(1958,2649308844859670951455),(1959,8847113526539938),(1960,17271987721866),(1961,21516594318),(1962,8493750586253966),(1963,21380014734),(1964,12798900862495),(1965,8811378329081483),(1967,8495679036007052),(1968,101029),(1970,28506688165),(1971,2310084218940549592243),(1972,27432946341),(1975,11970669398223385),(1976,3608237634954211337),(1977,3607952854056443913),(1979,19662509981206),(1980,8597867883039),(1981,25146769567),(1983,5047132006406958088),(1987,11016496292491),(1988,15212553781407),(1989,8777913827689634),(1991,14112767685777),(1992,19662509981209),(1995,16797136956052),(1997,2291245556770288148),(1999,15695473642133),(2000,22967089928777),(2001,15143566917772),(2004,566865534806481813436712090),(2006,8495679441559727),(2009,1894291771749365517444),(2012,14661992661145),(2013,25146769038),(2015,24202295128593),(2016,33484271767),(2019,43323949),(2022,51726893),(2023,7085412153373329),(2026,23932512403),(2027,43325997),(2030,14658763825797),(2031,3753656852438917768),(2034,28494080647),(2035,14595412535945),(2037,14109008013457),(2038,6732745409637518),(2042,13078217176217),(2043,49888921),(2044,24202299088921),(2046,6836922120737924),(2047,14662523495045),(2050,16868546303148),(2051,27971127435),(2055,7047339143139972),(2058,23381421615641),(2061,15695473642125),(2063,38401764895),(2066,7612490271502984),(2067,16998448837256),(2068,3176173268814012943),(2069,6836922121267857),(2070,3500961729889246852),(2074,16864778488452),(2077,16995225774216),(2078,17213353486002),(2079,16593123120273),(2080,13837351069841),(2083,33753787108),(2084,7261737451814929),(2085,31859237520),(2086,30646815373),(2088,10066997341336081),(2089,19661164658193),(2093,4902736167321215502),(2095,16589230792334),(2096,159513),(2098,1737350825481400819340),(2100,3500820990655270020),(2103,4348694951190141064),(2105,2236207379969595496098),(2106,473643229883098932351881456655),(2109,32931145365),(2110,33199580821),(2112,14592593963652),(2113,8597929985130549),(2115,15904052192406),(2117,1750638641696484369),(2118,8493682135212680),(2120,28494080651),(2121,32928516740),(2122,32928516757),(2123,6626779440683053),(2124,25547325073),(2125,11759150178277902),(2126,25543392915),(2127,6626916073285685),(2128,13081841319566),(2131,3500961728144154244),(2132,15143559839372),(2134,4348800508206601866),(2135,16314218419850),(2136,8388202041261710),(2141,10068167589903894),(2142,32805857988),(2146,62216357),(2149,4257672570829038637),(2150,3428587326020541993),(2151,16448965138603),(2152,4403828864802940973),(2155,31854774916),(2156,4258096021861596205),(2157,11083872014982),(2158,13764335571590),(2160,55937177),(2161,53578377),(2163,7507624617128593),(2164,14112771093652),(2165,55675529),(2168,26883205769),(2170,3753481068554002485),(2172,3393193098364350517),(2173,32123213455),(2174,14389802781321),(2175,31856088719),(2177,17140310936708),(2178,3500680253165605508),(2180,13149894694558),(2181,7259959083209865),(2184,6555167814090295),(2186,4406517714975),(2187,29979405375),(2189,45698697),(2190,24473325193),(2191,30915776137),(2193,7858231926919209),(2197,12530331975199),(2200,6548699725979167),(2201,24473325199),(2204,14172884336687),(2205,30917873289),(2206,47795849),(2208,17059238953025),(2209,47795846),(2211,8318861532272685),(2213,19662107328025),(2215,7859057902819373),(2216,47799463),(2219,8318859116353581),(2220,12805221734029),(2221,12805221734053),(2224,14179607584389),(2226,8318861535430701),(2228,33476151444),(2230,14320680120977),(2231,8811378329097375),(2232,33484286660),(2235,2310156276534588028047),(2236,15143559574164),(2239,24607801503),(2240,12599194369678),(2241,16589229743758),(2242,12874072276622),(2243,64072345),(2245,16589230805679),(2249,16929735394966),(2250,14247785994379),(2254,33350345893),(2255,13766347526788),(2256,8458418553920064),(2261,16933634019990),(2264,64309892),(2266,8388202044153489),(2267,16311526185131),(2268,32677944012),(2269,16317309627028),(2271,4257884226819512373),(2273,65137387),(2274,33752995002),(2275,12942929381004),(2277,7825802244218023),(2280,31854774933),(2281,59853461),(2283,8668436978551961),(2285,7297136859622022),(2287,64309901),(2288,1140205831450576943126666),(2289,33738008716),(2290,24989695519),(2295,8740317545162808),(2301,16315023724741),(2302,15143429023884),(2304,4349224923863546554),(2306,8318108313131145),(2307,19662099984910),(2310,15145580445836),(2311,6130748004005407),(2312,16317309628629),(2315,2198591802196810096270),(2316,16589228957329),(2317,25550747299),(2319,3158617650145859720),(2320,19662508932622),(2321,2032968233055832316036),(2322,15145573099660),(2324,21910045249),(2329,16245362606747),(2330,4295567516517883562),(2331,8495681052187276),(2332,7256652344754193),(2334,6552823029590573),(2335,7257889295340096),(2336,3718009644050841617),(2337,3718012876016095296),(2338,4349224717299053713),(2345,55405747),(2350,32946903764),(2351,2272360834531140127894),(2353,32946890917)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25121,get4 s25121 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25121 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13998ed184d7e65f79811181c6065d2460b2609ffa55b444785093721119e5d181c53a5f645ff68a982e66c87323cf42db44b9ecd068cbfe46e410f1b88116068810e40d8eb27308606182410f06899de17f86e2045810e731855a72d885e23441a31b786e25fa97e609a827a09198fa7309a8618181a2043812615c9cca731816a45e8d0e0b695a272f45ff72e85fe730828a6dd45ff17f860b6a1825a6dd410f3aca1fe7309a866dd86060689cca043861672e861270e86e21b797e65fa84260458272677860a72d855a73183563e7801a0b784ce33686c5182c426217851e34181362bd46071b88116716810e1819cca3a6919240d410f0439b75068c6e204586de3a68a3a8679cc6677855a17f9cb62179cb9043c6e204586de09c827e67798fa04391a21098ea20638b1639d9cca2c28ace54e81a240a91063408fc255445ff1b885fe19e9b7517fc5fe1829c5919ec2721b8811619e91a33ab903519ec6de1b8818e2c584263a8867a732460b182861670e95e6732519309c9b7545de13a2169fa945cc982363914945bc116234a12d42dc9823498f4692e8eee0334f3f6bc853a6624e033cf9b79009c026380453f14f993e42d8baa663453f14f854a66440cf34980ce8e1516731e8c9a103515746c98765d2513f6bc9b121529989449c3fa0f9931143cd7ea5f887325dd50eb32d8d462fd50d35f591765d14e035148e0250d50c339081260f7840660c50bb33291cd42ddd5e68350b33d196aa7ea8c5542bd87e725508b3cb893d421c98236d9f0e3bb4a234218a211abc6ae0454f474218a223fd47e3119831a33c8b963148cd6547a30e87099660e4877e3d187e1421cff63f5a451420c466207507b3ac85c52bec7f62298af91cbcf2e2c0470b1cb870941dc69a71f502312384868e391a5406c18e48a500f260848e834500b862928601a85c13fed78e6dd9b665e4894d3fbc2d27954967259803d3f1c9421269b7d3eddc7a72587426bd4fab7849b5e1d19e2523ec8fa4f9953623f953123ec8fa23da26123ed40a23e940506cc46a06c4a5b11c9ffe0eb4a1b33591be5b24a033358c4e4d141b359c81b125fd90625f8a591f8ca022868c2904ac7e204a4fa70bba2f13ddc48e8394dab36a9c2e1819a7936ac61217e9a7d2abcdaa2ab4f6f65e855a6a44f3f669855a6e24f170c89dfe3c54ebf6db85526e2449f1278ebd05edc26669417305c817a44847e70c187e53c5c32254587b12d7dd3a76b84de73394c265049973cb83222658b5e3e44eeb320a4193a1d3c258595da5bf8a2a56c4e6b3c195bd1cbe1f21d1872e6be404f34e804d397c73e7634bcf0ce93b22f34e57335817e0f89345393d91e88e9d1d38ddd7614b4ceb33a9e9a8a54a1346d871a17b43470c08345269c106284a1b6269438f317838e3d794c281347af32f8cba1eb4e2f0b480c665c43c70f190f1083cf6e3c8820d172c0761724e1f2a596cd383cf528b84e0b2469afd1c1cf221c14dff1c891b536ed0fe4c28dba0e64ddf6dc87326dd4dbb007959536bd0fe3e44c375639e8e30d438f5a5996a0e34da70309221316cc5a42b8da536ae47e92143bb11b83ba55d4d1711b8fed017c05e34543bb0c68cf20ee9faa114871e0708d223b58d09308c68a36391d50c9d6663f19661004cb7a36a8c220c9801136ac1c27c39d19369cf2224798c5222d0c22224d773ea95d1288ca2248945cb7b485c935bc4ae2479d25359cb36537423739282352b2cc522b249fb33189f933fc17633f4d5b26091a1352cf7639740531d0805134fc81a3fe468b3c986892d6caaa55a43cb75a8b5907bc33207b402f00b83c9342cba26e84cff8b69a390e8cf760e84ccb3ec9c5d25bc8b625b4c5b2479bad315c982816451b3dd8519312cb3e4ae4c03119a2fd05ece2e05e8b820534bd36b8a4320718e6e390899219b49131b78b823ae8d8e33e48e723989110f3c46a7ab83ce45f4bbb6cd9dd62ea9de52e3c3ee4604b232d58b4e5884b073818cce3e54af32c98af104ac82604a90351f8c8261f8903527dc9f68294afb23897bd2bcd28a44fa1351f9c7e60318b668308351233c8ce045498b3118cc60b4898a7988ee92b2c36e3124ab30c89b161ef4a3f3cb832220687bd27dd93231846d71529aa1126de6e126421f332821d160e326882804503ec3fa657402737f8e0650c40230ea802200980f9008c3aa03e858200180220248479056c6d6853815925cc05a84047ef1f495cd04ac7ee04a406f01b9c71245c642191917d244c91624493e920fc83e6dc460304b8646180434f031834d248dbd666f821a639490b4f4a22a52548976378e1e66d449b126a222574484b5a79eb2506449b24884991e7d3a24e389164cf46373b9a3dd126c90a4ff448b21c91650f3c33224f424306fa43d087ccce1eb4187085822262140bf087997d01bdd1215299f500fc18601b9076061806e02993d602f818601b864600f93522c0823e4e4848a51180567629a1a0c88849) (ReplayFast.packedGroup 6 0x11c97360ed8f463828cda05d9fd605786aa0b8920d382d7da5b690ba3819c9137edbfa11c97360ed8dfa72186de5c34dfb6ee9c0a6f09fd67948e065b6456b53c8766108894a5579c1a37e9bc215a8e0937ed7f65fea3967104dd75cd83b63d191ae25a4a7b08e8fca8a0423b5c78a7a08e955929ecf2256b87ce0c488ee22886866fd8d364428c7207d90e647da0ea910423b08e931e3f486de29e4ce7335849e7ee93460fe931266ba4223768e3d29ed5ae1f387666f994ee1a69c7e6db847220747831b78b7a39b9ae23ae8dd63668e3d08ecf22228831256b87ce3ef8fd223b86a66fd89f634d910a44391163198c6e31c81f643991f6450903a9108782339818e065955a5b9a30682f80420e18b46051989e08e8a7a37e8e51421de6a0f9839914fdf9a14f4f171b68f46162a46a4524daf104957e0a84bd3206995e79a82e23c540db2de86de071a11a6b89256036a3b66578bd1345d1a21034bbb0d296792e3cb8e5c54b870bd8b963bb847a02a85e5293cc56243cc26422956d0e8c2f653a42035f399860809a25095c3a2243424311b8256090453f14f8bb9218cde639c41b37028ab904ac46a04a83fa3d1921a45d9736104412b3d181b20ea91ae33581a611a8db60048cf21039086302844e04a8a4e38e88625cd8f4606c846a33583aa10390861138db646b812a2e18dad293cb863d18eee5418a4e345973636bd57e86e828d345ccd62338dae1278eb6460412b3d181b211a8cd60ea840e421844e0cc8c0a36d8eee46b81a60048cf24958d5a0a4849e1b7a1ba34595062938dae368812936be42238f4d1738e813e2188d05069c3aa11a8db63d18cf22e08cda05d9fd63458eee0698a4204f8e3a21ca401345c46a05d8b8234582a290283aa11a9fd63d191fe2e0817634582a2016967a06fa12275892860d599ad345ceae55f86de81f842611a83aa7f59bba5c5477f7d69265004c46a00446cf7cf96c9011d30a011439736b871903bcc5e33c83aa0c69fea3458ffe24f81ca07591a20e5877e0e4840e03b94461b3453314c921d430c5324304ec314c8ec1045d172045500b14c900945bc53245b50bb14c90b901ec53201e417305c81153ddcf760454e573958115127c53212745cb17281154bde0ca0454e1f38781152f4c5322f4488b14c8889090c242045415b0568115060c532060456b14c85691bac5321ba4d1314c8d1139ec53239e4d4b352811542fd0be045520b48281150d5c5320d544a714c84a516ec5ba04552f36e581154bad6d20454c073018115243c53224352e714c96b50efc5320ef52df14c95254b4c5328ac4f3b14c8f394b3c53251e445b14c845948cd23204552c75b08115452d14a045408b14c8089332c53233251cf14c91cd062c53206252bb14ca099038c0e204552b34f881154abc5325834d0714c8d054a8d65e045529b5958115109c532109480f20381154a5c532849529314ca0094a3e3fa045528b8f081154a1c53286b528314ca3a149ec5328db527314ca2b549be1d2045526b14ca1f5499c532856525b14ca1293f9c5323f952577aa8115390c53239044b314c84b1493c5327a8459b1668115164c59204545b316c8115169c5a6045457f15f8115161c58604545971658115163c58e045417f05f8115142c50a0454513144811515bc56e04545071418115058c16204546e714c86e5147c5321474e2338881151b6c6da0454e3f14c8e3d149c5321494e2b38a811545ec53245e450f1438115265c322206995e7a4899548bc8b631849f723a89f541bc8e241b9eed489c2aa5f585365fb4bab6bd8baa72249c3270922615385526979a622ea99a1489cbba1569991270ddc227085566d49e2e2ea9e45487c18240243d70ff83d53afcebe6de49833cb832a1f041b326081b1296c9822964a1b2608a19486c9826ba4f772608f75074c98207452172609e0d076c98207643bb26083b9244c9822444c232608c21160c982160415b260815939ec98239e40472608045179c982179447b260847917ac98217a433726083350f2c9820f251db26091d9483c98276a520b2609c5133ec98233e52072609f1544ec98244e47a726087a5452c98245252032609799095c98209551ff260955547cc9827fe519f260919d0ebc9820eb51e326092e5038c98203851d72609f9d367c98236742f326082f1471c9827d4472b260872946fc9827d951bb2609d813bbc9823bb432b260832946bc982873513326091310cbc9820cb51a7260a055468c982518519326091bd441c9827a5502b2609e9d34cc98234c403726080353e7cff253ea0f65ec44e31569cc671284e26424cd362499ce13899dd0a1dcda741855a67b426b0a1826a3e78abe334a1d53e7c26a5f144cf19084cd377dce674585527254d036959c812ffc7d220095c92bdcf5e2c04acf15699dd1f5c7d61f487f21ff938100bc982336802d234c8e6907941d201c8be22d94bd1b8dace6709b751b1cdde6b341bb20181ba52e467b)) (q (ReplayFast.packedGroup 6 0x3e4848a2068c5e3cb83220f982ee0b882ea0e597a633d87be0f285810c3c6f200a430b3f58029087cfde00ac02a3f4411b3bb934500ac11a00a8be9046cb0208395ae0c087f67c89066414934a282809b3688041012c21a667402b1598b0208388360c8881a122802a01290fe65783f611c805f35190fe3b48c5e36e8a1e531404b3e48b0100acb022068f2e5388b0203e881a122802a12783223cb87be190809a18b865a0178c5e3d1804a0f983da468a32a04f8c9234a8dc5012c02a1278b0220683220838f2e122996a3b887be18b84c219085ce03e83a623895ae3d188a265785fe60b847216f95921ad8df67588f6a4528f0608795a63e5804a47981f643d8c767bb88562148976372811a0c3830a13d405f56b8f462e88c9e329813e468805e17f9486462449f00a820e20d842225143cb1ea8a4a46c402b2c0848a20683223cb8c5e08388e220d842256b8d3e1f0912e0f282ae0268ef62d0984e00a87f25db93ca49d448b206832231790850f2d70e2c0820e20d89050abc4722f4420f0838b0103ec3ee03e420f0ab820e1598f2e0c8881a0c49c9a31795ae3e48d462338fd26f98bf6368934a1fc869a71f97ea0438eae3bd903624a83ee546431392f87bd0abc3ca0c48fd6587420f08382ae0f2d6123eb96150abcfd63f0961e083c20e10895ae3d1853e2e582ae3f08fd65758b025c39c0623383b63358c4e31083021fd849e4d2869a0f2834a11d83e60fb96ca122827623d896e442911207d905290395ba0d4818e5bd80c633b89d657a856a2dd448b1b787825f6848a42e91810f2c8ce5c38b02313934a1a695ae335849e3f09c061fd8f2e2e59b6e5e483ca1b79df642480ba63443cb233979209d8ffa4269b6a00085fa6e28e9a6e342af2fa88ce5c3820e5758b0214f8c4e4d2869a56b87f2335849e5678e6a10888a20c082ae25b9146442910e3198c7207d91ea903818e15784760f984aa3eb85d224a86de0f245d32c0a2d2335820e575959e39a83b6233970e2e58f4609d95ba5b98cee1ca89d6426823a40a856a2918d31157db7e24a885e09d8ffa17d9b6912ad71e2c08c4e335970e10888a211d83e60fb96ca3b886aa3e58b0609d8df60e195ba2db96e90abc42223588fe4fb82ae12a847514fd5ae157853e23f8fae25a93be23386be414911225b9349159c20e575455f3f08fd65c28cba30c8fde3f695ae22893c65c887f61af82d2413905242790d67a291124618bb27fc89862c5972623383b64d2869a25b875623586fa15784ea2278c8632a856636880c9159c34a2ad80020508565157cb1626188a2158855e37d8a5e0508aba0e1453f56b93c25bf8302581971d12ac6de0f9971e33588ce3d18c4e39aa2d21279f2e35783ca12a89ae6fe8e090abd71e33588ce3f2971a3138f2e12782ae1b794f24c880ba5e4909263442af39a88ce3358c4e12783b63d185d24c882ae14f8ce626883c9174d61a53c453f0ed9fba12ac3b606d81aa7558eee0ca870d0abc6de0ed9fd6057967a06d8eed08ecdd23558e3d083c23a23395ae1f388a20ab820e0c4cfc23eb96110abc23a23395ae0ab96167bc971d0abc4221d9823a233894256b87ce0c488ee228970e3f5961e1bf83a641ba03e19f9062419906a43e90ee45388462139df21dd84ea1748c6a2fb84aa558866619a818e3918e6e2b896f503cc47203c8cfe0a4423b1a988a256b87ce08e8fc25cd868614f88ee1088f460ed847246b8fd65c3896a24486de53f869a0ab9b6e2c584967e382a1244cc5e1d9894a5589bfe5ea97ae253a19a53f46a722895ae08e8fc25cd868614f88ee2448c421a98fd63f78ba632e86be0b4904a413905207d9e8a444a4422ec8c62063867e5c88da22ee80c9244c23a1bccfc270146a708e8fc23f58fde25a97221a18c4e2e5823a3f58fc25cd853e56b87ce23b87661088f460ed8cd612786a65bd8cee1ca8782252909a37583e60fb8dfa7cb46a71d9868608e88a23358c4e1278fd63f0853e56b87ce3b182761b7881e41d94fd1a1c23a3f6991514fc23a3f0950208e88ee56b853e48b910a07da442063911a46388a234d8c663f0876610889f62b48cde1a986865c346a73f596f51a1c0422dca3067a086e6252954e2d39dc914fc23a1a99df508ec53e08e88ee56b88a23eb8fd24c886a627d922e34d955e442910e31b81f6450a44206381965baa0be8c196da1bc96bd14fc23a3eb9bfa29e823a56b8fae1f3831214f93c243796fe3138fd21a186de23b88a248b8d36442910e4448c7207d91ea414a44206386aa5b282c60f983fa75e83411aacf462288ee23c18f0a2c1985624483851a1cfd214f8a7a08e97360ed95ae1f3831223b87661088f46228894a1aa90de3eb955e1a18e7e5bf8dd65ba8b963358c4e12783e60fb8cee1ca909a5b28dfb42e9729375c81e6ff46ab3eb93c115acc4e46496c914fca7a317823a5cd95ae23b8dd63eb8ef26fe856a37e885e5c386de1aa84966ee9c0a6f0853d1aadc96) (ReplayFast.packedGroup 6 0x1c741c73aa802204a80f216a85a22338cf244ba2fe431871e0ae801e84e8a163b584d60788b020718bf24d2416f7439caa1d09b0d008cfd200881d6078812a33c80f216285aa1688f460e18b02233920a4d2816e081844e3aa8da23638bf227883668fd81023d6987230a42073a4866905be2fe075a285008c12a8c08ffe207812a7a98c263028af616a8fd203c95ae0088402081402304aa30a33c83aa3f48e228e2802203c85b237d8f4610390ea0b18a320e18b020458da23c195ea5c1960104acfd205b812a03c85aa56b83e6081ceaa87a416f42085a21628936081833238a812a33c8f4630095f2075816e3c58b9e3cc8832071cf5a484416f19784b504ac58a1688f46071816e24d83321e2866a0908e2a6158b9e3b683f604a424305b8936168858a071878a19a8dce3f8416f071802203c88ce05b420739b96ad05be4a633c8df65a490c61c6871e0ae83aa11983f60038d263b68ed62098cb605b97ba28c91622f587ae0e196020408a7251c41c733c858a16881c623390c61c783f60078d22349a3723b6816e39b81e2134866d071c8ce24d83323cd8cf23d1912e0ea83f657c8dd238981ca2948cb63b68d4234c412b19a866610d96a501fdbde671820669c402316c85a23d1812a008824206f92a5008c12a0e9802203c85aa16c9fee0c6a3f633c8f4656b893224d85b63ff81c607881d631f84022e282fe0b0a1ea315807e0e288223d2a10e2eb42ff1c790c63488ed63428c5e2c0412b00883a60bf81be0c9893604a43270e980220bf88ce0ea81be0788b8a0728cf203c85aa16c8df6108912e0c9812a11583f63748a5232d8f623b68726003a01e4bb842e4be931e49483463be442f08699ed0c9c3260e980220bf81be0788b8a8fd80f21689dd277893aa2f3842d108c3a600882fe06f84228bf812910bd5ae148931d108c3a600882fe06fa3f616a85b20f9843a42c83df041807d0c9c3a600882fe0ea81ca07581e206fa3f633ca4ba3ec8d5242d8ece2948cb604a83f611542ff00883a616c85a256b88ce0ea950e0f7846a0a39eae0c980b60bf96865ae96d65be93be1f79a010f7c0220e9812b23395ae25e83265a196ba5b596fa42393bd008c0223138b01008c5a216a858a03c88ce3d185b233581c60e983660f789362e58cf20ea8dd256b9d8604a897a00883e610f96ca4d1a38a5a4800a38e8a5239b866e361914a3b28f0630a88262b9a1e9008c02244043df33583aa33c8f4656b832e19c846219983e630283320ae8d827618a1a2098e9687a43672e58cf20ea8cd63748f4616c81c603c858a16a85a206f81e207581ca2e28eee294840e8dd8e3a416843a38c8366313a08e2f589ba0039b9a56b883287a43672e596ca3b38e2a6859149071c3aa071434733395ae2288ef24579edd0c9ce863eb95ae57b93965718a2a59b40f303c8365071cffe11981d60728d1503ccfd25cc80f22d1804103cc0f2071832600a8b16168931e3eb83dd0c9cb4e2cf8575071c0f207183a60c2d8662d38c49071c0f23f49d6259092be5cc8b2103cc32603c81c60e59641071c32603c8b161688f4600a83ca0e5942d03ccfd25cc8f461688b1616280f20c9834600a83ca16c94222c6830a071829619c866e00a81fe89e893671183dd0d1c32603c8b1616285b21688f4656b83a617681c62c3829a0a5867219b8d8a3f480b6452968689e8b0224d8796504868a11c966e0d193950e9d7323f4432703c8b161688f460f283662c78b3e0e9842201089ce3688325108c02a3f58fda4478da250a43a72cf8b4a2c78b160e9802a509a36a50f43a72cf8b4a2c5a3428da962d0d9cfd275883850c3c36611d40f303c8e6e3f440f3168839603c830e0e18b1e0cf430f0c38b1e0e1430f0e1802a2c58f462d38fd64c383ca51040f30e5838603c965a5b98fae5ba40f32338e462c585b21688f462c98a3610885da5a1968a57b92ca3d98cce0f294120e9a3ca03c818e10b8ce22f940f35048f4656b829603c80b64e5830e33aa2960c087fe2f69e71108c5a23d1802a0f78fae4c783ca51243df3d1944e4c883cb06f8d590e5dd623f443532e58c4e0e885e50c3d3da00a94b10c2d43a00a9659023d42e00a9641009c08e091859e000830a125817645f835221980261b7830d023c59e00086e6187862617386f639d830a28e84960d488666d99b7e6e3877269a8dbe35a808e41f84b90d4c4965e4978e430430f5e4830a0f784063d185723438d1e349978e476430b2178bb50abc626188917d087dc4e6bb874270d420f0329c65017d90e63d40274d5802600ac05e08388361088946159830a56b821e00a97225588b020c393c60c88f9234f881a0ab8c5e3688db90c3cafa1a394fd00acfc200a405f1598b02017830e0c0802a31095ae1fd820e7c8906641483525c38da24d280c657a405f0c2802a083883656b83225cd8b02206848a3f0970e3e4890636894fe1b68d9a53087f22fd839665783f611c933a01786b260b4397))) (q (q (ReplayFast.packedGroup 6 0xea95ae4d287f21b7833a02e832e1f088325cd950e07584560fd83e60fb83320ce8f4656b870e5c7913a3bf96fe01e89a68b4989226b81465b647c30ea950e18c89360cc87c23cb893a5c6432f576833a207934a02e833a56b87f21b68f461b7973624c971e65b96fe335832e01e83ee0f999de63e814604190425b648575cd86d9214c7ca1f581ba0cc9835213dfee18e8ffd211c8be91e470b1c2a1f1210c84258d88b2578484322e88a657f483f5d197ee15397d520dc8124984827313847a2938b85204ca863f09c291fdc8b600f472701a9bb1044c8125d69762297975d013dec20449f8e044948a54889e62e78ba231f883656b996a008857a0aa928e1c987e6209804e1fd483731f9522329948a10641136f98111209d73e5d987425d447f75e298821d098451f9d87a5e1874261041131218bfa3038a2e3538c7e5488ca6522841a008857a3f48e9e3648839013c11201345431509c611f7c3e666b460718197d1150dcd215099e51ebcd2e38f47ab6779cb61539c7d1e9c0f60ad91b656b47937389c7215099f51e3dcb256b47836bd85366bc476f0e295ad111cf5a30a878e0ae40f717b95ad025c4260ef8032493844501cc09603d406b01c806a102476b1db87691dcc6be734454763c8546642451f1479cb51c6c4260b784e11c5c8be56b471341e9351147cace73144e31098d06472851d021c4e202146ff3db9a891b3c41e4a084091afdc621519ced0c9cd522aa8325138c4e233446b740293511acc12e0d546ab541a15e4aa46a71029bba16a46a311aa1511a5c3aa40b468f335928d1a1cd728d58f32367467b258803d19cc0d239546673ee8981033cd0e033465f2cc8da5196cc461f9462f5b19351183cb1a60645fb42e802117dccca00842233b68221179ce2235245df3358fa5174d292008451b4738021124c79283e446f24aa43640a8892146871234c43bb1248ed234c423f47591a6659831a11b956e48587867a9839208f840a21683b90b5c3760b545cf3a8869516dcc0604141b37eb81b116cc0d275941b37e681b1162d79e491422772d9c5a1519cc5088c8863de42175f5980a15497ed02fc092403407f01f80be65d822269b40bf085a051005c0be005858a08998a5080c0c26b7418702f92ee089818662940bf08080bd16adb6e669854e6de45a304b848e403832a1c5458b06197ce0054577033852515cd5d200a940115ae4c68b4a339061d7ce06145670f983da0cca2fe114923e4b091b1157caea37844fb3638d3106ec6a206e44e70f99fbd135d8161cd97e112dd73621c91b110bc8da6df420f7659da61cc9b3102cd82272e40af5a5996a0e6402302b802208380b2216884102cc20e3f48f4602c914a02b8e2a758802216285a23b48e9256b8b0209d934a5cc85d610b881a8a884d6519896a0328ef2139868e12d9dc5139d5ce5a784ae2479d4d135ced28c3442f2c08f5a1f28ed2207878e1e2871210b86ce519442f2c095ae8b8896a0328ef210b9dc674a860e776442f56b86921a3950a48d95f65a1969e50682d27cd410304095ad083cb023f49d623d180b2452868a02b8ed636894663b494e216a95ae4d280ca72f81031fc87fe48d40b33848fd102bd34a16885aa0088fd2083810210b8e2a3888f4635e984a4f5a2a24668b9e02c80ae1e984e613d968d083c42e3f48e2a75885aa1688eaa4d281022fc97327cf820e1359c89083c0223f48e92162842e0f9923a09d41033f48eaa10b8e2a75885aa168810272384d65cc9f3e72241033f4842e38a9d62008858a16a8e925cc9f3e2c084fa3d6838685e8276040820e1779cfd14fc9461089b7d0dcc3760dc82a1148e1ba87891dd097c25e3c444f700780062ef8f1231782f9139d5be3b78e5a0f99ea625187ba0de8f5a20c44d73f49d6216a85b216899d6298838510bc42e3f484d62c09d6216a8f5256b8da203294666c29ca61cc9cbd135cb0210b8fd23d18f0604544bb12d84ba130d5ce35d95c512ec90224795f912dc8ea57544ab0ea9135113cfd600a844d127c94634f444f3f09459089c2160829895080c21208040bf661822602f443f544867a70e442f10b85aa56b838a11a85a23ed802210ec27610dc6924d2442f00885aa23395ae251812a108c8fa23488e6237802a4fc412b04a9b05103c8d223e438b20f9acd0d1c2ea46893f648040230e580210c3c30e53843273b494c505bccf28b740233f48e92168858a05b8326008878a1e18669008cfd23aa802103cc85a250402300880f216a88ce0d9432705b8fd20c983450d9c49a2509ce90d1c3663f480f216a8f463aa8b028718da20d180ca73d43673f480f216a85a23aa92ee723934a1399cc10d1d20a646432738a8f463b48116432416f3f48eaa05b42ff40a889d090c37e4bb416f3f4816e03c85aa56b973213e824287a42c33d48b01097c2ee20c416f56b85aa03c816e090c3e66e142071e5881d071c25e11d412b73c8742728402304a8022071a372233a2fe) (ReplayFast.packedGroup 6 0x1b7ceba49082991b6ccf288b89425fe40b3126894202c40e711c82ea03943af11c8cd60eb8c5247b96ed1b5c3ee0e2467f336a44a2b0466302a8a062bb89e1175c5d67939e5275f8b526964493124a075048c1227ad85bd174c5d260b44d713597e918ecafe57c46331e1a21118ac2ee4098f061f846270498e424ab8e8d174e37e4e299da1558732662458b06c8b8d156c5f6174411f04b811e6c8402b00a9bea4d045470fe90d2455453b4678a15097cf5209742ff6c8802235482fe5cd44f32458646121c28e440844f2a1802a20d442b0748fd10cac32a1f142ab0aa97d614e97450e6c6e607486f5095c85e219886e0954363074810e1b942430c8881a3178d9635e8dba28f423373c873e7284227089874a1cd9d91089ce5e7684213121848e4aa420b24c9fed074c23208281d24de8b01082c1d201180261b786da08c820a11d8725082c33209041d315680461b695ae7eb88be22b88b657d804600986da08c9bba24aa3c613c4197074974d011c04608c418b1c295ad011c18a082819601586de0c88b0210a881a3e48f2e03f8da2266801a00784be011420b2c0818a08c83220658c5e2069e6a0f88399062c6de0629732041418b1b7818a1b6802611d803e6348b023688146162418b08c81961b683321b7893657c863209080263ab8772062863e16295ae21482263688831062c626062854663f419700981963ab85c5065ceae189862a0d8819600986de1b686fe0848eb61988a860a1803e0828a9e11399f22878f8a2ae964d084c6da00982123ad8285084c0261b686261bf81961b78a86084820a62443630ea802619f862617186da00983aa19f863a189854207881961b78e9a3ac87920d89c6919fd50e08c41971b6802606546633d18b0a2c38c8232b8eea276841a8ed847518fc95200f46231e98dfe56b423322a82322c0461f56b838322d88450d8cf9a5a2a4724b64243188862657c42331b695ae00987f61b695ae009803e2018eb60e0836220786da6ef95ae1b6802600f88be1b782320909b8508ccda208c438315695ae1b688be22d86de18743631b695ae0d886de0e0855a22d88be187d2d61bc9685156c02600f43831b69bbe1c3436356b86da009803e0abc8b622f87ee20141d75848fc258741cb73b9cd215699e5065c03e051c8b656b408f2ab808d03ac0ea1fc87fa1f3949103acbfe52e87da5234027051802656b80ea213a2fe1f540eb1b686de03a80260659096051934a2c095ae1f487ca07281021159f725c441cb188a0965c541474d286da1b78026075819642580ea2a195ae20087d23ad884e0fb81460d895c607293fd051d68205182ad0d8c6da03a86de2a1819642595ae3ad8026075884e0fb861e3a88eae0e083620f987ca368937a3e4806e44f8f9a1cc972a865892a36e461f5a2941e051822e59442af5a0941608b9649075d5ae1f584760ea950e24d863221441cb051822e5704197065934906cc8665cd419706c863256b80261f487fe03a819656b83aa213950e1f541b300995ae06c884e1f5893621441b300995ae1f487fe03a81972c092361228455009c0261b780ea2a1884e3ad819620788323898da2113808d065ceb63a88eae07580261b780ea2a186da07283aa3d1862218982ae118a1620fb83f60659cc22ae8abe113899e29091f1065c3aa33c83ee0fd903618886261188c164d79735023c10616292ed009c6da03a86de0238e6e18f862a1878a8659694120658e463a98e9a5a18af259081b26a49a7e152802665e461f0238e6e3a9863e18a8e9a39186de03a8a861b6867e0cf8fa22cd819655086d66b241470518b4e67b408f0238b01009c3ee009408f023861e25a40270099b89187c0ea56b86625a18ef2075861e6dd8f526e4461f1b780ea2a181d63ad86da5cd83b63d183f61878da23668d8e113830a40a936a0e1461f1879d0d198c6da1b780ea0758eb62a186f26e183ee19846f32d58b362d380420cfa3160e1466356b8a8652a99ee187814674383863bc822e50645730309901115c57219895c5023cb021b686de03a81d63ad8a8602384568c3861f3d49cc1115c4766e1408f5cd83b63688f460c2844e1ca8b22023444f8248b5692041cb115903503ac0ea11381c9115c3ee6dd40eb56b934a1fc86da07584561bc9cc66dd83ee40d99de18a861e7329c3a1899a8603a870f3ad9cc11bcc6de825445721386da0ea81d607286de2078832115950e0fb83e6189901240986f2825913e56b82d225a41d76f986d901eccd601e41cb00a81ca075944d0cbc2d26b641d700a9c46072c6de25e95ae4d287f21b683aa33c88a2075832e0ce872e2078832115833254389363898f2e0f9818e18c81ca1f186fa5cd870e1f090d61d687563b882d240989691f0c0ba3d195ae41390323fb922a3eb896a5b98b3225f96b91cbc6da56b934a1fc81d60cb80ba21583aa24c872e57588f272e9f8e64e472f0cc950e18c872e0c4432f213880a075c1d621393c1075c6da)) (q (ReplayFast.packedGroup 6 0xe1896a381978e12d9ace0b4802a4e7401700580ce55e83222068f2e0128c5e3d1848a0eba1c2287806236ea33e0c440cf0128016400800e8d8969203f88ce048839a113934a033811e04ccf5271f41235a488ce400800e8d883162198ed23d182f211ca4ba5c540ff012801603f96922169fed03fc01618a957903ed2b62a140170128f5200540db11c816a055826e1c240b32de8fd1014c0ca5ff40170058c5e11c9bf202c80da3cb83220c480524f540db0128f4600583ae02c936e31784726fc80e68d8823e47880fa46880da252885e057851a10a9b2103ec0e68d884723d183ae82091be4d2a06a03280ce72f40db02c88ce00580e63d18c5e11c9bf2441804a8d8823e4788fd24d28d8e03383625fa97e604e82fd033c0ce56b40b30058c5e11c9bf201280e68d88f4608f83ae56b80da02c86da126894210091a25fd8fd2012a3625cd802255f8cf604840db00580e63d18c5e11c9bf2441823e4788f2e2658d3e657832212787be36380da46881d206a84ce04f829a3278c922ac40170128c5e3f48016074839a23380fa0f982ea10083da0b882ee33d80fe33c9fee3ff831a812890e43a893e04c858103fc0160e6804a23380fa0f98fd20749bda127894610b40fb005839a2338fd2074804a6f68c5e56b996612780b1005cc5e3f48d8e01295ae03e84967b086e635880ae6ef838e5a5857a870844e3058c1e309832223383d20fd87a21268942005820e19a843903ecc5e3f48d8e56b80fe659982e113811e02c8f2e34f832203e849e1ef84be1339b2217f8021047c8ce1a7934903fcc5e3f48d8e0128f460f982ea0fe84020f680fe812839e480844e30795aa440811e04c85fa17d8eaa471a40103fcfd203f823a0868da24fe423b01282ee2338cf60d683da10082ea08e40ff0d683fa0ba80fe0d683da10082ea3f48d8e0129736217887234fa276086823b43a8c9e136421b5f2934903fc04a6f082aa18184d9014c92a34f404b01288ce6f9804a0ed88ce3e48c5e01483e60fe840203f886a79688662168f267fb8f5e0d783760868d123ab8eaa13980ed086cfd26c8a2ae03b81d23ad821903fc0fe3f480520ba804a233a30e08e8c9232581a2151837636884823ad972e010980227a980508ec04a233823a03f8fd236380520ba84020fe83b68c38f463668da2120902a81e91da0cd885e032854a73e423b03f8fd201484020fe83e601283b62338c5e3d195ae3058c123238ca24348612074839a3ad837608f821b098829103fcfd236380520ba83fa01288ce8c3821a03f889a3ab82a9086cd8e3d18c9681e8da21208cfa032980103fcfd23ab80520ba82e210083fa0f9804a23399ae2338f46426851648380ed014c05256b804a23380fe11c838903fd5ae0e68fb64d2869e1ca405301283b6233a30e3e4886a219885a9299fee01483ee0fd84720e6844e2e390ae181934a25a823a1a78ba9014c04a233805203bc39a1cb9349014c04a2338fd2219a30e3e4852e5c5896a3b0872200388163f3404b3e48c5e5cd8022012805203b871e44b82ba4318f26007800e0869be23f480fe104957e4599b221b78b7a484421b3e4804a03b977a0df846611c80f2126844e3f4934a368857201040ef014804a3e495ae086846603b421b01295ae014838903bc49a2508129033c7f21f48455014c4020f9804a3e48f4603b8fc5012d48a5cd857a1648f920f184963178f46012921611c94c20a382a20e49a1a0c78b2e0028fd22de8e9e250866a07e404b3f494c28c38f920f18c5e25a8e765cd857a1649ec212580220ce95ae5d0849a250844e033804a3bc85d5012c04a0908052086870d014d95a658805264b4243696874268c404b62f804a6cc40cf0338f2e3e489062068242122a23e8eb40cf5cd80224d287920f983ee7fb844e12685be1f39ec23a78aba36894c20e1963a01040177b0857a15a996a8d880ce33d8b9e001800a13487c233b92a232da2ee15780151f0ca6a39c45bf5de83c60df85be4908e9e061479331787c21e480fa3f4973605f87da4319be200780fd1f6c7c21e483fa03e84967fb87cf56b80b23d481291f0dfee108849a2418fd11e4dfee11389225309fee11397363f4802216f92423a7807d18ec63a30a43d75e4978e0f5475b7b880ba7b947574748886385473732c8c9a3298c8a22092dd1ccdc961d39af51b1c946108892104ec13a12d43275cd95ae1cc86c61b884060c9473356b86c621999ad1cbd61a6db872b1a68a851c9c78690b44d756b88661358725162d5ae0fe84060fb9fae1b886c60c9c58a5e4832617e472756b88722198426462861246c46ff0b48ef24ed93be2cf93ad098c26230380aa32d81321bf411b0cc8cf23d190260bd85020fe81190b9c2e640946876999a821d09a95046ccd60cc92a21a19e86276811908ec2a608e452f3369fd632b83b692242bf0af852d1c3ddce1d09d95152d9ea1529c651c2d1ba0e446ff07e8a762df46f74f793cd1b9cc5e0c680ad) (ReplayFast.packedGroup 6 0x4ac3aa33c8149002c016047809215e800a11d853d002d5ae005811e08e812a25a82d20248422251923e15e8022161856e368a07e03281a226c89b60029289068d86a6d5986e0f6814b100a12238d412b04780921088946005823a48f857a0088da24d2802a01080c604aa07e640a1c63839cb904ac11e161856e113847604186c5024c11e15e858615b8f46141814a068812a2e5a30e2c090260b9a2e231383e63bb82f62098f4a3688d9a2079f3e12f92a24d28092121967a041409306d809289182cd04acb02068814a06a812a3d6806d04ac01605287ca368812a081864e06c412b3688016047857a008858615b8b3a0838129081cda2005811e15e802215b821a3ae86762c581c64d2823a010820603185b6634421b368801605287ca49081b3047857a161856e56b823a4d2896a01082d20318f020e185b6837847663441ab005881e05241a30b0814b047850a15e8022161856e05281a206a8b023638da2366929e3d380160578bca2fd823a010934a00a80c60868b3a04a87a22c587ba081833206c421b72e87b263e849a84c810506ac1a2047850a15e8022161856e3d18b023688d9a00592063d79f8264681aa2b18b3a04a95f2083cb164d281b2081d5ae08e804225a8e2e0e141b3047858615b85b648c847613c41ab047857a56b87d608e80424d2896a04680c60b483060d3838616d98f9068c11e142802215b8f4619386521908eba2c08da2366920605781aa7e081a24d2811e15e8b0200595ae08e804200a80c663e882a25c86e106ac11e142857a15b80221948b02366815e0058eba2c58da21938ee24d2823a010802a06a80c620a98f906ac23a010934a25a80c627e98fa0e190be04141a3047857a2c0801615b95ae1ef89427a983e620a982e10f9349052c11e1428cf23078c1a052864225087be2c08d8e36683ba068414b3068c1e047857a2c081a23638d460ee87ba1b6411f5cd814a04781aa0098fd106ac1aa7e6925a4a58d62002857506ac4265cd887221b8b0200581aa38e936e149a1225cd8872109886e38e825a21c977209583f66b341ab2c09736219811e00595ae5e483e643c8002207411f5cd8b0208181b20338dda06a84ea3548f4648180163ec851a37d83e60b19bc23b895ae228934a00a876243690a2158811e1a0869a2a182762e0967a09784e606d8da25fa805a881852106cc2066f0912606ac20606a8d52376851a33696a221c8fb2223820e0a994c62c08f0625a801608e9bc256b8f52609934906ac1b20819bc206a95ae08685d1096d5ae005824325a82d208ed236087d5de701421b0b08205083c2066f081aa5d282066f095ae5f6855660396a22c088663d490f106ac1aa081c14a5cd41ab06a8f123d4858906acfd22e59bc25cd84060fb8d462c08f065e4885e21983b63d18d8e476415f3d1868a13e414b2c088ce219887281e8f46052815e3768d4213e88c9052c14a23381aa10a84d506acb02062c00204f415f052886656b815e0fe86d5057c14a2c088ce219887281e8f4656b99da8688fd21d08d9a363845a34c8dee151414b6f988cd04fc822005881d046d5d6130406f3f49736046806e56b8d9a368814a1e1879604f8c7e327815e26c80ca1f9415f368802200581a6034a4022b081063ad9ec2062413f7ea89363cb8da2366802201b83320ea8cf20058c2a271815e0f3845204183ee04f92a2484800626f84a22ae8eb6062413f26c813e010838628395ae25a82764d2804203283861a489ee7778742766418b56b805e3ed821e137934904fc5923ad813d057cf2e33c833230a8da23668d8e008806e3d180161108afe19880aa56d8eba48489b255f859216783de076414b3cb8d9a363973600883320ea8cf23d1846205287c6466877a12f8b3a078883a484414b0cc8f2e36883aa1188d9a3639736008811a01b8cf2005912e111863a19880aa3ae921216492a226c813f56b896a0329cf674086fe6c2411b5cd948a3f4805300884020fe806e0058da20468ba232782fa01d8ac2014411b005806e7f28f2e3688d8e0cc83e67a98cf256b8c2a48486624a880126e1896a0e1934a010830a4928b3e1d68f1d01bcf2e0cc8cf23d18b968b882e6409806e1408566843807627f83e65cd811a278801a20940eb03a956651f87ea562413b6cb9b3a1d29b2904adb221928eb9048d27a15041130e6905d043ced23d48189040c75222d88be599964e6fb963503fc8b622f9675033cd52376973901bcb963138df28b8404b005804a20740633138149012d736000cfd2005800270788ce0e6810e00ac1024d2400307488ce0e680020fb83e60968eae09d9be6012a07e3278c92109802a3a8806d012c8ce0e681d200083ee0f983f60a28eae0059be601280624049025018cda2519404b233a2d27af8da20e180ca0449cfa600909a152402b00595ae36a82061e2894e3d586861858129000c8ce6f981d2233839a46a83b600597923ab9b8a0008872109a07e38e80025e495ae)))) (q (q (q (ReplayFast.packedGroup 6 0x86c002171421300092a9083c002105420b0008419081c0021024017000905e4aa82168b2801506cc002682927207241ab06a87f21ff879d06ac90a52786f505ec00205e41a700088223e741a30008f9d067c002102a46649b418b1cd8755058cd6653b414b000840a1058c7e1c0414700082123ae8d9e2e2413f04b844a0b78e3504adfae15f40ff35183b9033c00209ba1fa417403f000812a736402f2c0800235480ce408925a4d48dda481802e38f8cda4a4803e8a78ee256b861e22f88b60ed9f4614596860d2941a1a5820a2a1823a1bc812a26a8a8203f91c63bb89de0d4402f000925a03393523768d5238f8cda4a4883e8a7826645e8e1200b412b723854e67b40f30008b9e489848e3768d31033d25a03c8d5237680ce38f8a9204a8d223638f0d04ac3e2049925a39e83d5047c00218f840d044c16a3d1815609c824611e827a074841222a92ba56b8176000803e22f88b65a1964e551941a5c58a3a1098b0a599819e2c79a8d03dc00200f83862c0804222f88b68b8966659d9bee1d48a7d03cc3e203bc00268440470f88045012c04a2c040db0499179032c002380408751d96b901dd6864b58b5658d405f3228ca60ed84e1014c002044404b000800a04440470008ebd00ec00200f400b000803e7eb800a3a88da20748eb60e6824609c97161098b0a01082761c58146599968689c8b2a742402b2de877d002c0027eb92aa085a2ca00280171898ebd002dfae0058d8e366800a3d28f5a00092aa1e3888204982168b295ae00a803a207846e45e83f23af403b000812608480da11c8eba1df926a433829d00ac0024aa887686c934a0008d0218f8529005c0027eb83e23af400b000800a7eb8016646868a3cb8621005c0020029fae03d8066005802700087a603d862236c82f9005c00203d80661e98f920be400b000800a0058f2e6f9905e171a28e03d80463d78bfa1c683ea380402301d8481005c0023d1800a3638d9a00581d224f902a6f985c621d8021005c02600280163ae40270009be6715402381e8621005c0023668ea2170905e1948de6129400b00280023cb9be641785c603d80461e993a63e4991a12c82f9002dbe60008da20729c56417851e17180460a1839a3a886ea10989564d280860948b0a176826a0e140033f480020029c0a008400b2c08016002802600085a65308da25229ec219fa2d20009ec256b823a010896a4d280ca0b480c6630400b00980021698e7600295ae0f994c22c080163689ec22cba2d200e823a010896a4d282d203198ca630988a62d8a6e4b88d3a3709529009dbe6000c04a0098052104800a2e3802a2c08f520148b02101812a0008b62069405301280520ed800a6c8916e008405304a800200291360129b22008982a0968b01012c02a0098b023f4804a01440272c0802a3d48b02005805e03b800a00880266c880d20e1823a233812a000802a1f295ae2289026062896a1be80f230e82d23319b7e6b99ad61d78f822568849017c0ee00280220099b22058817e2c0812a00a8f4618281b2062878604f402703b8fd20928b02005823a233812a000811e00a87ca56b88a2167802604f934a02e814a02495b612a87860e1896a0178c3a0b48ee243840ef04a80ed062c12a000876d04ac18a000811e56b81a2119823a4d280ba04a896a0b498b104ac02a2c0800204a41a311a8249062c3ee2c0801611d800a3f48b02014802a5cd818a000982a096812b3d49025014c00a08340030f9802a04f80522c080225cd83fa0028001014c12a014414b04781a1014c00a0fe9b220f9811e05288ce08e8fd2009957e4d2824a02e8052068c94610898e5014c02a0528fd204f88ce2c090123d68051052c3e6052411f047802a0689d9d018c05a01841a308181aa0029736068420f008957e1ab4207233811e0f983fa00a800a04f800300099ad06ac1aa2c0411f2c0811e06ccf5200a41ab00585f204141a300881a1047c11e2c09026069c25a6b3411f00283ee047827e6c8802260a8b024098259047c02a2c08fd23688e8103cc02a1e180f100ac00a047802200a81a31ab957e3f4402b3f48b020058da20418029057cda2041402b08e824a00a934a02e98f904dd9ca0cd411f04781360fe83ee0c9411f04d800a56b9b2266c860606885fe047815d068c00a04d87dd057d0ae1cc874e3cf414b002971504dcfd20d8802a04ac0162c0411f17d8d5215685ae0578bc9002c11e2338009024c33255b400b3f4800a2c0406f04d82bd002c016024923e0028cf20ea812a3138e3a3668dea057a38a01b881d04ac00a00580920528bfa04a811e05295ae005823a25a857a4d28f5a609414b0028092052893e0cc908a33c81a23668f522f29c6d068c06e3d7414b00283aa33c80920478276005923e15e95ae06a814a12e8332118956e5b892c20fd936e0b6933601b9189052c092005800a06a95ae08e896a0b4814a36881a6032946606841ab5aa8c1604a414b024811e09d856e10d9b31) (ReplayFast.packedGroup 6 0x22a8e3d009c31a1d4839e1539989002c00e07495ae3688d9a363802e0028eaa00e88be22d83820ed84160ab802610e803e207837201d402736695ae0038f4636381d200b800a00e83820ed841640a88b622f9686368804203c8eaa0228df605080662d6a2e2009881e0b881965998b2a6018e1603d400b00282bd00bc02e01182bd015c10e56b400f0038e2a7588f463688d8e45280563138f065b29f3e85e40570038da275895ae043800e3aa8da2758805607495ae023934a00e80420e182022a1881222e9339023c41211c82a1003c0563d181d256b808e003832614297b61418da23668d8e3d48d321a2809603980fe8ef948a067810f4d2823a1ff80cd03fc1d23d1805600383265ed85061428d8e3668d320258f521a295ae0af810e104817e0f882fa14e80f9039d4667b0834d025cf521a28da20c995ae3d180e60af9ec202540e73d48f4e04a817e04383e248040973b882be2cb948a039819e00e88424d2896a02584fe0e140cf08e8042031824d003c08e0158f4607495ae39d8da23668d8e3a7833614297b64818d3200380ce03f83aa0788b8a03483ee52282bd03fc1d20cd85063d18d9a14292063638d322e78e7656b80560238e9e00397b603386461938da203f8cee0778aee04e815a0af817e40385a2112849a111823200e413b0c381c503fcb8a07a80d20018b2e0af40cf07495ae03f813a0338f92126894200e86763a2a28644a8231033c13a2078476033825a056c06a2cb413b3ff83aa543881d03fd4e203e83aa543835e0f1952252282ba81e40fb11d8309003c3365ed81fe10482be7b08b2e522800e01a83d20ae8472071a07a43180ce00e815a03e8642058813a03f874a25798ce6d886c26c7416312587461d48b5d056c3d210481fe06a80fe09087522128f8a78540ff6d199963869b4103ec38a1d287526cf40cf18ca42d023c0563d181d256b99ca3ae8da236683363988e6e615865648180ce02384120a5408f0cd865219585065ed864a3d180fa3d680fe0af817e034a0368b883b20239712126803a08c90c60d98d0a8918161023c08e47e823a25a8042262838503fcb9e5488b2e8e982ba001800e81e8d7e43184462068c7a0e440fb53893a67e0835e57c952203e40cf0748eba0cd865219585065ed8f461928e6236899ca01595ae3d480fe1ec80ce12683ca0ec803a05f818602540cf1ec8eba56b803a4d2811a12287d272e937e78285ce3e28075015cf46074815a0338eba3688d9a0cd94c239898565ed86520af92062e7805610480d280d86d2041a1c25c486d9033c15a03381723e48d8e31781d256b8f463688d9a0cd94c214297b60af835e4818d3209b80d22e6836a2e78b8a0278b7d05cc15a074996a0af805609b80d23688d9a3d08b8a2fd8cee1b440cf05681d23688282041817210480ce0af820665aa2e27f3415b3aa83463a48159093c23a0e188c225a415b3888f464829d623688d8e530a1c6452824e2068f920c880fe04387be0b882ea0db815a4fe424f5308da2074810610482ce3d4a2e27f3820610d824e1c942cf5308da256b868a7f3810e0b343473d1920a07495ae3a48da236394c289e914a2e783be09797b61418346207835e3d3810e1b685210d1cb9e5308f46317841a538810e1b6836e0d143bf163963219b43b30ea85e903ec49a250847600e8922025ca8602588a603e416377a88ba058409722e83b100ce13a0ef80967c480320f083dd12cc2725e444ab34687ad090c2c6129820611c8241129c8b6335928e127c8ba22981d5125c2c6201849622988ba52693624a382d233594e5125c8060b1934e52f82d222c94ae1a39495122c3ae10b9da5121cc8632c820d120cc361d4981d11bc03a42990aa7a290ee2f787761ce9aae2e48f8e5a144636ea8a6e66a4163058927d000c002295445b0008711043c0020434123000812104ec00204e4457000863d114c00237742270008225113c002188444b00087a510fc00220f4217000821510ec0021ea4437000878d10bc00219e442b00085a9108c002715441b0009599072c0020724417000846d103c0021aa440b00086a1101c0021a5406b0008069035c002035440300087710fec0021b343f700086a50fcc0021ad43ef000926d05cc00205c43e700089c10f7c00222243db00092e90f5c00214c43d300092c50eec00220343af00089650e7c0023404393000898d0e3c002296438b0008fa90dfc00240843770008ee90d8c002177435f0008a110d6c002172435300092f50d3c00238742d700082d50cdc00216e432700092f10c6c00267e43170009f450c4c0023fc430b000882d0bfc00218b42f700085c10bcc00244842ef00088c50b9c0025bc42df0009701038c00203842db0008be10b3c00217b42c300092990afc00241742bb000a3c50aac0028a7429f0009f1d0a2c0028bc4287000a28d09fc00260e427b000a2c909ac00271a4267000a13d098c00244c425f0009351096c0028414257000901d)) (q (ReplayFast.packedGroup 6 0x8140573f4803a56b88b655f8b0200680524d2881a11580560e981526398786636873e634969663a40572c0801a00e8fd256b88b6014881a05740533cb842e0eb8fd26f397a65e88da255f80424d2824a03098de04186d2016995d013c2661e19b7d00ddbce6f587866f2873a6b5948a6db401b00d804e54883ae10b801a6f3404f00e8fd256b88b600d859a07486ca1659ec24d2827657582060b784ae03d84620e140373f484560eb9b6e07480366d9934a09d84ae575403756b81a20698992207800a31784c689984ca0c79fda3ca845d00ccfd2002827600e95ae22e971e4d288b609293be00c814205f80d200d8cd6313804e6b682c63689345013c0ba0eb904a41581f6439903a0198b6608a91fa405811900dc0563f44033092803a3f495ae4d288ba4ef80ba00282765c783b622d84560eb807a007904a41581f6439903a0198b6647e811a7dd892e063822a48a80325be80220b483ee6d68a665b5403324b83322e58cd6313959e06b928e07ba3a60888219007c03a0929ada0cb82c61298969001c01a0818006016801e01a95ae02f82b60c4401f00194c20078fd21088299007c3f656b806a0928fd20068206001805a121837e0dd830a01f83120c5850e4ac82b621d8cd600d82fa038809e2e28e9e2c4401b001841a081805a0df806a20788320bb8f2e01882d60068032037801e403812e0ac82b65eea216180864e0ca403301c8c9a01e401f2898299006c2ee01a8206001805a33c80927bda2fe01c801a0f340070df8206013803233c83aa08382f231f800601a812e014882220782e20ba837a7fb91a231581da00689d20078f263ca85122188f76017823e092405f07f8fd238a8145014c06a00c804e08180927bd801900cc006017804e0df820601a812e00c81de468804620c4033013806a0178206007805200c83163359fca07980b20a8405f0138206001805e01b82e603582b60fd97b68b080520b6406f01783163358006013820601a812e19381fa0149fc9017c05e001804e081806a20c83f60118031017c006013837e08182e20ba805201a864e755824a248849a79a8b01014c04e08182e20ba806a40380aa00780320c583b631e814a12480d61e6887a20840330d493ba5b84007013806a00182060068876025401f0f586b20af401b3ce82c1001cfd20069bd201395ae01a812e001815a007400700180a6028803203a808206e40331999e661f5401f013806a04b95ae006837e08191a21f5809200781e603e842a5ed401f10882a1006c04e0df8206225824a0a8801a00782623f4805201791a606f803203c406b0bf806a097405f2de805204b800a07e40533aa82f5007c01a225824a0138206001801e36d80a201481b6799805d006c01a225824a0df82626f48635006c896092804e08180060078db601481b6006805f0b682fe01b8255006c896092804e06d80a600680066f4837e08196ee48084f63b99d3a76b8b5e78485e251a405301380a603587b2014824a1268921014c04e02987b2035801e001837e755811a2369bfe1da9b9d013c28e4408249012c1563d1816a182847a06f921a09181c247c8176104804a107835603b404b7eb8ba233c840e084813e4b988760ff9fa9009c22676b40174a8800f0038c8a3298c9a32c80260058aaa7e6825e0ed92dd005c0267e6800e0ed8015009df9a0128026074800e32c8cae3268ca6322816e03683b6251811e100404b00981d20038c9a0538b167e6805e0224027074800e2aa9f9a0ea83b60478946048400f0039f9a0098b822a58051009c00e7e6802601282aa0af843e0a9404b7e6839a074804a1098eae81f404b0038eae086402700381663ab800e7e6825e0098b01003c1767e68aaa0128d5e0138a9a03f8bc200340ff2aa804a0138d5e3b38f19013caaa03f804e085839a03f8102013cb960139ec9040caaa08582725e340ff2aa8a8e2a987b632d9f9a09e84b27e6827a07495ae33c81f200e88b64979769003ccda08281762fd8f460e6800e3258cda04d801503dd48a6e0402336895ae008948a10885b204340f30f680573688055039cda204340970c495ad022c45a09a407b31e8cf211d820d01ddc02782810a6ad406723da0a1011c00a3f4403f336829e05d8b82911402f0ba816a081402b3ff952e0a281ce46840270af803a0098f7218740271238d8e33e400f3b68ece10d400b074800e0029ec26ee9bc201e9c0a7eb83e625a400b00381d256b800a009803a00a83f20af8dda354838238f83b6336820900ac1d2003800a00995ae00e88b600a8d5200b934a1a78a8605a81763b08f1a3688a0100bc1d2003800a009803a56b9af61d1813100ac00e00e81d2002802656b802a1d1813256b81d2003800a00a874600985523d49cc500adaf61549b11009d5ae40980260af8212012845225a812600e802a3688176040402756b839e56b803a009843614d803e1d49812605802e71d403f00e95ae00984365dc87825dd802f376818a) (ReplayFast.packedGroup 5 0x99ff246195ae41480c62c087fe27c834226182c60b4a2d225a40272c0802209d8fd23308cbe32e838625a8c4e36683a2128800a5a7802600683ba2e0868272340270ce802209d8fd209281061a482360cf8b6a4a8839a64a40230118b01006c01a074957e0088946047803a00992d23ab9fae1af40270748eae06c402355f8eae00880266f98219009ceae04440233ab81d255f842681f83b600695ae04481820a18b0200e800a09d88be506969e24981ca252887e21d8e3a039847228fa23679a401f246a256552401b11a957e01282066ee801a008804a1028cd6081957e086848e4b38fe64699ef6349936e207844d006c04a081840655f801a0fe91a600740233ab8eb655f804a0a49f8e032401f3ac957e11a801e0948a160ea82060168255007c29287f8179006cd1a34b837e12a957e38c400f00383b9000c0022e08fd1000c1767b080022ae92820e5400b00e8fd210b845656b88b622e801a002957e074824a00d8b024d28276007971e00891fa11d81923ab8706046881a3688eb601080760218b320348cda91b96e5008cfd256b801a00e88b6002957e00d8b024d281d209d801e1198eae00c401f092803a22e88b63f48fc2008846608780ba00983860348cda758a46e00796f64158b3640e9221009c4ee2d39f7e04691967dd903e40640230928fd247e81920d282ca32f9046026400b00983ae115842e0089da6006803a3f495ae22e88b62c095d6002894a09d844211a84666a9824a087819a0c1804e3f096f64a883863688cbe8458041013c21e00e8b0222e8fd25c78da2010865a4d2403700e849e56b402700e95ae22988ba075803a3f495ae22d8b020eb845610b8022769827e0068036366802500dc3ae115842e0089da624b91fa56b8b0256f8e6a3b8896a456823a71f8c5e0c880ad009cfd23d1811656b8f4600d8f1a00988760cd40370ed8da23138c22335867239982bd008cb0200d80220068fd211583ae002934a2078da20108472119824a25280c264940370088a8a00640232c0801a00e95ae11583ae0088f520f880367739b3a1e19bb500dc73e1d49b321e19b25008c03a3f495ae22d881a00680360fa8022567a3a60af9d623d48c4e368835a2f1403700e8fd256b88b6206821e4d2845610b83ae00d82be7588f523f495ae3689026033403756b803a7b0a2d225a82d26cc87866c9873e3d49b39006c03a56b845610b83ae006803600e95ae22d801a2c0805211580560138596))) (q (q (ReplayFast.packedGroup 4 0x1d98c5e8a88d6e70c9d2e252996a5a59741000c00e3fd802209d803a3f495ae00296865a28f8a3e38f7e22c95ee0e980420008b162e08b7a0e1965a2728e4a3fa9f4247095c645486ba46a90720e3941208e8302249a175000c3a60108fd256b803a003800a5a188be104968a006802209d80020238dae0a5823a11a818e31194120c0892610c90664149efe0319349000cfd200895ae00e800e002968600083860e980423e28b0202d800630b8c4e317896a08ea02a0b4916a1839006596801250483027bf40073f4802200083a63f495ae00e800e002968622f841222c95ee0068b023668d8e530a1c6001825e11c8f760438cd63c18bc5003cb023f4809a0088fd20058b162cf8b560e1824a000c01a05d8002003825e0af83ba8038355007cffe5d09632081401730f89e6288802209d8b023f4802608e802e002836200c838e870824a00d811a0078ada2b58386005833d00dccd620683227dc9a7608b8ac900bcb02009823a3178a22008827625a9472465903e4d2802e00c8ffe08f818e092869282d402f009823a25a934a51c919640f803625a89e600e8fd211c95ae00b848200f838500dc02209d824a1a4819282d403347e8fa1009d34a27980c6) (ReplayFast.packedGroup 3 0x36880422b7915240f934a0088276000865e092400700380060029689001c00a4d2801600e800e5a18f8a008827624784ae00187663f4801a08ea2a2004894a3ab9d51004cfd22c0801256b8c5e00e800e5a18f861f2802209d934a12b80020928ff654b802a3ff8362320818e073896a468846e1868e4611986ee007401b00487662a84017000824a003802209d803a5a1965a3df8c59004c02209d934a12b80061d9800e00e8fd256b800a1f496863e2a2a23ab9d35001c766000824a003802209d8b0200e95ae00296865a28f864d293761a487d2001823a20780ba3934007)) (ReplayFast.packedGroup 2 0x2800e00e96861c580020928fd22c08da2010934a030803a00396863e18ff6001811a0048d9a3638016006896a11f92a20e1401b39a95ae34c88be179401700e800e5a195ee22c95ad004c02209d8002092800e596968a2c08fd2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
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
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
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
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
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
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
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
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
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
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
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
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  intro h16 h18 h64 h78 h84 h90 h96 h112 h116 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25121 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z716 78),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1428,(R (zp false [17,33] [46] 0 1 (by decide)) u18 18),Z1428,Z1428⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 29 2 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1070,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1070,Z1070⟩,⟨Z1583,(R (zp false [3,17,30] [] 0 0 (by decide)) u18 18),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,33,57] [] 0 0 (by decide)) u18 18),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z354,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),Z354,Z354⟩,⟨Z1163,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨Z1867,(zp false [5,20,23] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2750,(zp false [27,29,53] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1275,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨Z2043,(R (zp false [9,17,29] [] 0 0 (by decide)) u18 18),Z2043,Z2043⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z758,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z758,Z758⟩,⟨Z1477,(zp false [24,33] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,18,30] [] 0 0 (by decide)) u18 18),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z247,(zb 37 1 (by decide)),Z247,Z247⟩,⟨Z1103,(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨(R (R Z1621 u96 96) u127 127),(zp false [3,27,57] [] 0 0 (by decide)),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u116 bk113.1.2.2.1.1 116),(zp false [18,29,39] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨Z381,(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),Z381,Z381⟩,⟨Z1185,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1185,Z1185⟩,⟨bk109.1.1.2.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2786 u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1317,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1317,Z1317⟩,⟨Z2061,(zp false [9,27,33] [] 0 0 (by decide)),Z2061,Z2061⟩,(R u116 (zu 59 1 [58,57,51] (by decide)) 116)⟩⟩,⟨⟨⟨Z88,(zb 18 4 (by decide)),Z88,Z88⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1509,(zp false [53,57] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u18 18),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zb 47 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1128,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1128,Z1128⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,6,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z397,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z397,Z397⟩,⟨Z1202,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1202,Z1202⟩,⟨Z1972,(R (zp false [6,17,24] [] 0 0 (by decide)) u18 18),Z1972,Z1972⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨Z609,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z609,Z609⟩,⟨Z1385,(zp false [9,29] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨Z2091,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u18 18),Z2091,Z2091⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩⟩,⟨⟨⟨Z160,(zb 24 1 (by decide)),Z160,Z160⟩,⟨Z980,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96) u127 127),Z980,Z980⟩,⟨(R Z1540 u14 14),(zp false [3,9,33] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u18 18),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z335,(m.conC 9 (by decide)),Z335,Z335⟩,⟨Z1145,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1145,Z1145⟩,⟨Z1782,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1782,Z1782⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z455,Z455⟩,⟨Z1222,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1222,Z1222⟩,⟨Z1994,(zp false [6,29,53] [] 0 0 (by decide)),Z1994,Z1994⟩,bk49.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1411,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1411,Z1411⟩,⟨Z2201,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 3 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u78 Z720 78),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1432,(R (zp false [17,57] [40] 1 0 (by decide)) u18 18),Z1432,Z1432⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 31 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1077,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1077,Z1077⟩,⟨Z1587,(zp false [3,18,29] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,53,54] [] 0 0 (by decide)) u18 18),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z360,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z360,Z360⟩,⟨Z1167,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1167,Z1167⟩,⟨Z1876,(zp false [5,20,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2757,(zp false [27,30,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1293,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u112 112) u127 127),Z1293,Z1293⟩,⟨Z2048,(R (zp false [9,17,53] [] 0 0 (by decide)) u18 18),Z2048,Z2048⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 11 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z772,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z772,Z772⟩,⟨Z1490,(zp false [29,33] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u18 18),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 38 5 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1110,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1110,Z1110⟩,⟨(R u64 Z1629 64),(zp false [3,29,54] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z385,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z385,Z385⟩,⟨Z1189,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),Z1189,Z1189⟩,⟨Z1939,(zp false [5,29,57] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2810,(zp false [30,53,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1326,(zp false [5,24] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨Z2065,(zp false [9,29,53] [] 0 0 (by decide)),Z2065,Z2065⟩,(R u116 (zu 59 1 [57,51,27] (by decide)) 116)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1515,(R (zp false [3,5,17] [] 0 0 (by decide)) u18 18),Z1515,Z1515⟩,⟨bk109.2.1.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u18 18),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z308,(m.conC 10 (by decide)),Z308,Z308⟩,⟨Z1132,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96) u127 127),Z1132,Z1132⟩,⟨Z1755,(zp false [5,9,23] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u116 Z2660 116),(zp false [23,24,29] [] 0 0 (by decide)),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z401,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z401,Z401⟩,⟨Z1207,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u127 127),Z1207,Z1207⟩,⟨Z1979,(R (zp false [6,17,53] [] 0 0 (by decide)) u18 18),Z1979,Z1979⟩,(R u116 (zu 55 1 [54,53,51] (by decide)) 116)⟩,⟨⟨Z613,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨Z1390,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u18 18),Z1390,Z1390⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u18 18),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 24 5 (by decide)),Z164,Z164⟩,⟨(R Z986 u84 84),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u18 18),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u18 18),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z342,(zb 57 5 (by decide)),Z342,Z342⟩,⟨Z1149,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1149,Z1149⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u18 18),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z475,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z475,Z475⟩,⟨Z1226,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1226,Z1226⟩,⟨Z2017,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u78 Z700 78),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1415,(R (zp false [17,20] [46] 0 1 (by decide)) u18 18),Z1415,Z1415⟩,⟨Z2205,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R u64 (zu 63 0 [61,55,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 5 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z724,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(zp false [20,24] [40] 1 0 (by decide)),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 33 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1090,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1090,Z1090⟩,⟨Z1591,(zp false [3,23,29] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z369,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z369,Z369⟩,⟨Z1176,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨(R u116 Z1880 116),(zp false [5,23,33] [] 0 0 (by decide)),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨Z2764,(zp false [29,30,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1304 u90 90),(R (R (zp true [55,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2052,(zp false [9,20,23] [] 0 0 (by decide)),Z2052,Z2052⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z776,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z776,Z776⟩,⟨Z1496,(zp false [29,57] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,20,30] [] 0 0 (by decide)) u18 18),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zb 41 3 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1117 u18 18),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨(R u64 Z1638 64),(zp false [3,30,57] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z389,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z389,Z389⟩,⟨Z1194,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨Z1956,(zp false [5,53,57] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z596,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z596,Z596⟩,⟨(R Z1333 u18 18),(zp false [5,53] [40] 1 0 (by decide)),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2072,(zp false [9,54,57] [] 0 0 (by decide)),Z2072,Z2072⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 21 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R Z933 u84 84) u90 90),(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1519,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1519,Z1519⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,24,30] [] 0 0 (by decide)) u18 18),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z323,(zb 53 1 (by decide)),Z323,Z323⟩,⟨Z1136,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1136,Z1136⟩,⟨Z1771,(zp false [5,9,53] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u116 Z2671 116),(zp false [23,27,29] [] 0 0 (by decide)),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z405,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z405,Z405⟩,⟨Z1214,(zp true [35,37,38] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z1986,(zp false [6,20,39] [] 0 0 (by decide)),Z1986,Z1986⟩,(R u116 (zu 55 1 [54,51,23] (by decide)) 116)⟩,⟨⟨Z617,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z617,Z617⟩,⟨Z1395,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z1395,Z1395⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩,⟨⟨⟨Z176,(zb 25 5 (by decide)),Z176,Z176⟩,⟨Z997,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Z997,Z997⟩,⟨Z1575,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,29,54] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z346,(m.conC 1 (by decide)),Z346,Z346⟩,⟨Z1153,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1153,Z1153⟩,⟨Z1833,(R (zp false [5,17,29] [] 0 0 (by decide)) u18 18),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,35,38] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1243,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1243,Z1243⟩,⟨Z2022,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2022,Z2022⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u78 Z708 78),(zp true [14,22,26] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1420,(R (zp false [17,24] [46] 0 1 (by decide)) u18 18),Z1420,Z1420⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 7 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z749 u16 16),(zp true [14,37,55] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(zp false [20,53] [40] 1 0 (by decide)),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u18 18),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 35 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1095,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1612,(zp false [3,24,39] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u113 Z2521 113),(zp false [18,27,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1180,Z1180⟩,⟨Z1890,(zp false [5,24,30] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2781 u126 126),(zp false [29,33,54] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1310,(zp false [3,20] [40] 1 0 (by decide)),Z1310,Z1310⟩,⟨Z2056,(zp false [9,23,30] [] 0 0 (by decide)),Z2056,Z2056⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u78 Z814 78),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1501,(zp false [33,39] [40] 1 0 (by decide)),Z1501,Z1501⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,20,54] [] 0 0 (by decide)) u18 18),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z287 78),(zb 44 1 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1124,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1124,Z1124⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(zp false [20,29,53] [] 0 0 (by decide)),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨Z393,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z393,Z393⟩,⟨Z1198,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1198,Z1198⟩,⟨Z1964,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127)⟩,⟨⟨Z603,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z603,Z603⟩,⟨Z1371,(R (zp false [9,17] [40] 1 0 (by decide)) u18 18),Z1371,Z1371⟩,⟨Z2081,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u18 18),Z2081,Z2081⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z957,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96) u112 112),Z957,Z957⟩,⟨Z1526,(R (zp false [3,9,17] [] 0 0 (by decide)) u18 18),Z1526,Z1526⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,24,57] [] 0 0 (by decide)) u18 18),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z331,(zb 54 0 (by decide)),Z331,Z331⟩,⟨Z1141,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112) u127 127),Z1141,Z1141⟩,⟨Z1778,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨(R u116 (R Z2679 u84 84) 116),(zp false [23,29,33] [] 0 0 (by decide)),(R u116 (R Z2679 u84 84) 116),(R u116 (R Z2679 u84 84) 116)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u90 90) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1218,(zp true [35,38,55] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1990,(zp false [6,27,29] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1407,Z1407⟩,⟨Z2177,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨Z185,(zb 26 4 (by decide)),Z185,Z185⟩,⟨Z1063,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112) u127 127),Z1063,Z1063⟩,⟨Z1579,(R (zp false [3,17,20] [] 0 0 (by decide)) u18 18),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,30,57] [] 0 0 (by decide)) u18 18),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z350,(zb 61 2 (by decide)),Z350,Z350⟩,⟨Z1158,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨Z1859,(R (zp false [5,17,53] [] 0 0 (by decide)) u18 18),Z1859,Z1859⟩,⟨Z2731,(zp false [24,30,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z500,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z500,Z500⟩,⟨(R (R Z1252 u84 84) u96 96),(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2034,(R (zp false [9,17,20] [] 0 0 (by decide)) u18 18),Z2034,Z2034⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u78 Z712 78),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1424,(R (zp false [17,29] [46] 0 1 (by decide)) u18 18),Z1424,Z1424⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 11 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u78 Z717 78),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1429,(R (zp false [17,39] [46] 0 1 (by decide)) u18 18),Z1429,Z1429⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨(R Z192 u84 84),(m.conC 5 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1071,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1071,Z1071⟩,⟨Z1584,(R (zp false [3,17,39] [] 0 0 (by decide)) u18 18),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (zp false [17,39,53] [] 0 0 (by decide)) u18 18),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,(R (R (zp true [19,61] [32] 0 1 (by decide)) u84 84) u126 126),Z356,Z356⟩,⟨Z1164,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1164,Z1164⟩,⟨(R u116 Z1869 116),(zp false [5,20,29] [] 0 0 (by decide)),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨Z2754,(zp false [27,29,54] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1278,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1278,Z1278⟩,⟨Z2044,(R (zp false [9,17,30] [] 0 0 (by decide)) u18 18),Z2044,Z2044⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 9 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z761,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z761,Z761⟩,⟨Z1487,(zp false [24,53] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u18 18),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z263,(zb 37 3 (by decide)),Z263,Z263⟩,⟨Z1104,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1104,Z1104⟩,⟨(R (R Z1622 u96 96) u127 127),(zp false [3,29,33] [] 0 0 (by decide)),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(zp false [18,29,53] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨Z382,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z382,Z382⟩,⟨Z1186,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2787,(zp false [29,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1319,(R (zp false [5,17] [40] 1 0 (by decide)) u18 18),Z1319,Z1319⟩,⟨Z2062,(zp false [9,27,53] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 59 1 [58,57,27] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 18 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1510,(zp false [3,5,6] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u18 18),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z293 78),(zb 47 2 (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1129,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1129,Z1129⟩,⟨Z1731,(zp false [5,6,39] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z398,(zp true [7,21,37] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1203,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1203,Z1203⟩,⟨Z1973,(R (zp false [6,17,27] [] 0 0 (by decide)) u18 18),Z1973,Z1973⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨Z610,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z610,Z610⟩,⟨Z1387,(zp false [9,33] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨Z2094,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u18 18),Z2094,Z2094⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩⟩,⟨⟨⟨Z161,(zb 24 2 (by decide)),Z161,Z161⟩,⟨(R Z983 u84 84),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1544 u14 14),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk45.2.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u18 18),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z336,(zb 57 0 (by decide)),Z336,Z336⟩,⟨Z1146,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1146,Z1146⟩,⟨Z1784,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1784,Z1784⟩,⟨bk49.2.2.1.2.1,(zp false [23,30,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1223,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1223,Z1223⟩,⟨Z1995,(zp false [6,29,54] [] 0 0 (by decide)),Z1995,Z1995⟩,bk49.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1412,Z1412⟩,⟨Z2202,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u78 Z721 78),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1433,(R (zp false [17,57] [46] 0 1 (by decide)) u18 18),Z1433,Z1433⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 31 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1082,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1082,Z1082⟩,⟨Z1588,(zp false [3,18,39] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,53,57] [] 0 0 (by decide)) u18 18),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z363,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),Z363,Z363⟩,⟨Z1168,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1168,Z1168⟩,⟨(R u116 Z1877 116),(zp false [5,20,57] [] 0 0 (by decide)),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨Z2759,(zp false [27,53,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1296,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),Z1296,Z1296⟩,⟨Z2049,(R (zp false [9,17,57] [] 0 0 (by decide)) u18 18),Z2049,Z2049⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 11 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z773,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z773,Z773⟩,⟨Z1492,(zp false [29,33] [46] 0 1 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,20,24] [] 0 0 (by decide)) u18 18),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z275 78),(zb 39 2 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1111,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z1111,Z1111⟩,⟨(R u64 Z1632 64),(zp false [3,29,57] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.2.2.1,(zp false [18,30,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z386,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z386,Z386⟩,⟨Z1190,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨Z1943,(zp false [5,30,53] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2811,(zp false [30,54,57] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1328 u18 18),(zp false [5,29] [40] 1 0 (by decide)),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2067,(zp false [9,30,33] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 59 1 [57,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z930 u84 84) u90 90),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1516,(zp false [3,5,23] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u18 18),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 47 5 (by decide)),Z309,Z309⟩,⟨Z1133,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1133,Z1133⟩,⟨Z1756,(zp false [5,9,27] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u116 Z2662 116),(zp false [23,24,30] [] 0 0 (by decide)),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z402,(zp true [7,22,37] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1209,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1209,Z1209⟩,⟨Z1981,(R (zp false [6,17,57] [] 0 0 (by decide)) u18 18),Z1981,Z1981⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z614,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z614,Z614⟩,⟨Z1391,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨Z165,(zb 25 1 (by decide)),Z165,Z165⟩,⟨Z988,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z988,Z988⟩,⟨Z1572,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,29,33] [] 0 0 (by decide)) u18 18),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z343,(m.conC 2 (by decide)),Z343,Z343⟩,⟨Z1150,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1150,Z1150⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u18 18),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z483,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z483,Z483⟩,⟨Z1230,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1230,Z1230⟩,⟨Z2018,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u78 Z702 78),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1416,(R (zp false [17,23] [40] 1 0 (by decide)) u18 18),Z1416,Z1416⟩,⟨Z2206,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 6 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z746 u16 16),(zp true [14,35,55] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1462 u90 90) u96 96),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 33 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1091,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1091,Z1091⟩,⟨Z1592,(zp false [3,23,30] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z372,(R (R (zp true [31,62] [16] 1 0 (by decide)) u96 96) u127 127),Z372,Z372⟩,⟨Z1177,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1177,Z1177⟩,⟨(R u116 Z1882 116),(zp false [5,23,39] [] 0 0 (by decide)),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2772,(zp false [29,30,57] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,55,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1305 u90 90),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,(zp false [9,23,24] [] 0 0 (by decide)),Z2053,Z2053⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 14 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u78 Z804 78),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u84 84) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1497,(zp false [29,57] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [17,20,33] [] 0 0 (by decide)) u18 18),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 41 4 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1121 u18 18),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u64 Z1640 64),(zp false [3,33,39] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z390,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z390,Z390⟩,⟨Z1195,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1195,Z1195⟩,⟨Z1959,(R (zp false [6,9,17] [] 0 0 (by decide)) u18 18),Z1959,Z1959⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z597,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z597,Z597⟩,⟨Z1360,(zp false [5,57] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨Z2076,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u18 18),Z2076,Z2076⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 22 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z934 u90 90),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1520,(zp false [3,6,23] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,24,33] [] 0 0 (by decide)) u18 18),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),Z328,Z328⟩,⟨Z1138,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1138,Z1138⟩,⟨Z1772,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u18 18),Z1772,Z1772⟩,⟨(R u116 (R Z2676 u84 84) 116),(zp false [23,27,30] [] 0 0 (by decide)),(R u116 (R Z2676 u84 84) 116),(R u116 (R Z2676 u84 84) 116)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1215,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1215,Z1215⟩,⟨Z1987,(zp false [6,23,27] [] 0 0 (by decide)),Z1987,Z1987⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,35,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1397,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1397,Z1397⟩,⟨Z2155,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u64 (zu 63 0 [62,61,55] (by decide)) 64)⟩⟩,⟨⟨⟨Z178,(zb 26 0 (by decide)),Z178,Z178⟩,⟨Z1006,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u84 84) u126 126),Z1006,Z1006⟩,⟨Z1576,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,29,57] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z347,(zb 61 0 (by decide)),Z347,Z347⟩,⟨Z1154,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨Z1837,(R (zp false [5,17,30] [] 0 0 (by decide)) u18 18),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,35,41] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2023,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2023,Z2023⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u78 Z709 78),(zp true [14,22,28] [] 0 0 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1421,(R (zp false [17,27] [40] 1 0 (by decide)) u18 18),Z1421,Z1421⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zb 7 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z752,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z752,Z752⟩,⟨Z1466,(zp false [20,57] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,18,24] [] 0 0 (by decide)) u18 18),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 35 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1097,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1097,Z1097⟩,⟨Z1615,(zp false [3,27,29] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.2.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [47,62] [16] 1 0 (by decide)) u112 112) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1181,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1181,Z1181⟩,⟨bk45.1.1.2.2.1,(zp false [5,27,29] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2782 u126 126),(zp false [29,33,57] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1311,(zp false [3,39] [40] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2058,(zp false [9,23,53] [] 0 0 (by decide)),Z2058,Z2058⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z828 u96 96) u112 112),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1503,(zp false [33,53] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R (zp false [17,20,57] [] 0 0 (by decide)) u18 18),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u78 Z288 78),(zb 44 5 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1125,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1125,Z1125⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [20,29,54] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨Z394,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z394,Z394⟩,⟨Z1199,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1199,Z1199⟩,⟨Z1965,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z605,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z605,Z605⟩,⟨Z1381,(R (zp false [9,17] [46] 0 1 (by decide)) u18 18),Z1381,Z1381⟩,⟨Z2082,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u18 18),Z2082,Z2082⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z141,(zb 23 1 (by decide)),Z141,Z141⟩,⟨Z959,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z959,Z959⟩,⟨Z1530,(zp false [3,9,20] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u109 Z2328 109),(R (zp false [17,27,29] [] 0 0 (by decide)) u18 18),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z332,(zb 54 1 (by decide)),Z332,Z332⟩,⟨Z1142,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126) u127 127),Z1142,Z1142⟩,⟨Z1779,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,⟨(R u116 (R Z2680 u84 84) 116),(zp false [23,29,39] [] 0 0 (by decide)),(R u116 (R Z2680 u84 84) 116),(R u116 (R Z2680 u84 84) 116)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1219,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z1219,Z1219⟩,⟨Z1991,(zp false [6,27,39] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u116 (zu 55 1 [51,39,23] (by decide)) 116)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1408,Z1408⟩,⟨Z2178,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),(zb 28 0 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1065,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1065,Z1065⟩,⟨Z1580,(R (zp false [3,17,24] [] 0 0 (by decide)) u18 18),Z1580,Z1580⟩,⟨(R Z2457 u16 16),(R (zp false [17,33,39] [] 0 0 (by decide)) u18 18),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z351,(zb 62 0 (by decide)),Z351,Z351⟩,⟨Z1160,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1160,Z1160⟩,⟨(R Z1862 u52 52),(R (zp false [5,17,54] [] 0 0 (by decide)) u18 18),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨Z2734,(zp false [27,29,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,37,38] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2035,(R (zp false [9,17,23] [] 0 0 (by decide)) u18 18),Z2035,Z2035⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u78 Z713 78),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1425,(R (zp false [17,30] [40] 1 0 (by decide)) u18 18),Z1425,Z1425⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u78 Z718 78),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1430,(R (zp false [17,53] [40] 1 0 (by decide)) u18 18),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 31 0 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1072,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1072,Z1072⟩,⟨Z1585,(R (zp false [3,17,53] [] 0 0 (by decide)) u18 18),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,39,54] [] 0 0 (by decide)) u18 18),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z357,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),Z357,Z357⟩,⟨Z1165,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1165,Z1165⟩,⟨(R u116 Z1873 116),(zp false [5,20,30] [] 0 0 (by decide)),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨Z2755,(zp false [27,30,39] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,38,55] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1279,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1279,Z1279⟩,⟨Z2046,(R (zp false [9,17,33] [] 0 0 (by decide)) u18 18),Z2046,Z2046⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z764,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z764,Z764⟩,⟨Z1488,(zp false [27,29] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,18,53] [] 0 0 (by decide)) u18 18),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 38 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1105,Z1105⟩,⟨(R (R Z1623 u96 96) u127 127),(zp false [3,29,39] [] 0 0 (by decide)),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [18,29,57] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨Z383,(zp true [7,11,35] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1187,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2807,(zp false [29,54,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1320,(R (zp false [5,17] [46] 0 1 (by decide)) u18 18),Z1320,Z1320⟩,⟨Z2063,(zp false [9,29,30] [] 0 0 (by decide)),Z2063,Z2063⟩,(R u116 (zu 59 1 [58,51,27] (by decide)) 116)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1513,(zp false [3,5,9] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.2.1.2,(R (zp false [17,23,33] [] 0 0 (by decide)) u18 18),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z296,(zb 47 3 (by decide)),Z296,Z296⟩,⟨Z1130,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),Z1130,Z1130⟩,⟨Z1742,(R (zp false [5,9,17] [] 0 0 (by decide)) u18 18),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,54,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z399,(zp true [7,21,55] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1204,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112) u127 127),Z1204,Z1204⟩,⟨Z1975,(R (zp false [6,17,29] [] 0 0 (by decide)) u18 18),Z1975,Z1975⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨Z611,(zp true [11,26,59] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1388,(zp false [9,53] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨(R Z2097 u112 112),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u18 18),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩⟩,⟨⟨⟨Z162,(zb 24 3 (by decide)),Z162,Z162⟩,⟨(R Z984 u84 84),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1545 u14 14),(zp false [3,9,53] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u18 18),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z340,(zb 57 2 (by decide)),Z340,Z340⟩,⟨Z1147,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1147,Z1147⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z463,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z463,Z463⟩,⟨Z1224,(zp true [37,38,55] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z1996,(zp false [6,39,53] [] 0 0 (by decide)),Z1996,Z1996⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1413,(R (zp false [17,18] [46] 0 1 (by decide)) u18 18),Z1413,Z1413⟩,⟨Z2203,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 5 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u78 Z722 78),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1449,(zp false [18,20] [40] 1 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 31 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1083,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1083,Z1083⟩,⟨Z1589,(zp false [3,20,39] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z365,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),Z365,Z365⟩,⟨Z1173,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1173,Z1173⟩,⟨Z1878,(zp false [5,23,27] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2760,(zp false [29,30,33] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1301 u90 90),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2050,(zp false [9,18,29] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 11 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z774,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z774,Z774⟩,⟨Z1493,(zp false [29,39] [46] 0 1 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u18 18),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z276,(zb 41 1 (by decide)),Z276,Z276⟩,⟨Z1115,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1115,Z1115⟩,⟨(R u64 Z1634 64),(zp false [3,30,33] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z387,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z387,Z387⟩,⟨Z1191,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1191,Z1191⟩,⟨Z1950,(zp false [5,30,57] [] 0 0 (by decide)),Z1950,Z1950⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨Z593,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z593,Z593⟩,⟨(R Z1329 u18 18),(zp false [5,33] [40] 1 0 (by decide)),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2068,(zp false [9,30,53] [] 0 0 (by decide)),Z2068,Z2068⟩,(R u116 (zu 59 1 [51,43,27] (by decide)) 116)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 20 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z931 u84 84) u90 90),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1517,(zp false [3,5,29] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.2.1.1.1.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u18 18),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z310,(zb 48 2 (by decide)),Z310,Z310⟩,⟨Z1134,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨Z1768,(zp false [5,9,29] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u116 Z2665 116),(zp false [23,24,33] [] 0 0 (by decide)),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z403,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z403,Z403⟩,⟨Z1212,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u127 127),Z1212,Z1212⟩,⟨Z1982,(zp false [6,18,29] [] 0 0 (by decide)),Z1982,Z1982⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨Z615,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z615,Z615⟩,⟨Z1393,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1393,Z1393⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨Z172,(zb 25 3 (by decide)),Z172,Z172⟩,⟨Z994,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Z994,Z994⟩,⟨Z1573,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [17,29,39] [] 0 0 (by decide)) u18 18),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z344,(m.conC 8 (by decide)),Z344,Z344⟩,⟨Z1151,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1151,Z1151⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u18 18),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [23,33,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1231,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1231,Z1231⟩,⟨Z2020,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1417,(R (zp false [17,23] [46] 0 1 (by decide)) u18 18),Z1417,Z1417⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 6 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z747 u16 16),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1463 u84 84) u90 90),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u107 Z2241 107),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 33 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1093,(zp true [22,26,28] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1609,(zp false [3,23,39] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,23,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1178,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1178,Z1178⟩,⟨(R u116 Z1883 116),(zp false [5,23,53] [] 0 0 (by decide)),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨Z2773,(zp false [29,33,39] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1306,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1306,Z1306⟩,⟨Z2054,(zp false [9,23,27] [] 0 0 (by decide)),Z2054,Z2054⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 14 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u78 Z805 78),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1499,(zp false [30,33] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [17,20,39] [] 0 0 (by decide)) u18 18),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 41 5 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1122,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z1122,Z1122⟩,⟨(R u64 Z1643 64),(zp false [3,39,53] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z391,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z391,Z391⟩,⟨Z1196,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),Z1196,Z1196⟩,⟨Z1961,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u18 18),Z1961,Z1961⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z599,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z599,Z599⟩,⟨Z1362,(R (zp false [6,17] [46] 0 1 (by decide)) u18 18),Z1362,Z1362⟩,⟨Z2078,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u18 18),Z2078,Z2078⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 22 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z936,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z936,Z936⟩,⟨Z1523,(zp false [3,6,29] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,24,39] [] 0 0 (by decide)) u18 18),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 53 4 (by decide)),Z329,Z329⟩,⟨Z1139,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z1139,Z1139⟩,⟨Z1774,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1774,Z1774⟩,⟨(R u116 (R Z2677 u84 84) 116),(zp false [23,27,53] [] 0 0 (by decide)),(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1216,(zp true [35,37,55] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z1988,(zp false [6,23,29] [] 0 0 (by decide)),Z1988,Z1988⟩,(R u116 (zu 55 1 [53,51,39] (by decide)) 116)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1403,Z1403⟩,⟨Z2175,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩⟩,⟨⟨⟨Z180,(zb 26 1 (by decide)),Z180,Z180⟩,⟨Z1042,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1042,Z1042⟩,⟨Z1577,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,30,39] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z348,(zb 61 1 (by decide)),Z348,Z348⟩,⟨Z1155,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z1850,(R (zp false [5,17,33] [] 0 0 (by decide)) u18 18),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,54,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2025,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u78 Z710 78),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1422,(R (zp false [17,27] [46] 0 1 (by decide)) u18 18),Z1422,Z1422⟩,⟨bk43.1.2.2.1.1,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 7 3 (by decide)),Z35,Z35⟩,⟨Z755,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z755,Z755⟩,⟨Z1467,(zp false [23,27] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u18 18),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1098,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨(R Z1619 u96 96),(zp false [3,27,30] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,27,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1182,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Z1182,Z1182⟩,⟨bk109.1.1.2.1.1,(zp false [5,27,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2784 u126 126),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z565,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z565,Z565⟩,⟨Z1313,(zp false [3,39] [46] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2059,(zp false [9,23,57] [] 0 0 (by decide)),Z2059,Z2059⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 18 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1506,(zp false [33,57] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u18 18),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z289,(m.conC 4 (by decide)),Z289,Z289⟩,⟨Z1126,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u127 127),Z1126,Z1126⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,6,17] [] 0 0 (by decide)) u18 18),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u116 bk113.2.1.2.1.1 116),(zp false [20,30,53] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨Z395,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Z395,Z395⟩,⟨Z1200,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1200,Z1200⟩,⟨Z1967,(R (zp false [6,17,18] [] 0 0 (by decide)) u18 18),Z1967,Z1967⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64)⟩,⟨⟨Z607,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z607,Z607⟩,⟨Z1382,(zp false [9,20] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨Z2085,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u18 18),Z2085,Z2085⟩,(R (R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126) u127 127)⟩⟩,⟨⟨⟨Z158,(zb 23 2 (by decide)),Z158,Z158⟩,⟨Z962,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z962,Z962⟩,⟨Z1532,(zp false [3,9,29] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u18 18),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z333,(zb 54 2 (by decide)),Z333,Z333⟩,⟨Z1143,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1143,Z1143⟩,⟨Z1780,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨Z2681,(zp false [23,29,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1220,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1220,Z1220⟩,⟨Z1992,(zp false [6,29,33] [] 0 0 (by decide)),Z1992,Z1992⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1409,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1409,Z1409⟩,⟨Z2195,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2195,Z2195⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩⟩,⟨⟨⟨Z189,(zb 28 1 (by decide)),Z189,Z189⟩,⟨Z1067,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),Z1067,Z1067⟩,⟨Z1581,(R (zp false [3,17,27] [] 0 0 (by decide)) u18 18),Z1581,Z1581⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,33,53] [] 0 0 (by decide)) u18 18),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z352,(m.conC 6 (by decide)),Z352,Z352⟩,⟨Z1161,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1161,Z1161⟩,⟨(R Z1863 u52 52),(R (zp false [5,17,57] [] 0 0 (by decide)) u18 18),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨Z2744,(zp false [27,29,33] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1254,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1254,Z1254⟩,⟨Z2038,(R (zp false [9,17,24] [] 0 0 (by decide)) u18 18),Z2038,Z2038⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u78 Z714 78),(zp true [14,26,28] [] 0 0 (by decide)),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1426,(R (zp false [17,30] [46] 0 1 (by decide)) u18 18),Z1426,Z1426⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u78 Z719 78),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1431,(R (zp false [17,53] [46] 0 1 (by decide)) u18 18),Z1431,Z1431⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 31 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1076,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1076,Z1076⟩,⟨Z1586,(R (zp false [3,17,57] [] 0 0 (by decide)) u18 18),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,39,57] [] 0 0 (by decide)) u18 18),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z359,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z359,Z359⟩,⟨Z1166,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨(R u116 Z1875 116),(zp false [5,20,33] [] 0 0 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨Z2756,(zp false [27,30,53] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1292,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1292,Z1292⟩,⟨Z2047,(R (zp false [9,17,39] [] 0 0 (by decide)) u18 18),Z2047,Z2047⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 11 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z767,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z767,Z767⟩,⟨Z1489,(zp false [27,30] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,18,57] [] 0 0 (by decide)) u18 18),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 38 3 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1109,(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),Z1109,Z1109⟩,⟨Z1627,(zp false [3,29,53] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [18,30,33] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨Z384,(zp true [7,11,41] [] 0 0 (by decide)),Z384,Z384⟩,⟨Z1188,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1188,Z1188⟩,⟨bk109.1.2.1.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2809,(zp false [30,33,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z589,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z589,Z589⟩,⟨Z1323,(zp false [5,20] [40] 1 0 (by decide)),Z1323,Z1323⟩,⟨Z2064,(zp false [9,29,33] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1514,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u18 18),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩⟩,⟨⟨Z300,(zb 47 4 (by decide)),Z300,Z300⟩,⟨Z1131,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1131,Z1131⟩,⟨Z1754,(zp false [5,9,20] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u116 Z2659 116),(zp false [23,24,27] [] 0 0 (by decide)),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z400,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z400,Z400⟩,⟨Z1206,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1206,Z1206⟩,⟨Z1976,(R (zp false [6,17,39] [] 0 0 (by decide)) u18 18),Z1976,Z1976⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨Z612,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z612,Z612⟩,⟨Z1389,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u18 18),Z1389,Z1389⟩,⟨Z2098,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u18 18),Z2098,Z2098⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩⟩,⟨⟨⟨Z163,(zb 24 4 (by decide)),Z163,Z163⟩,⟨(R Z985 u84 84),(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u78 Z1553 78),(zp false [3,9,57] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u18 18),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 57 4 (by decide)),Z341,Z341⟩,⟨Z1148,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1148,Z1148⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u18 18),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [23,30,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z474,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z474,Z474⟩,⟨Z1225,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1225,Z1225⟩,⟨Z2006,(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u18 18),Z2006,Z2006⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u78 Z699 78),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1414,(R (zp false [17,20] [40] 1 0 (by decide)) u18 18),Z1414,Z1414⟩,⟨Z2204,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(R u64 (zu 63 0 [61,55,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u78 Z723 78),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(zp false [20,23] [40] 1 0 (by decide)),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 11 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1089,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1089,Z1089⟩,⟨Z1590,(zp false [3,23,27] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,23,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z366,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),Z366,Z366⟩,⟨Z1175,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1175,Z1175⟩,⟨(R u116 Z1879 116),(zp false [5,23,29] [] 0 0 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2763,(zp false [29,30,39] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126) u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2051,(zp false [9,18,57] [] 0 0 (by decide)),Z2051,Z2051⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 14 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z775,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),Z775,Z775⟩,⟨Z1494,(zp false [29,53] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u18 18),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z277,(zb 41 2 (by decide)),Z277,Z277⟩,⟨(R Z1116 u18 18),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1636,(zp false [3,30,39] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z388,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z388,Z388⟩,⟨Z1193,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨Z1955,(zp false [5,33,53] [] 0 0 (by decide)),Z1955,Z1955⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z594,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z594,Z594⟩,⟨Z1330,(zp false [5,39] [40] 1 0 (by decide)),Z1330,Z1330⟩,⟨Z2069,(zp false [9,30,57] [] 0 0 (by decide)),Z2069,Z2069⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 21 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z932 u84 84),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1518,(zp false [3,5,39] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u18 18),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z320,(zb 53 0 (by decide)),Z320,Z320⟩,⟨Z1135,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1135,Z1135⟩,⟨Z1770,(zp false [5,9,30] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R u116 Z2666 116),(zp false [23,24,57] [] 0 0 (by decide)),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z404,(zp true [7,22,55] [] 0 0 (by decide)),Z404,Z404⟩,⟨Z1213,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126) u127 127),Z1213,Z1213⟩,⟨Z1984,(zp false [6,20,29] [] 0 0 (by decide)),Z1984,Z1984⟩,(R u116 (zu 55 1 [54,51,39] (by decide)) 116)⟩,⟨⟨Z616,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z616,Z616⟩,⟨Z1394,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1394,Z1394⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 25 4 (by decide)),Z174,Z174⟩,⟨Z995,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),Z995,Z995⟩,⟨Z1574,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,29,53] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z345,(m.conC 0 (by decide)),Z345,Z345⟩,⟨Z1152,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1152,Z1152⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u18 18),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [23,33,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z485 u14 14),(zp true [7,35,37] [] 0 0 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1237,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1237,Z1237⟩,⟨Z2021,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2021,Z2021⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u78 Z705 78),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1419,(R (zp false [17,24] [40] 1 0 (by decide)) u18 18),Z1419,Z1419⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 7 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z748 u16 16),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1464 u84 84) u96 96),(zp false [20,33] [40] 1 0 (by decide)),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨Z2242,(R (zp false [17,18,20] [] 0 0 (by decide)) u18 18),Z2242,Z2242⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1094,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1094,Z1094⟩,⟨Z1610,(zp false [3,24,30] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1179,Z1179⟩,⟨Z1885,(zp false [5,23,57] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2776,(zp false [29,33,53] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1308,(R (zp false [3,17] [46] 0 1 (by decide)) u18 18),Z1308,Z1308⟩,⟨Z2055,(zp false [9,23,29] [] 0 0 (by decide)),Z2055,Z2055⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 14 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z808,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z808,Z808⟩,⟨Z1500,(zp false [30,33] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.1.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u18 18),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z285,(zb 44 0 (by decide)),Z285,Z285⟩,⟨Z1123,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1123,Z1123⟩,⟨(R Z1646 u16 16),(zp false [3,39,54] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(zp false [20,29,39] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨Z392,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z392,Z392⟩,⟨Z1197,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1197,Z1197⟩,⟨Z1962,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z602,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z602,Z602⟩,⟨Z1365,(zp false [6,30] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨Z2079,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u18 18),Z2079,Z2079⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 22 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z941,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z941,Z941⟩,⟨Z1524,(zp false [3,6,39] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,24,53] [] 0 0 (by decide)) u18 18),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z330,(zb 53 5 (by decide)),Z330,Z330⟩,⟨Z1140,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1140,Z1140⟩,⟨Z1775,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,⟨(R u116 (R Z2678 u84 84) 116),(zp false [23,27,57] [] 0 0 (by decide)),(R u116 (R Z2678 u84 84) 116),(R u116 (R Z2678 u84 84) 116)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1217,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1217,Z1217⟩,⟨Z1989,(zp false [6,23,39] [] 0 0 (by decide)),Z1989,Z1989⟩,(R u116 (zu 55 1 [53,51,23] (by decide)) 116)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1404,Z1404⟩,⟨Z2176,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z182,(zb 26 2 (by decide)),Z182,Z182⟩,⟨Z1050,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),Z1050,Z1050⟩,⟨Z1578,(R (zp false [3,17,18] [] 0 0 (by decide)) u18 18),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,30,53] [] 0 0 (by decide)) u18 18),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z349,(m.conC 7 (by decide)),Z349,Z349⟩,⟨Z1157,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1157,Z1157⟩,⟨(R Z1858 u52 52),(R (zp false [5,17,39] [] 0 0 (by decide)) u18 18),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,27,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,35,55] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1251 u96 96),(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2029,(R (zp false [9,17,18] [] 0 0 (by decide)) u18 18),Z2029,Z2029⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u78 Z711 78),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1423,(R (zp false [17,29] [40] 1 0 (by decide)) u18 18),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 7 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z756,(zp true [14,38,55] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1471,(zp false [23,29] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u18 18),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 37 0 (by decide)),Z244,Z244⟩,⟨Z1099,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1099,Z1099⟩,⟨(R (R Z1620 u96 96) u127 127),(zp false [3,27,39] [] 0 0 (by decide)),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z380,(R (R (zp true [61,62] [16] 1 0 (by decide)) u126 126) u127 127),Z380,Z380⟩,⟨Z1184,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1184,Z1184⟩,⟨bk109.1.1.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2785 u126 126),(zp false [29,39,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z579,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z579,Z579⟩,⟨Z1314,(zp false [5,9] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨Z2060,(zp false [9,27,30] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩,⟨⟨⟨Z87,(zb 18 2 (by decide)),Z87,Z87⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u90 90) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1507,(zp false [39,53] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u18 18),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z290 78),(zb 47 0 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1127,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1127,Z1127⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,6,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.1,(zp false [20,30,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z396,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z396,Z396⟩,⟨Z1201,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1201,Z1201⟩,⟨Z1969,(R (zp false [6,17,20] [] 0 0 (by decide)) u18 18),Z1969,Z1969⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z608,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z608,Z608⟩,⟨Z1383,(zp false [9,29] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨Z2088,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u18 18),Z2088,Z2088⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64)⟩⟩,⟨⟨⟨Z159,(zb 24 0 (by decide)),Z159,Z159⟩,⟨Z979,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96) u126 126),Z979,Z979⟩,⟨Z1537,(zp false [3,9,30] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u18 18),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z334,(zb 54 5 (by decide)),Z334,Z334⟩,⟨Z1144,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1144,Z1144⟩,⟨Z1781,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1221,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1221,Z1221⟩,⟨Z1993,(zp false [6,29,39] [] 0 0 (by decide)),Z1993,Z1993⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1410,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1410,Z1410⟩,⟨Z2197,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R Z190 u84 84),(zb 29 0 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1068,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126) u127 127),Z1068,Z1068⟩,⟨Z1582,(R (zp false [3,17,29] [] 0 0 (by decide)) u18 18),Z1582,Z1582⟩,⟨bk49.1.1.1.1.1,(R (zp false [17,33,54] [] 0 0 (by decide)) u18 18),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z353,(zb 62 3 (by decide)),Z353,Z353⟩,⟨Z1162,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨(R u116 Z1866 116),(zp false [5,18,29] [] 0 0 (by decide)),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨Z2749,(zp false [27,29,39] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z512,(zp true [7,37,55] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1255,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1255,Z1255⟩,⟨Z2041,(R (zp false [9,17,27] [] 0 0 (by decide)) u18 18),Z2041,Z2041⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u78 Z715 78),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1427,(R (zp false [17,33] [40] 1 0 (by decide)) u18 18),Z1427,Z1427⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.conC 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
