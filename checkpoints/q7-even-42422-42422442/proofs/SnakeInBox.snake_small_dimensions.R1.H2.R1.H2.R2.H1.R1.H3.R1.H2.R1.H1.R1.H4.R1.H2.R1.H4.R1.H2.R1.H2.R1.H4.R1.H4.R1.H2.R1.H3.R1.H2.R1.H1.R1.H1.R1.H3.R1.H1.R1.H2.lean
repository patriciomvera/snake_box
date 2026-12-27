import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7449944113) (lf 846773497706807344) (lf 57349)) (node (lf 10478164998020038557708) (lf 878307490654584856) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 64324987412517) (lf 8264979101420431556638) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 122606285078542) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 79791760605869319544422404) (lf 115457101795695841518534718) (lf 8707709970787567370278) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638710399019) (lf 819750801236213806) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 122607358115888) (lf 1728663) (lf 1728663))) (node (node (lf 96217938911371) (lf 3326245) (lf 96217938911371) (lf 96217938911371)) (node (lf 129205167038635) (lf 7379562399781945344016) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362592313) (lf 9371954891426951331886) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 936836692550746120) (lf 2089183) (lf 2089183))) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971431) (lf 112161729380380) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 8265069192104676802624) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 8781316789903305113614) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1597579) (lf 16443662515) (lf 1062952876890751036) (lf 1597579)) (node (lf 106113677910169) (lf 900827139132686376) (lf 106113677910169) (lf 106113677910169)) (node (lf 99517816152213) (lf 9371900839435329765406) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 122605479067668) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 6936777509209513541680) (lf 7379454317793767399558)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 1126003273486385306) (lf 12215222326) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1777877) (lf 122608700391480) (lf 1777877) (lf 1777877))) (node (node (lf 44531361898505) (lf 3244337) (lf 44531361898505) (lf 44531361898505)) (node (lf 130303739125901) (lf 918817891967795224) (lf 130303739125901) (lf 130303739125901)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1062924286098341896) (lf 942183) (lf 942183))) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (node (lf 3288670225) (lf 12482723868) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162629) (lf 113263388508236) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8781587005880947834894) (lf 1925227) (lf 1925227)))) (node (node (node (lf 11074084997) (lf 2023543) (lf 6936768495413189017636) (lf 11074084997)) (node (lf 352291) (lf 1008913530995081268) (lf 352291) (lf 352291)) (node (lf 34638441930791) (lf 7379481348182792060968) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 1004396186398179364) (lf 1745107) (lf 1745107))) (node (node (lf 15944059559941) (lf 3211535) (lf 8560136024794692288562) (lf 15944059559941)) (node (lf 57728186064937) (lf 86871082516496) (lf 57728186064937) (lf 57728186064937)) (node (lf 105565801365684) (lf 14228488276) (lf 105565801365684) (lf 105565801365684)) (node (lf 104576584825608356753915930) (lf 129757338239038) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 97316511015049) (lf 3359035) (lf 97316511015049) (lf 97316511015049)) (node (lf 8707709976289488437388) (lf 95667712540696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412634141899923931268) (lf 9371900852629469298742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 9002947931467330224136) (lf 1597603) (lf 1597603))) (node (node (lf 10330428896601853558792) (lf 3285391) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912512144) (lf 6862945487022662680606) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306960629957) (lf 122606285029384) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 792714902036152340) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 11208351879) (lf 135256306680024) (lf 1071946878650138660) (lf 11208351879)) (node (lf 125906229469349) (lf 12483584058) (lf 125906229469349) (lf 125906229469349)) (node (lf 31339772813337) (lf 102265856147496) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 950362886608748582) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1171471) (lf 3391773) (lf 936852081955291196) (lf 1171471)) (node (lf 8560081976655523119240) (lf 7084333429808762830864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705591) (lf 102266258800686) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 630578718783406088) (lf 6510321749) (lf 6510321749))) (node (node (lf 7674566190327676371080) (lf 3547567) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61027123585067) (lf 112160387203096) (lf 61027123585067) (lf 61027123585067)) (node (lf 48933166948361) (lf 113262180548666) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 6936714439023520940044) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080612379) (lf 3473791) (lf 2080612379) (lf 2080612379)) (node (lf 102816619585683) (lf 7600842271570151194654) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967751) (lf 122606285062156) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 8781532965983954173972) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7315726385) (lf 846774597218435122) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 10939990040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339638464533) (lf 7527136360068471586846) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 1004399483456716814) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 110511187370119) (lf 140204511707358) (lf 8781587019075087368230) (lf 110511187370119)) (node (lf 100616656707719) (lf 954875284275494988) (lf 100616656707719) (lf 100616656707719)) (node (lf 94902964506261946789871642) (lf 11678351406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 122607358165040) (lf 2023623) (lf 2023623))) (node (node (lf 113811198828687) (lf 3260711) (lf 113811198828687) (lf 113811198828687)) (node (lf 8633859947400709554314) (lf 9371810759746200797200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362575921) (lf 105565196386356) (lf 4362575921) (lf 4362575921)) (node (lf 123709890896033) (lf 6936723444023752441864) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 99516071190675) (lf 3457359) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071953480082866342) (lf 900815587817930780) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 6936714440123032567822) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1089541) (lf 2007157) (lf 130852622024766) (lf 1089541)) (node (lf 123708011454623) (lf 1144021519011135528) (lf 123708011454623) (lf 123708011454623)) (node (lf 134702859460773) (lf 783720904437121064) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 122606687879206) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 2885787659) (lf 3350935) (lf 1044931877552980016) (lf 2885787659)) (node (lf 26940786663433) (lf 6420151563962208682000) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738222026805) (lf 954865387127341114) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272217) (lf 130856849883192) (lf 15101272217) (lf 15101272217))) (node (node (lf 44533509398541) (lf 3227955) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915728511117) (lf 86871619387416) (lf 103915728511117) (lf 103915728511117)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 7674692286165279014920) (lf 1925349) (lf 1925349))) (node (node (lf 10268893331) (lf 3408225) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 1008911876090232860) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 139651667968076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 87970862792724) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221601413) (lf 2023655) (lf 6936777502612443775012) (lf 13221601413)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 93696104730989123407855638) (lf 95668786282536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981))) (node (node (lf 95117487743115) (lf 3440913) (lf 1062947375842574386) (lf 95117487743115)) (node (lf 97318121824421) (lf 7084306408210998558736) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244535) (lf 8264952088618760306734) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 1062972120760156228) (lf 2056413) (lf 2056413))) (node (node (lf 114910844559503) (lf 3178813) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189349391) (lf 7084369463003828371480) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 7379562422871689527354) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 720657313635139596) (lf 7852597349) (lf 7852597349))) (node (node (lf 10330573028832560988168) (lf 3195253) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 30240126951443) (lf 9371702681051725103134) (lf 30240126951443) (lf 30240126951443)) (node (lf 8117504253868195217548) (lf 1004399483054063624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 801722101290909716) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7305658333200028598407) (lf 8523833403) (lf 6567833615037838524454) (lf 7305658333200028598407)) (node (lf 6641602578041397330052) (lf 900827140743299136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953542185) (lf 8265006128515753967656) (lf 35737953542185) (lf 35737953542185)) (node (lf 680007) (lf 1044957720237375526) (lf 680007) (lf 680007))) (node (node (lf 43433863667727) (lf 3522845) (lf 1098981670956548156) (lf 43433863667727)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 34638307647519) (lf 105564793733166) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820701) (lf 8781280757807751200776) (lf 6241820701) (lf 6241820701))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 139648178307096) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 123157785346106) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 6936768482219049484300) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671579283) (lf 1597475) (lf 10671579283) (lf 10671579283)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532684431) (lf 1004399483322499084) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 90170691354660) (lf 140203773255855) (lf 140203773255855))))) (node (node (node (node (lf 1335429) (lf 860241) (lf 10737926200) (lf 1335429)) (node (lf 88521357615247) (lf 112161125400604) (lf 88521357615247) (lf 88521357615247)) (node (lf 64325524299813) (lf 105563719991326) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395921) (lf 122605076463630) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 92919001391241) (lf 1040449) (lf 846770192595255338) (lf 92919001391241)) (node (lf 127005875298439) (lf 13825761358) (lf 127005875298439) (lf 127005875298439)) (node (lf 103916399648939) (lf 918833291573428276) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 1044957720908464176) (lf 6510288981) (lf 6510288981))) (node (node (lf 7600842271574581174410) (lf 3195179) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915728511147) (lf 7600977371862391160848) (lf 103915728511147) (lf 103915728511147)) (node (lf 106115489988768) (lf 113261777895476) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714764448) (lf 792708304966385672) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 117108257235077) (lf 3424597) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 11677319196) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 846754799298215950) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1409392645) (lf 13724904574675183108148) (lf 1071986464424575084) (lf 1409392645)) (node (lf 123708011454609) (lf 1597612) (lf 123708011454609) (lf 123708011454609)) (node (lf 1098981675319574692) (lf 864785697729937448) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008921229322191048) (lf 122608164274236) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 11476770955) (lf 3293449) (lf 7674692308155511570480) (lf 11476770955)) (node (lf 57727112241161) (lf 783705503086903312) (lf 57727112241161) (lf 57727112241161)) (node (lf 11658630518499585720348) (lf 12886310976) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 761931) (lf 1044957721713770556) (lf 761931) (lf 761931))) (node (node (lf 10035389090457605750796) (lf 3359031) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130304812884133) (lf 837764098891923480) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115943859833552900) (lf 7527172402059630149686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 936823494652968968) (lf 1925351) (lf 1925351))) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783057) (lf 13690830876) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114897932) (lf 9371954909019137376334) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1098966279941685268) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1105927) (lf 17114783975) (lf 1044925280483213348) (lf 1105927)) (node (lf 10773132748219717271556) (lf 864793393975787578) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100617260679318) (lf 6863008542915004121128) (lf 100617260679318) (lf 100617260679318)) (node (lf 102762974726248130400632852) (lf 1004417077119418404) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 112709673787525) (lf 3424531) (lf 936852081955274808) (lf 112709673787525)) (node (lf 128104984289447) (lf 92368640737296) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356211759) (lf 8264961095818015064110) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 1071984269629177960) (lf 1826971) (lf 1826971))) (node (node (lf 97317584773261) (lf 3211583) (lf 97317584773261) (lf 97317584773261)) (node (lf 61026184060967) (lf 102264782405656) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503843527) (lf 105565599039546) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 7674512144379207122956) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 92487031319406406334308386) (lf 837764099294576670) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898083468) (lf 122604673810440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 936830091722686484) (lf 1957999) (lf 1957999)))) (node (node (node (lf 40133852209159) (lf 16846315707) (lf 801731996895559718) (lf 40133852209159)) (node (lf 8412526040113556504708) (lf 954870336271843392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94298575369917379513745432) (lf 112161460944936) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103367511432038938879508502) (lf 122606955462698) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81605370723245044522893318) (lf 3473695) (lf 8560226102284798001212) (lf 81605370723245044522893318)) (node (lf 10994736881380318601250) (lf 8264961079325340647440) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 96114251527134608856891438) (lf 9371864819434403758126) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 14832804045) (lf 666607515399782408) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122137102) (lf 954849988058529820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 846753699920838668) (lf 7449944167) (lf 7449944167))) (node (node (lf 12550627467) (lf 900827137522073616) (lf 12550627467) (lf 12550627467)) (node (lf 33538930286643) (lf 8264961087021922041886) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092016033906830) (lf 1004406080392364044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696787118) (lf 1098968479770247204) (lf 1144045712696787118) (lf 1144045712696787118))))) (node (node (node (node (lf 1335431) (lf 13577299093589848621104) (lf 134151156957240) (lf 1335431)) (node (lf 999887088878043278) (lf 139651063988252) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 93091568025198314593222676) (lf 8265069173412979130398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 1071979316391034894) (lf 5436416017) (lf 5436416017))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 8781496949281563050026) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 1144030866671910996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 138001260109995) (lf 837769597792239670) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 122607492382770) (lf 6510288921) (lf 6510288921))) (node (node (lf 9346855575561) (lf 3457327) (lf 9346855575561) (lf 9346855575561)) (node (lf 95119232770189) (lf 123154966773776) (lf 95119232770189) (lf 95119232770189)) (node (lf 12953452704) (lf 7084387493895012302902) (lf 12953452704) (lf 12953452704)) (node (lf 876645) (lf 7674647250169005228040) (lf 876645) (lf 876645))) (node (node (lf 954846693886673028) (lf 3408215) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362477615) (lf 837769590141796380) (lf 4362477615) (lf 4362477615)) (node (lf 13893197963) (lf 116561655005256) (lf 13893197963) (lf 13893197963)) (node (lf 15638241449) (lf 8707709957593427836942) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 4630683653) (lf 16443547861) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 1008911880453079184) (lf 878307492130979886) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1499191) (lf 6641611585233067819048) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 127558315409512) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 13624500363) (lf 3244301) (lf 846774590507515954) (lf 13624500363)) (node (lf 31338833158153) (lf 9663905808) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557187765) (lf 1008919577772163150) (lf 106115557187765) (lf 106115557187765)) (node (lf 679963) (lf 1071979319478042684) (lf 679963) (lf 679963))) (node (node (lf 88520417992845) (lf 3178809) (lf 88520417992845) (lf 88520417992845)) (node (lf 8707709976289488486564) (lf 11543969816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 8265069186607118663734) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 8781532959386884407304) (lf 1990891) (lf 1990891))) (node (node (lf 12282159239) (lf 3342697) (lf 12282159239) (lf 12282159239)) (node (lf 106114751733905) (lf 17046683676) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323589) (lf 139652204838996) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 738671706910261268) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 9597689991) (lf 16443580633) (lf 8560136017098110894116) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 954870335869190202) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 135252212498582) (lf 9371765736944066543656) (lf 135252212498582) (lf 135252212498582)) (node (lf 9003002018649834406084) (lf 1099000915631702052) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 918813498284261508) (lf 3424537) (lf 1098981670956531768) (lf 918813498284261508)) (node (lf 128104447385737) (lf 837764098355052560) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956079) (lf 7527109347266800336942) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 5460866824533992112136) (lf 1663131) (lf 1663131))) (node (node (lf 114909770817673) (lf 3375425) (lf 114909770817673) (lf 114909770817673)) (node (lf 34637770743847) (lf 105563317338136) (lf 34637770743847) (lf 34637770743847)) (node (lf 1646665) (lf 109963645616186) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 846764700271607820) (lf 6778560549) (lf 6778560549))) (node (node (lf 972861642219094152) (lf 3359103) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617462112403) (lf 6641611579735509680158) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 1062972116733624328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735087) (lf 7674692292762348781588) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 40134926016521) (lf 8523833463) (lf 846767993571999782) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 12886237248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11511056563710617518104) (lf 116559507521576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023641) (lf 1044957720505810986) (lf 2023641) (lf 2023641))) (node (node (lf 113809185431687) (lf 3195173) (lf 8781695117560772362300) (lf 113809185431687)) (node (lf 102816082665643) (lf 7527109330774125920272) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356260921) (lf 9371873826633658515502) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 8781316786604770230280) (lf 1040479) (lf 1040479))) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 11274616860) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 9371846814931498893376) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 8707709956493916209164) (lf 16577798375) (lf 16577798375))) (node (node (lf 10478020865789331144716) (lf 878294296514854936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33538661834789) (lf 7379535385880762466334) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465229) (lf 1044957718492545036) (lf 5436465229) (lf 5436465229)) (node (lf 909421) (lf 1044926383753330726) (lf 909421) (lf 909421)))))) (node (node (node (node (node (lf 155653) (lf 909393) (lf 96767761170480) (lf 155653)) (node (lf 1302559) (lf 900827138058944536) (lf 1302559) (lf 1302559)) (node (lf 33538930286629) (lf 102265185058846) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223439) (lf 1004392886386851854) (lf 6510223439) (lf 6510223439))) (node (node (lf 84122371432583) (lf 140204578889967) (lf 8781496947082539794470) (lf 84122371432583)) (node (lf 100617059377319) (lf 13423108168) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064487979) (lf 837765199745728558) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 950362887279837232) (lf 1827015) (lf 1827015))) (node (node (lf 113810124955787) (lf 3162407) (lf 113810124955787) (lf 113810124955787)) (node (lf 129205167055019) (lf 7600923328666862616592) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592305) (lf 139649654702126) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 6936714436824497684488) (lf 1826975) (lf 1826975))) (node (node (lf 46731190509573) (lf 3359055) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403384971407) (lf 1409052) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 113262583201856) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 846764700405825550) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1335443) (lf 16577880243) (lf 1071960076145508412) (lf 1335443)) (node (lf 123705863954585) (lf 1008913530189774888) (lf 123705863954585) (lf 123705863954585)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573321) (lf 122605479116820) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 9002812845468741419056) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 1144037463741677664) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224218816401005428890) (lf 1144014372453990454) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 122609505796152) (lf 14564368537) (lf 14564368537))) (node (node (lf 44533509398543) (lf 3309873) (lf 44533509398543) (lf 44533509398543)) (node (lf 103915728511141) (lf 10200776728) (lf 103915728511141) (lf 103915728511141)) (node (lf 1614019) (lf 102266795671606) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1071931485487300616) (lf 942187) (lf 942187))) (node (node (lf 2080579607) (lf 3473755) (lf 2080579607) (lf 2080579607)) (node (lf 4362477585) (lf 900825483422728220) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 738678309751390228) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 13221568645) (lf 8523800631) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 34638307680295) (lf 7527055300772736909352) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 1004399484933111844) (lf 1728707) (lf 1728707))) (node (node (lf 42333143965709) (lf 3293455) (lf 8707709977384637136946) (lf 42333143965709)) (node (lf 57727649128457) (lf 9371657637358869921808) (lf 57727649128457) (lf 57727649128457)) (node (lf 105565801365676) (lf 15033794656) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827037) (lf 130856849883198) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059465) (lf 3391803) (lf 114908697059465) (lf 114908697059465)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10330573011789929414664) (lf 3457393) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864788446778294416) (lf 7084306415907579953182) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886822541) (lf 1004392885984198664) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 6936768486617095995412) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 13355835527) (lf 16510681304) (lf 8781587017975575740452) (lf 13355835527)) (node (lf 99517413499013) (lf 12482797626) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953558569) (lf 9371783751342576058408) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 1004406082137194534) (lf 729159) (lf 729159))) (node (node (lf 25840603766799) (lf 3440925) (lf 1044938474622795836) (lf 25840603766799)) (node (lf 1044928033423917192) (lf 7379481334988652527632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 34638576082975) (lf 9371783754641110941742) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 7674476113383164837896) (lf 6510321741) (lf 6510321741))) (node (node (lf 7674638247921714299016) (lf 3178821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61026049810447) (lf 113259898847256) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259970569) (lf 9371873833230728282170) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 6936723446222775697420) (lf 16443613413) (lf 16443613413))) (node (node (lf 3959660571) (lf 3506559) (lf 3959660571) (lf 3959660571)) (node (lf 133603213631667) (lf 8264925058224903012382) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858267791) (lf 1004392886252634124) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 8781713109969049321492) (lf 131407411798191) (lf 131407411798191))))) (node (node (node (node (lf 1106053) (lf 893009) (lf 97867272798258) (lf 1106053)) (node (lf 10551960982613777367054) (lf 13087473688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 64325255864357) (lf 7600923336363444011038) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 122605076414478) (lf 5436448841) (lf 5436448841))) (node (node (lf 84122371432581) (lf 140204243271902) (lf 6936768498711723900970) (lf 84122371432581)) (node (lf 127005875314855) (lf 13691543628) (lf 127005875314855) (lf 127005875314855)) (node (lf 94905178124558541550665770) (lf 1144009974407479342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 950367285326413872) (lf 1630359) (lf 1630359))) (node (node (lf 6420178585566483398790) (lf 3326247) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8633913990596238000266) (lf 7527172381168909221904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4362543153) (lf 7527172400960118521908) (lf 4362543153) (lf 4362543153)) (node (lf 123709622460577) (lf 7674593206973476683784) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 117108257235091) (lf 3539279) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781442908838841073806) (lf 918829986595848220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262138234951729288) (lf 9371900858127027437632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 6936723447322287325198) (lf 1908841) (lf 1908841)))) (node (node (node (lf 872488965) (lf 64328208916533) (lf 134151156957246) (lf 872488965)) (node (lf 106113677861009) (lf 107215270019136) (lf 106113677861009) (lf 106113677861009)) (node (lf 134702859460757) (lf 810742502201393192) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912724066449) (lf 122606956314666) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 2885804043) (lf 3547567) (lf 1098975073886732336) (lf 2885804043)) (node (lf 57727649128487) (lf 7084234350616960499728) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738222026781) (lf 1008908582655885370) (lf 35738222026781) (lf 35738222026781)) (node (lf 1777865) (lf 134155384815672) (lf 1777865) (lf 1777865))) (node (node (lf 44533509398537) (lf 3277107) (lf 44533509398537) (lf 44533509398537)) (node (lf 130304812916909) (lf 774711505085333528) (lf 130304812916909) (lf 130304812916909)) (node (lf 46734412161093) (lf 7600923349557583544374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 8560136001704948105224) (lf 1990885) (lf 1990885))) (node (node (lf 10671562903) (lf 3440993) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526737) (lf 12885426204) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 116562057658446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 846764700808478740) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 11074183301) (lf 2023607) (lf 801730897786585124) (lf 11074183301)) (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 93696104730989123407757334) (lf 9371729708147047514152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 112709673787531) (lf 3457297) (lf 1071954575231533106) (lf 112709673787531)) (node (lf 92919941079177) (lf 7527028265980833103888) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356244527) (lf 98967723868206) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 1044957723055947856) (lf 1810587) (lf 1810587))) (node (node (lf 88520417976457) (lf 3244349) (lf 88520417976457) (lf 88520417976457)) (node (lf 61026184060971) (lf 100065759117336) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893181639) (lf 7527136375461634375738) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 6493920523659648335884) (lf 7047258181) (lf 7047258181))) (node (node (lf 10330573028832560971784) (lf 3228021) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 32439150206995) (lf 783720903766032414) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707800064226900869260) (lf 122604673761288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833036972) (lf 6936777493816350752788) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 1122313) (lf 17114816755) (lf 792724797640802342) (lf 1122313)) (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35737953542169) (lf 105564391079976) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 1062972118746890278) (lf 974919) (lf 974919))) (node (node (lf 81604190059559036492267526) (lf 3359007) (lf 7674728343549600366652) (lf 81604190059559036492267526)) (node (lf 32438747488267) (lf 98965710602256) (lf 32438747488267) (lf 32438747488267)) (node (lf 69823216672815) (lf 9371810776238875213870) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241755165) (lf 6936615357632695353352) (lf 6241755165) (lf 6241755165))) (node (node (lf 3422724115) (lf 3293509) (lf 3422724115) (lf 3422724115)) (node (lf 61027123585039) (lf 864777994168942620) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485861384) (lf 9371954898024021098554) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 792710504392294412) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671579275) (lf 878294295977984016) (lf 10671579275) (lf 10671579275)) (node (lf 8929061900174174208146) (lf 6863008537417445982238) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125297862) (lf 1004400582834143244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 846766900637040676) (lf 1144045712696983758) (lf 1144045712696983758))))) (node (node (node (node (lf 1597573) (lf 860209) (lf 107762877497400) (lf 1597573)) (node (lf 88521357582479) (lf 116561319460892) (lf 88521357582479) (lf 88521357582479)) (node (lf 64325524299797) (lf 9371810767442782191646) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436448785) (lf 1004417075643023374) (lf 5436448785) (lf 5436448785))) (node (node (lf 110511187435657) (lf 8523620417) (lf 7674692304856976687146) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 13826023502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399648923) (lf 954862088592457780) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 1062972119417978928) (lf 5973385289) (lf 5973385289))) (node (node (lf 7600842271574581174406) (lf 3244331) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318390292621) (lf 112159850332176) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953551024) (lf 116560312827956) (lf 12953551024) (lf 12953551024)) (node (lf 1013431976714698912) (lf 6936768480020026228744) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 918833285130780700) (lf 35737416622121) (lf 35737416622121)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257833) (lf 846754799432466446) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 2483134469) (lf 1675403389523623988) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 864779649745617040) (lf 810743601377476654) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1098981675319574676) (lf 918828893258481704) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8265082710607389065360) (lf 14966587454) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 13624254603) (lf 3326217) (lf 8560136023695180660784) (lf 13624254603)) (node (lf 31339370061861) (lf 837748699420655632) (lf 31339370061861) (lf 31339370061861)) (node (lf 1423172670715281460) (lf 1144019870012129344) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1007709) (lf 1062965523153518652) (lf 1007709) (lf 1007709))) (node (node (lf 10035389090457605750792) (lf 3408183) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130303739076749) (lf 864785696656195608) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747322053) (lf 109963377180726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 1071931485487349768) (lf 1990887) (lf 1990887))) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766697) (lf 13825064988) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323595) (lf 139651802185806) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 6567779561946705330196) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1006706695) (lf 17114783927) (lf 1098968476816965668) (lf 1006706695)) (node (lf 10773348927599102173218) (lf 878307492936286266) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 135252212596902) (lf 7527091329569755938856) (lf 135252212596902) (lf 135252212596902)) (node (lf 134704738771093) (lf 1044957720103157796) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 112711552868493) (lf 3178773) (lf 1044938474622779448) (lf 112711552868493)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356211743) (lf 100067235512366) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1071986468652433516) (lf 1728715) (lf 1728715))) (node (node (lf 114909770817677) (lf 3244351) (lf 114909770817677) (lf 114909770817677)) (node (lf 34637904994319) (lf 7527136356769936703512) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165191) (lf 9371810782835944980538) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 8707529812508821061644) (lf 7315693605) (lf 7315693605))) (node (node (lf 119307817394313) (lf 3187075) (lf 119307817394313) (lf 119307817394313)) (node (lf 92487031301390908245950482) (lf 864785697058848798) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 950373879711924232) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 1098959680723943444) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 40133852209157) (lf 16846250171) (lf 846767993437749286) (lf 40133852209157)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 11511056563710617616424) (lf 8265069178910537269288) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777875) (lf 1004406082405629994) (lf 1777875) (lf 1777875))) (node (node (lf 87420906365067) (lf 3490079) (lf 8707800054874742849596) (lf 87420906365067)) (node (lf 10994736874783047434250) (lf 100065222246416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 96114251527134608856891422) (lf 7822347324439237607470) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123160135106764) (lf 6936642379230459625480) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (node (lf 97318524510375) (lf 10603446300) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 7231970430594467725324) (lf 7047274535) (lf 7047274535))) (node (node (lf 837756402512576650) (lf 918841536031588368) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 116007872479244) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 91270202982438) (lf 1144045712428351662) (lf 1144045712428351662))))) (node (node (node (node (lf 1597575) (lf 1990771) (lf 103364830937148) (lf 1597575)) (node (lf 999887088878010510) (lf 878294296917508126) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 103915996995749) (lf 113260301500446) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223377) (lf 122606285127700) (lf 6510223377) (lf 6510223377))) (node (node (lf 7379382255801213173892) (lf 3195139) (lf 1044928579018145834) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 15033172003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 846779546229620890) (lf 864791195556511798) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5973286937) (lf 116011093688376) (lf 5973286937) (lf 5973286937))) (node (node (lf 26939175854093) (lf 3522863) (lf 26939175854093) (lf 26939175854093)) (node (lf 130303739125925) (lf 9371954874934276915216) (lf 130303739125925) (lf 130303739125925)) (node (lf 106115489988768) (lf 7527109351664846848054) (lf 106115489988768) (lf 106115489988768)) (node (lf 942181) (lf 846751500763332616) (lf 942181) (lf 942181))) (node (node (lf 954862087250813074) (lf 3424599) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288719377) (lf 864791188308672540) (lf 3288719377) (lf 3288719377)) (node (lf 8634004080183119200394) (lf 9371900862525073948744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 8781496933888400261134) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 4630814725) (lf 16443547829) (lf 6936741473815424745508) (lf 4630814725)) (node (lf 1008911880453030032) (lf 1008913530592428078) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 34638441930803) (lf 6715398561528040243240) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229187940496) (lf 129757338665068) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 7453250302387237781643) (lf 3260685) (lf 97860696080434) (lf 7453250302387237781643)) (node (lf 57728185999397) (lf 1143993478645252112) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557187757) (lf 13825835086) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 122608700391486) (lf 1007691) (lf 1007691))) (node (node (lf 97316511015053) (lf 3211577) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707655931444491223180) (lf 6641611576436974796824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747289221) (lf 113261912113206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315))) (node (node (lf 6715326495144419672198) (lf 3178861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864788446912544936) (lf 774711505487986718) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724033677) (lf 139653010145376) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 8781388850795878055956) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 10134560903) (lf 135256306680024) (lf 8707709969688055742500) (lf 10134560903)) (node (lf 99517413531813) (lf 1008908582051905594) (lf 99517413531813) (lf 99517413531813)) (node (lf 1107986125593821334) (lf 7084387486198430908456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8117540287063797563540) (lf 1004396186532397094) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 918828891648401546) (lf 3473689) (lf 114354578505784) (lf 918828891648401546)) (node (lf 128104984289417) (lf 11543904272) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823350956063) (lf 7600896323561772761134) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 6051162634893771505672) (lf 2056347) (lf 2056347))) (node (node (lf 114910844559497) (lf 3408193) (lf 114910844559497) (lf 114910844559497)) (node (lf 25841409253391) (lf 9371810764144247308312) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453701) (lf 112162668904506) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 882793497290637324) (lf 15906709733) (lf 15906709733))) (node (node (lf 972865490711134344) (lf 3383707) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 133602945179827) (lf 6715398556030482104350) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1071979315988381704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 40134926082057) (lf 8523833455) (lf 7231970444888118886438) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 13087801408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11511056563710483300376) (lf 123156577386536) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777815) (lf 1062972119015325738) (lf 1777815) (lf 1777815))) (node (node (lf 96217938927759) (lf 3227941) (lf 8781713131959281877052) (lf 96217938927759)) (node (lf 96218878664843) (lf 8264979093723850162192) (lf 96218878664843) (lf 96218878664843)) (node (lf 35738356260913) (lf 116559910174766) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 87970057486344) (lf 778271) (lf 778271))) (node (node (lf 46731190509587) (lf 3244363) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221927) (lf 1144006672784883740) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 112163071557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8781496932788888633356) (lf 15638257863) (lf 15638257863))) (node (node (lf 10478164980977407000588) (lf 878301993096364056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 33538661834773) (lf 7527109338470707314718) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 1062972117002059788) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976913) (lf 846770199171924010) (lf 7449976913) (lf 7449976913)))))) (node (node (node (node (node (lf 90119) (lf 909361) (lf 1071953479075741744) (lf 90119)) (node (lf 10551960965571011592206) (lf 954870333587488792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538930286613) (lf 9371783745845017919518) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412305) (lf 1004393985898496014) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 92918464454791) (lf 1148555360443678942) (lf 1071947978161766438) (lf 92918464454791)) (node (lf 96218610196615) (lf 13423370312) (lf 96218610196615) (lf 96218610196615)) (node (lf 67624059232299) (lf 864786797510000686) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023647) (lf 1004406082808283184) (lf 2023647) (lf 2023647))) (node (node (lf 96217938911367) (lf 3211559) (lf 96217938911367) (lf 96217938911367)) (node (lf 6862972516324592599178) (lf 8265006115321614434320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738222010417) (lf 100067638165556) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297))) (node (node (lf 46732801187861) (lf 3408207) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 810743593928343580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769540) (lf 9371873836529263165504) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 87970460188686) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597587) (lf 16846315699) (lf 1098981673909780540) (lf 1597587)) (node (lf 106113677910161) (lf 11275624488) (lf 106113677910161) (lf 106113677910161)) (node (lf 134702322573461) (lf 9371954882630858309662) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858284177) (lf 1062972117538930708) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1138699) (lf 3293443) (lf 846773490995888176) (lf 1138699)) (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126002723126591642) (lf 864793394579767354) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 127558314950712) (lf 15101272265) (lf 15101272265))) (node (node (lf 26939175837705) (lf 3162419) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390243469) (lf 7084261376612771282968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630403) (lf 9371783759039157452854) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 846751500897583112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3691192343) (lf 3318163) (lf 3691192343) (lf 3691192343)) (node (lf 11215908654132681310224) (lf 927847081589604380) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 792721505279934484) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 10000375941) (lf 2023667) (lf 9002803831672416895012) (lf 10000375941)) (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 93694038668630720082395158) (lf 7600842277067709333544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 1004400584444756004) (lf 1990867) (lf 1990867))) (node (node (lf 9887797105876965343236) (lf 3375377) (lf 8781496953679609561138) (lf 9887797105876965343236)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 103916332548268) (lf 17047060606) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810643) (lf 134155384815678) (lf 1810643) (lf 1810643))) (node (node (lf 97317584773263) (lf 3440955) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189349415) (lf 98966247473176) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6936615359831718608908) (lf 1876069) (lf 1876069))) (node (node (lf 10330573028832560988180) (lf 3482023) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466419) (lf 7600815249972386922526) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1004393985495842824) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 7231916391796985692180) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 11208417415) (lf 16376463576) (lf 6494019617145101828134) (lf 11208417415)) (node (lf 125906229502117) (lf 13087752250) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953558553) (lf 7379562412976084877352) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 122606687076390) (lf 974937) (lf 974937))) (node (node (lf 43432789811215) (lf 3473693) (lf 1062952873400713276) (lf 43432789811215)) (node (lf 1044931881915957384) (lf 8264925050528321617936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 69823216705583) (lf 7600923345159537033262) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321693) (lf 8559919828922833928200) (lf 6510321693) (lf 6510321693))) (node (node (lf 7674638256168252850312) (lf 3195205) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34637770711055) (lf 116558433779736) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485877828) (lf 8265096210403906191418) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8781397853597086302220) (lf 15906676933) (lf 15906676933))) (node (node (lf 3959676955) (lf 3539327) (lf 3959676955) (lf 3959676955)) (node (lf 6863008549520194945170) (lf 95668115193886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405666967695) (lf 1004393985764278284) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 747687708834709540) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1138821) (lf 892977) (lf 1098976176351641650) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 107214866432028) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64325255864341) (lf 7822284265248361283614) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 950362884998135822) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 92918464454789) (lf 1148555360443678942) (lf 8707664936990316838954) (lf 92918464454789)) (node (lf 100617059360903) (lf 13691805772) (lf 100617059360903) (lf 100617059360903)) (node (lf 94905178124558541550665754) (lf 819754099771097140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 1004410480854859824) (lf 2023575) (lf 2023575))) (node (node (lf 7600770206283894702214) (lf 3424553) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8633913991695749628042) (lf 7600959357463881646096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 11806208975238779568176) (lf 109963242962996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764496) (lf 6936741458422261956616) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 1071953480082866318) (lf 927837185984806940) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8560262142083443769480) (lf 123158187999296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 6936741461720796839950) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 2483101701) (lf 1675403390463279156) (lf 1071964474192019524) (lf 2483101701)) (node (lf 123705863905425) (lf 112161730093132) (lf 123705863905425) (lf 123705863905425)) (node (lf 134702322458773) (lf 819749701456150568) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 122607358967856) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 9597722763) (lf 3178761) (lf 846773491130138672) (lf 9597722763)) (node (lf 31338833174537) (lf 7526956208386795044880) (lf 31338833174537) (lf 31338833174537)) (node (lf 33539064504349) (lf 12483657786) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564270233) (lf 122608163471420) (lf 14564270233) (lf 14564270233))) (node (node (lf 10035389073414974177288) (lf 3424565) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 130304007577741) (lf 6420223625954293252120) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8707709954294892953608) (lf 1876163) (lf 1876163))) (node (node (lf 10268893319) (lf 3473761) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 1144019866924613660) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827885064449117683724) (lf 9371900865823608832078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 87970862841876) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221666949) (lf 17114783987) (lf 9002812838871671652388) (lf 13221666949)) (node (lf 1351717) (lf 13087719478) (lf 1351717) (lf 1351717)) (node (lf 100617327796375) (lf 7084360464600666636328) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 122606552858660) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 112711552835723) (lf 3522833) (lf 103358254252088) (lf 112711552835723)) (node (lf 128104447402149) (lf 7600815242275805528080) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356244511) (lf 6863008546213539004462) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1071979320820219984) (lf 1827019) (lf 1827019))) (node (node (lf 97316510998665) (lf 3277117) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637904994343) (lf 9371765728147973521432) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503794375) (lf 7822284280641524072506) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 6936642381429482881036) (lf 7047258149) (lf 7047258149))) (node (node (lf 88520954929301) (lf 3277173) (lf 88520954929301) (lf 88520954929301)) (node (lf 32439284424723) (lf 810742501530304542) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854109071898132620) (lf 950362884595482632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 801722101693562900) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13745036271623) (lf 17114816747) (lf 6936768496512700645414) (lf 13745036271623)) (node (lf 8412490009117514285188) (lf 927847087293972544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 31339638497305) (lf 9371810772940340330536) (lf 31339638497305) (lf 31339638497305)) (node (lf 581655) (lf 1071979318001647654) (lf 581655) (lf 581655))) (node (node (lf 81605370651179753903570950) (lf 3408159) (lf 8560172059089269456956) (lf 81605370651179753903570950)) (node (lf 58827831894059) (lf 6863008529720864587792) (lf 58827831894059) (lf 58827831894059)) (node (lf 69823216672799) (lf 109962840309806) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 7674485120582419595272) (lf 15101305045) (lf 15101305045))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91276186993368266130636814) (lf 900806791724777500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 139650460008506) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7674638245168773726220) (lf 15369543845) (lf 15369543845))) (node (node (lf 12550660251) (lf 864780748316999696) (lf 12550660251) (lf 12550660251)) (node (lf 8929061901273685835922) (lf 7084369466302363254814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191291231262545068174) (lf 122604942196748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983726) (lf 90170691403812) (lf 1144045712696983726) (lf 1144045712696983726))))) (node (node (node (node (lf 1138823) (lf 7047094321) (lf 127554087092280) (lf 1138823)) (node (lf 8191075032088930599054) (lf 1335324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 1044957718626762766) (lf 6510223433) (lf 6510223433))) (node (node (lf 110512261177481) (lf 794689) (lf 8560136020396645777450) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 14228414548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 138001394393267) (lf 12081004596) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 1071979318672736304) (lf 5973385241) (lf 5973385241))) (node (node (lf 7600842271574514024582) (lf 3260715) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304007577771) (lf 113259361976336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12953551008) (lf 123157382692916) (lf 12953551008) (lf 12953551008)) (node (lf 1013431976446263456) (lf 7674638242969750470664) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 117110136283269) (lf 3539285) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189333009) (lf 12080021532) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893214411) (lf 112163608428616) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 7674692289463813898254) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 4630618117) (lf 16443662549) (lf 747687701855387684) (lf 4630618117)) (node (lf 1008894837821472912) (lf 878300895061114926) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1098977826827436180) (lf 954857690277511208) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 941365585509941392) (lf 122608701145156) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 10403045515) (lf 3178765) (lf 8707709976285125509168) (lf 10403045515)) (node (lf 26940786647049) (lf 864770297587531792) (lf 26940786647049) (lf 26940786647049)) (node (lf 11658630518499585720348) (lf 13423181896) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 761883) (lf 1062972120223285308) (lf 761883) (lf 761883))) (node (node (lf 10035389090457605734408) (lf 3424567) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 130304812884109) (lf 954857689203769368) (lf 130304812884109) (lf 130304812884109)) (node (lf 125907840344261) (lf 9371846809433940754486) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547))) (node (node (lf 10671546503) (lf 3211625) (lf 10671546503) (lf 10671546503)) (node (lf 97318390276241) (lf 14227767324) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886871749) (lf 123159530176596) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 738671706507608084) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2617319431) (lf 16577781943) (lf 846766894060372004) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 900827140340645946) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135252212596886) (lf 7600878305864728363048) (lf 135252212596886) (lf 135252212596886)) (node (lf 134705007206549) (lf 1062972118612672548) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 112711552835717) (lf 3375385) (lf 1062952873400696888) (lf 112711552835717)) (node (lf 97318121808009) (lf 783720902826508304) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956087) (lf 9371765740242601426990) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 1099008066416705644) (lf 2056403) (lf 2056403))) (node (node (lf 114910844559501) (lf 3277119) (lf 114910844559501) (lf 114910844559501)) (node (lf 61027123601455) (lf 7822284261949826400280) (lf 61027123601455) (lf 61027123601455)) (node (lf 15503777927) (lf 7527172404258653405242) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 792721504743063564) (lf 7852564549) (lf 7852564549))) (node (node (lf 720660063086346376) (lf 3219847) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 92487031319405306755432466) (lf 11544018974) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 1004417075240370184) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960495) (lf 846758097967349780) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 22541666230281) (lf 1144052310303654074) (lf 91263626313766) (lf 22541666230281)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 11511056563710617616408) (lf 113260972589096) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827033) (lf 122606955511850) (lf 1827033) (lf 1827033))) (node (node (lf 96216999387275) (lf 3522847) (lf 8781587031169715273788) (lf 96216999387275)) (node (lf 10994736881380117200906) (lf 9371765723749927010320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 96114251522628260181950494) (lf 8265069182209072152622) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794719) (lf 666607515802435592) (lf 794719) (lf 794719))) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510351) (lf 864783491727163420) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 8265042170506912530496) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 7674692288364302270476) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944730714125) (lf 10939924496) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339638579221) (lf 9371765731446508404766) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523156041) (lf 122604942245900) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372022478413690945710) (lf 846768000148668454) (lf 9372022478413690945710) (lf 9372022478413690945710))))) (node (node (node (node (lf 1204363) (lf 7852679219) (lf 936852087324147772) (lf 1204363)) (node (lf 999886538786652302) (lf 10940039198) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103915996995733) (lf 9371873817837565493278) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912858317001) (lf 1004392886789505044) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 1062942977796063274) (lf 7379454313395251101828)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 1126003273486450858) (lf 918834391085056054) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272277) (lf 122608163455032) (lf 15101272277) (lf 15101272277))) (node (node (lf 44531361898509) (lf 3178801) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915460059277) (lf 139647641436176) (lf 103915460059277) (lf 103915460059277)) (node (lf 1597507) (lf 7600896327959819272246) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 74770951897096) (lf 827427) (lf 827427))) (node (node (lf 954862087049461892) (lf 3473751) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416572945) (lf 12214255644) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1071934784022233102) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 9463472261) (lf 16443416757) (lf 6567833613938326896676) (lf 9463472261)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 31339772796967) (lf 6862972514117985091624) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 130856850292846) (lf 696403) (lf 696403))) (node (node (lf 1155085) (lf 3293453) (lf 1098976173398360114) (lf 1155085)) (node (lf 57727112224777) (lf 6198817656675055681552) (lf 57727112224777) (lf 57727112224777)) (node (lf 103916399665325) (lf 1144027566593523790) (lf 103916399665325) (lf 103916399665325)) (node (lf 614427) (lf 122609505796158) (lf 614427) (lf 614427))) (node (node (lf 114908697059469) (lf 3227961) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488486540) (lf 7084333434206809341976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172896167502018) (lf 9371873831031705026614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 8707800026287440527368) (lf 1925283) (lf 1925283))) (node (node (lf 1253401) (lf 3244397) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 6420223629252828135454) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960662733) (lf 1004379691844468744) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11208302727) (lf 16510779624) (lf 8781496945983028166692) (lf 11208302727)) (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953558581) (lf 7600896320263237877800) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 1004399485067329574) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 918828891447050372) (lf 3522841) (lf 130849266188344) (lf 918828891447050372)) (node (lf 792726454291169416) (lf 1144008873016803344) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 34638576148527) (lf 7822257252446690033710) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 6493884492663606050824) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 114910844690577) (lf 3440961) (lf 114910844690577) (lf 114910844690577)) (node (lf 61026049810471) (lf 109961363914776) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 9371864826031473524794) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1062937482385784844) (lf 16443580645) (lf 16443580645))) (node (node (lf 972865490711117960) (lf 3408255) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 102816485367955) (lf 6862972508620426952734) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929432590) (lf 1004380791624548364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 8707709960891962720276) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 79790579942186610048679940) (lf 8523833407) (lf 7674692302657953431590) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 1144021520621748288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531963) (lf 139649252048936) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 1071979318270083114) (lf 1728711) (lf 1728711))) (node (node (lf 113810124972175) (lf 3260709) (lf 1071964470836232254) (lf 113810124972175)) (node (lf 129204361732267) (lf 102264245534736) (lf 129204361732267) (lf 129204361732267)) (node (lf 4362592317) (lf 9371900848231422787630) (lf 4362592317) (lf 4362592317)) (node (lf 1843423) (lf 846764700003172360) (lf 1843423) (lf 1843423))) (node (node (lf 29139004497941) (lf 3375437) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221903) (lf 95669054717980) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 9371864829330008408128) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 936825693676224524) (lf 15638257831) (lf 15638257831))) (node (node (lf 10478164998020038606868) (lf 878304192119652376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 64325524299827) (lf 7600896314765679738910) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412361) (lf 1071979316256817164) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976881) (lf 93469226287146) (lf 7449976881) (lf 7449976881)))))) (node (node (node (node (node (lf 155655) (lf 893033) (lf 97867272749106) (lf 155655)) (node (lf 10551960982613777399830) (lf 1008913529116033048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 64325524332597) (lf 7379562407478526738462) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436465169) (lf 1004396184921784334) (lf 5436465169) (lf 5436465169))) (node (node (lf 92919001325703) (lf 140204511772894) (lf 8781532975879558823974) (lf 92919001325703)) (node (lf 127005338443943) (lf 1144024269602144328) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576115755) (lf 1008901985586118702) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 116010288398384) (lf 1826967) (lf 1826967))) (node (node (lf 113810124955783) (lf 3227943) (lf 113810124955783) (lf 113810124955783)) (node (lf 8633913991695816810658) (lf 105562780467216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362575929) (lf 102266661453876) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 747672308692598792) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 83418980840616371454885892) (lf 3440975) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 792729753094504590) (lf 864786790262095900) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1071944681774759950) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 7158066364012550996100) (lf 9224480056519836713138) (lf 114359947362366) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 13087604776) (lf 123705863954577) (lf 123705863954577)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573265) (lf 122606553661476) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 1006739467) (lf 3326211) (lf 96761184452656) (lf 1006739467)) (node (lf 31339370061863) (lf 17047249022) (lf 31339370061863) (lf 31339370061863)) (node (lf 1548349) (lf 927843789363068986) (lf 1548349) (lf 1548349)) (node (lf 1843417) (lf 129757338239032) (lf 1843417) (lf 1843417))) (node (node (lf 44531361882121) (lf 3195187) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304007577765) (lf 7526983234382605828120) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7231970428395444469768) (lf 1892581) (lf 1892581))) (node (node (lf 3691241495) (lf 3375457) (lf 3691241495) (lf 3691241495)) (node (lf 97318524526761) (lf 954868679756480540) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551661581) (lf 123158993305676) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 801728704534691860) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 11074117765) (lf 2089207) (lf 801730897383931940) (lf 11074117765)) (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 93696104730989123407855654) (lf 8264925063722461151272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 122606552809508) (lf 1728659) (lf 1728659))) (node (node (lf 9887797112474035109892) (lf 3408145) (lf 9002857882564526833714) (lf 9887797112474035109892)) (node (lf 89464347826477860678565896) (lf 6862945479326081286160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105565801316524) (lf 7084360467899201519662) (lf 105565801316524) (lf 105565801316524)) (node (lf 1810635) (lf 1004417079266902084) (lf 1810635) (lf 1810635))) (node (node (lf 114909770817679) (lf 3506491) (lf 114909770817679) (lf 114909770817679)) (node (lf 34637904994347) (lf 9371756720948718764056) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8781289767206029213708) (lf 7315726437) (lf 7315726437))) (node (node (lf 84628054252196339615170568) (lf 3178869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 32439284441139) (lf 92369580261406) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132676) (lf 1004396184519131144) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233580) (lf 8781442893991406600212) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 13356032135) (lf 2056315) (lf 6936741474914936373286) (lf 13356032135)) (node (lf 125906229436549) (lf 900825489529700416) (lf 125906229436549) (lf 125906229436549)) (node (lf 31339772715033) (lf 7600923341861002149928) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 1004417077253636134) (lf 729111) (lf 729111))) (node (node (lf 43433863553039) (lf 3490077) (lf 1071960072789671996) (lf 43433863553039)) (node (lf 1044931881915941000) (lf 95667175669776) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 69823216705567) (lf 8265006131814288850990) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 8707493781512778776584) (lf 6241820749) (lf 6241820749))) (node (node (lf 7674638256168252833928) (lf 3227973) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 61027123585063) (lf 123155503644696) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135164195684672269221896) (lf 116560715481146) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 6936741460621285212172) (lf 15906676901) (lf 15906676901))) (node (node (lf 3959644179) (lf 3211649) (lf 3959644179) (lf 3959644179)) (node (lf 8929061901273753084066) (lf 9371729702649489375262) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452463) (lf 801730904363253796) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 1204357) (lf 7315529777) (lf 103364830920760) (lf 1204357)) (node (lf 88521357615255) (lf 105564055535644) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661720085) (lf 8265006123018195828766) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223437) (lf 1004406080526581774) (lf 6510223437) (lf 6510223437))) (node (node (lf 92919001325701) (lf 1040481) (lf 846770192461004842) (lf 92919001325701)) (node (lf 127005875364007) (lf 1144026468625399884) (lf 127005875364007) (lf 127005875364007)) (node (lf 94905178124558541550600218) (lf 864790096044884020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 1004417077924724784) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7600842263877932630150) (lf 3162411) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 109960827043856) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115557105825) (lf 112162266251316) (lf 106115557105825) (lf 106115557105825)) (node (lf 8302034753247350751392) (lf 7674611221371986198536) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 99516071190661) (lf 3391829) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071952929991475342) (lf 954858784151683100) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262142083443753096) (lf 139650862661696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 6936768483318561112078) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 4630585349) (lf 13724904574675183108148) (lf 1071971071261786192) (lf 4630585349)) (node (lf 123708011454617) (lf 1409187) (lf 123708011454617) (lf 123708011454617)) (node (lf 846776247694688404) (lf 837764099965665320) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085524113) (lf 14966587448) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 10403029131) (lf 3211529) (lf 7231970450385677025328) (lf 10403029131)) (node (lf 57728185999399) (lf 83572547584016) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738221977629) (lf 1144016571477246010) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777817) (lf 950367286131720252) (lf 1777817) (lf 1777817))) (node (node (lf 82209907429028706310520840) (lf 3506485) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103915460010125) (lf 92369177608216) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681115941660810297348) (lf 9371810780636921724982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 8781496930589865377800) (lf 1876131) (lf 1876131))) (node (node (lf 12282175639) (lf 3514795) (lf 12282175639) (lf 12282175639)) (node (lf 97318524493969) (lf 13422362652) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114947084) (lf 123159127523406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1062937482922655764) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221798021) (lf 16577880247) (lf 846766893926121508) (lf 13221798021)) (node (lf 55528894308389) (lf 1144021519950659638) (lf 55528894308389) (lf 55528894308389)) (node (lf 135801968418983) (lf 98967321215016) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 1004410480049553444) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 95117487743109) (lf 3391763) (lf 882808885621522488) (lf 95117487743109)) (node (lf 97318121824393) (lf 8264898028930557345808) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823350956091) (lf 7084369475098456277038) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 1062977070374420584) (lf 2056415) (lf 2056415))) (node (node (lf 114908697043081) (lf 3162431) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189316623) (lf 7084387477402337886232) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512007) (lf 8265006138411358617658) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 666609714825691148) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 92484965266054652776169490) (lf 819749700785061918) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854107422429315212) (lf 1004406080123928584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 846758097833099284) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 40133315338247) (lf 17114816699) (lf 8560081975002093977638) (lf 40133315338247)) (node (lf 8412526037914533249156) (lf 954868685058244672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35737953443865) (lf 109962437656616) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 1004399485335765034) (lf 974871) (lf 974871))) (node (node (lf 81605370723237347941498886) (lf 3440927) (lf 8707746011679214305340) (lf 81605370723237347941498886)) (node (lf 10994520702000933650442) (lf 7084369458605781860368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 69823216607263) (lf 112161863598126) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305037) (lf 720657313366704136) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169870) (lf 918821190502694940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 846753699786588172) (lf 1892455) (lf 1892455))) (node (node (lf 12550627475) (lf 878307490117713936) (lf 12550627475) (lf 12550627475)) (node (lf 1482805) (lf 7600878300367170224158) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 950362884863918092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1076488969238724782) (lf 1044925284241702948) (lf 1076488969238724782) (lf 1076488969238724782))))) (node (node (node (node (lf 1204359) (lf 663601) (lf 130852622024760) (lf 1204359)) (node (lf 999887088878043286) (lf 1597468) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 93091568025198314593337364) (lf 112160789856286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 1062972117136277518) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 110512261243017) (lf 211114689036352) (lf 8707709972986590625834) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102816351084699) (lf 1144013272942362676) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 1099000916437008432) (lf 6510288969) (lf 6510288969))) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 116557896908816) (lf 103915460059301) (lf 103915460059301)) (node (lf 106115489988768) (lf 139650057355316) (lf 106115489988768) (lf 106115489988768)) (node (lf 843877) (lf 6936777487219280986120) (lf 843877) (lf 843877))) (node (node (lf 810731505810817156) (lf 3359063) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288719401) (lf 1144013269854748700) (lf 3288719401) (lf 3288719401)) (node (lf 15772262603) (lf 113263120072776) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 8560136005003482988558) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2483200005) (lf 16443662517) (lf 6936723459416915230756) (lf 2483200005)) (node (lf 1008911880453079192) (lf 864786796906020910) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1098981675319459988) (lf 11544100904) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1008921229322190992) (lf 122609506451536) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 11476787339) (lf 3195149) (lf 8781496952580097933360) (lf 11476787339)) (node (lf 57727649128485) (lf 927820693310242832) (lf 57727649128485) (lf 57727649128485)) (node (lf 1423172670715232284) (lf 13691617356) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 680011) (lf 1071972722408276028) (lf 680011) (lf 680011))) (node (node (lf 79724190736521) (lf 3506487) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936768500368374268044) (lf 1008900884732313624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 125908377215173) (lf 112162400469046) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 8560172030501967134728) (lf 1892515) (lf 1892515))) (node (node (lf 12282224791) (lf 3260777) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766673) (lf 15033171996) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 9371954912317672259668) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 6936714443421567451156) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 2617368583) (lf 16577896681) (lf 7674692301558441803812) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 918841538850160698) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1107986125593821334) (lf 100066832859176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 1071979317867429924) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 774698310208405636) (lf 3408153) (lf 1071960072789655608) (lf 774698310208405636)) (node (lf 128104984289445) (lf 810742500590780432) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356146207) (lf 7084387489496965791790) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 5239505895649074839560) (lf 2056395) (lf 2056395))) (node (node (lf 97317584773257) (lf 3350935) (lf 97317584773257) (lf 97317584773257)) (node (lf 61026184060943) (lf 8265006119719660945432) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486430125394151096454) (lf 8265042167208377647162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 87970325921804) (lf 7852564517) (lf 7852564517))) (node (node (lf 972865490711134356) (lf 3416479) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816619602099) (lf 1144008873956327454) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 1044957718224109576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 7231970434992514236436) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 40133852274697) (lf 2089087) (lf 1044926379994841126) (lf 40133852274697)) (node (lf 25841275035655) (lf 12885426211) (lf 25841275035655) (lf 25841275035655)) (node (lf 11511025036863824265240) (lf 9371873823335123632168) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777863) (lf 1004417077522071594) (lf 1777863) (lf 1777863))) (node (node (lf 113809185431691) (lf 3178789) (lf 8707908141265799938108) (lf 113809185431691)) (node (lf 90068884532267569981440010) (lf 7084387473004291375120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1581121) (lf 113261375242286) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319))) (node (node (lf 7748434236364146507923) (lf 3539273) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221931) (lf 1008898681950502940) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 109964048269376) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8560136003903971360780) (lf 16040927463) (lf 16040927463))) (node (node (lf 33537050976269) (lf 13087408144) (lf 33537050976269) (lf 33537050976269)) (node (lf 64325255864371) (lf 7084387480700872769566) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412365) (lf 1004410478438940684) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976937) (lf 91270203031590) (lf 7449976937) (lf 7449976937))))) (node (node (node (node (lf 1335435) (lf 16846332147) (lf 1044938478381236284) (lf 1335435)) (node (lf 88521357598865) (lf 13087522846) (lf 88521357598865) (lf 88521357598865)) (node (lf 134702859460787) (lf 116558836432926) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709085573325) (lf 1004399483859370004) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 7379454317793297612932) (lf 3227907) (lf 801737494453698608) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126003273486450842) (lf 954863188104085558) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564368585) (lf 14965784632) (lf 14564368585) (lf 14564368585))) (node (node (lf 26939175854089) (lf 3211569) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304812884139) (lf 864774695634042904) (lf 130304812884139) (lf 130304812884139)) (node (lf 565315) (lf 7822257256844736544822) (lf 565315) (lf 565315)) (node (lf 876647) (lf 936823494652919816) (lf 876647) (lf 876647))) (node (node (lf 954862087250813060) (lf 3359067) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362477609) (lf 864793387331960860) (lf 4362477609) (lf 4362477609)) (node (lf 42336231399437) (lf 139651399532616) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 8781532962685419290638) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 10000343173) (lf 1103514964915290292) (lf 792723698129174564) (lf 10000343173)) (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 65424767508531) (lf 7084333443002902364200) (lf 65424767508531) (lf 65424767508531)) (node (lf 679955) (lf 1004393987374891044) (lf 679955) (lf 679955))) (node (node (lf 15944059559947) (lf 3162383) (lf 846774590641766450) (lf 15944059559947)) (node (lf 31339370061833) (lf 7084261372214724771856) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557138605) (lf 1008922876307046484) (lf 106115557138605) (lf 106115557138605)) (node (lf 1007643) (lf 127558314950718) (lf 1007643) (lf 1007643))) (node (node (lf 88520417992841) (lf 3277113) (lf 88520417992841) (lf 88520417992841)) (node (lf 8707709974640019669132) (lf 7379481339386699038744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7822338331541218279556) (lf 116560447045686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8781587002582412951560) (lf 1990851) (lf 1990851))) (node (node (lf 31337759285257) (lf 3342701) (lf 31337759285257) (lf 31337759285257)) (node (lf 864788446912544912) (lf 6715371534432717832222) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323533) (lf 1004380791356112904) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639370194860933196) (lf 6567788569145960087572) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 13355786375) (lf 16510779608) (lf 9002857874867945439268) (lf 13355786375)) (node (lf 99517145063557) (lf 12482723875) (lf 99517145063557) (lf 99517145063557)) (node (lf 31339772813353) (lf 8264979106917989695528) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 122606687027238) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 918828891648401540) (lf 3375389) (lf 1071971067906097208) (lf 918828891648401540)) (node (lf 1044931881915957412) (lf 6862972500923845558288) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 34638576148511) (lf 8264979110216524578862) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 6936606350433440595976) (lf 1810525) (lf 1810525))) (node (node (lf 6493974569610265067656) (lf 3506497) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34637770743823) (lf 9371846792941266337816) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535120437257) (lf 8265069188806141919290) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1071944681640542220) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 133603213615283) (lf 7084333437505344225310) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644899552838074382) (lf 1004384090159480844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 9002857866071852417044) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 79791760605864921497911300) (lf 8523735103) (lf 8560136018197622521894) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638710399027) (lf 810743601981456430) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 1004400585250062384) (lf 2023635) (lf 2023635))) (node (node (lf 113811198713999) (lf 3309861) (lf 8781713142954398154832) (lf 113811198713999)) (node (lf 102815948431499) (lf 9371783738148436525072) (lf 102815948431499) (lf 102815948431499)) (node (lf 35738356228145) (lf 123156980039726) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 87970057535496) (lf 1827023) (lf 1827023))) (node (node (lf 46731190542357) (lf 3391821) (lf 46731190542357) (lf 46731190542357)) (node (lf 96218744414351) (lf 98967589650460) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 7822347334334842257472) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 6936642382528994508814) (lf 16577847527) (lf 16577847527))) (node (node (lf 10478164998020038606860) (lf 864780748853870616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 29140480991253) (lf 7822257243650597011486) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 1099000914021089292) (lf 5436465225) (lf 5436465225)) (node (lf 909417) (lf 96767761121328) (lf 909417) (lf 909417)))))))
set_option maxRecDepth 524288 in
private def p37264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d54325882e970b05a478f843d047e20742e58ef702d60f4c493889d120a249444c8939053a0b5c79d87730b1e11cc13d80571e0213dc1a18eed116b05141df45cb82d2091402585cb1e7a1d9c136827105ae0fbc210842d1e763c647a087491169174648289d5124d172e02581691e3e09142e58ee30ba20fbc2138421085a3ca478c8f41048620743a788b504da1ca441689c7113224944da83d108fa120c78780b1061526d621d8f30916b207412189b51e3d17462e58ee3009605a478f824504e209a439587450ec21dac1648f3b1e823c2c2e88f0f116a0fdc2038f191e5205c4881819d032e06bc35181db0a1e131a45acf41053a22d406b81511e0122d63b9801d015a3bb486d89031132271c469819c8ba305a4122804b220e09a42e58ee301620c241d791528b97172c2e88f0f009605a478f83ef084210b478c8f41048620743a788b522fa26d614e82c905ae3c2c79d843d105a271c44c8903124a163c003c00707a522d678c80bd0f7a05a478f82451e6a061c2d388b504da0b2416b8f0b087a327442584570cf6218245ac1691e3e091439387290ec2098479d8c33055e3c2c1b98725852e179e00a83088ba302a42e58725084e3ca22e5c0bd0f7a012c0b48f1f048a09c4134872b0ec21db43b582c91e6a3d042d3818719220fdc78c91031096218433d8458830f174436385ca82d309141938323064a0c3c79e8f291dc63c3c3d280a922fe179c79a876d030e09bc14e83a705920b5c7858f1f1e761dcc45a8ef702d206743a385230c92195c7a08407106627244e5889d114226d44de878f0f7e15642ce854082d309040b481711e32120c21e82f51226273c1f88929079d22d678f8ee31e5207dc2028b8506b23cc20c3c5e71e6a1db41938f3d06463ca41928ee3061e3c3c8bf80a90f4a0fbc3928ef7030e3c642118f410e9e3d0477b80a90f4a090445a8899121e0bd44d9c4811e6122f64d288bc916b00c40fb8523116a271c063859d0a8a234e3248832830f00c40fb852301520904241816b05ea243c44c88b511a6031c0c3859d0c921512392c3ef0f4a0904210842d1e323d04241874f103a0bd44878899138e20b22f3c3251dc60c3c78780a9064e3cf43d2824106463ca43a885a70bce26cc78c848305ea1c9448749b3806a147c21084231dee3d040fb864b018e14c44b3c8b9139e259a2f3c3251dc600d41938f3d0b4e1d4428f83231e520c3c787917f01521e9412082450bce09bc395876b1e821efc4dd89bd11322284487896705ea14c423e84830c963c648b58ef68bcf0c9477183271e7a169c3a88323061e3c3c3d28245053a0e9c16482d7076a3c2c78f8f3b0ee6179c392c89913761efa2f3cf3d1dc6169c3a885290a3e02a43d282411e52240c48789b321b60bcc17a87251dda0d7423e848310363cfc78c83eb002e00740b8810f1dee179c0fb84050b962e4a8bfc0a90f4a0904122800f0052013c131804b1e6a3bdc28f87510b4e07dc06388b511722264450890f12ce0bd4298847d0906192c78c8f410ee320841f5426780963bdc0238ee30052003c006851f048a1ca439587450ec21d9c3b582671e763cf47a085a70c9614c44b1896711322284481890f136622e43b88f0f04821e9405482f5018e11f40fb84c51e511dc6184834306ee0dd41b98f3f1dda3c2c3d1877100ae08fc3928281103a10e41f48f18a2fb0914027876d04d945ee4e788faa2f31d4c01b8258a2ef05c48bac82109220faa8b6d16d1dee45ce78f840507ea10347948f191e8212448b8c76b22df20841f5800f04e145b602582710e561dac78f8f41080e0fdc7948f19092245ae0b883ea945b28b4138876722d3202479e5167916a258c06381850a6145961a7835122c73bb479f80b70f9f1ed418447cb8f961ca43e750db8482015c1ad827c961b2314089c9db11d50446088801502252c2e58686190c162c2a586d0db161617e458650db8c26181c6c84f439e86436c27e90d09e87140428390e09e6f3ca42838f1e96233cdc7a185a71dc92c2e58885ff1615458602a877304f9457e05b87af061945763c187a90fe925d64e28974a2b73c2c78a83451e1d456637e86a50c5e1c3a8abc6fd0c821a7434751558dfa1a9c388515381620c4c06b4579870245422b6c5790ada1a3a8a8c7b50fdd3a2e7468e8b0d1d37ce6f98df50d1d453e8a287eaa29b21cc4388742a297446c10e914983d6009a2c7c77304fd16262c786770b11451e29186570ed215128a2c7b30f621b728a1c6ad03b1450635681daa27f275c4c7513d8dd2193c0fd913b932244e64e888e2a26f1b940fd8707226b23844eb89a8a26716442d55131845e2daa897c6a50dfa188c89486c70e1944b637f854b0b2a18742f6512b85f20e9c1c651298a961bf431185eca24f21bc44451258dda307a891c6fd0c521bbc386512190de20941f5511f8f6a0c323f9c7330e7220943f7888c8fe31fcc39887f0a23b23ac4ed88d493c71abc0ed449d91e626bc4f141dd83c612b424641d583ba19ec0ea449b893a1b6c24d511b836207a410e5119870a0a6a88bc3a30c26030c09851158df60784887511383da085a888c51f0c2a183c296510f89a644360d38206a2173cfc79e87fd1e29442605780b30db9441e39e8729009609c2882c24106c21204178510382e20fa2880c23d04a9) (ReplayFast.packedGroup 6 0x3d0424884071e5146961208f0f07de09148cb8767063609aa133c3ef04ce09148cb876704d609bc198804b1e5245d68ba8ef6a2cf3cf40b48f150ec2459a8d1c245009e1db413751a18e9e169c3df426784ce3c6478f83f10ca6467e7948331232d46564508906945b0914138876d1e6a1d9c79e81691e2a3b8c0c385a71459194e1f7824507ea0fdc77b86531e8145ae78f83ef048a0fc41fa83f71e523bdc7a083170ca7012c3b582708b13194c32b868f0b12018e29280630bd21e042ab426787de05a478a824504ce3bdc025916b04e245a63b0876722d23cea8c9c7a505e145ae78f916b04ce3bdc1f781691e2a09148c9910310423d042038f29066212ec79e8f3109fe202479d82cd1e1611046965193a3263c3c1338ef702e2012c14e83ef02d23c5421c91952306243c44c8939232e0cc4794850508f206f40cb519d8f8a466e3d587ad0db946664068f3ca32f3cf42e5c1690b95465678791951e2945ae1338ef702e20fbc12287711e823c7c2038f29066245ac79e5195868e3cc28b5c171048a0fac41183e5009605a478a916b032e06bc22c519384ce3bdc0b883ef048a0c5c794919323231dc48c85193862e3ca412e8499092e0bfc1809193104246428c9cf2907de19548c8cf41080e3c7a32ac245220605c40258dd31baa0a4429386dd0caa0672148c743004e0a443a1802710aa06e422c426784ce3c3c8b983171e5245d62028f1ea2e709141f7917284cf0fbc133843922ea46447a0840d1e3d4646122876b104209c400783e884cf099c8bad1751e3d460e1e782f11dc61e941998f3ca2eb05a42028f29066245b62e58f3ca2d70b348b3c8091e75172e4068f1484cf3c7c20682671e810f3e05482ee84cf0a741f781691e2a09143b5882104e2004c0148047009e3b8c79a80a90a3e3cc41a382ef121e244444c889d120a099c78582cd1e761d2c8b388090b3a45aa133c51f04f61c5c3b7877522ce1d0c79f85a70f523cf20b4c24502d23c7c2e58ef7079e0fbc1fa916d081a099c78c8f0f1e820a7416482d7104209043b58f0b1e7609c43b9800f008e1dc41f48ee308fa10e4798918704f6462c8b7c9050b1f275448843cf9e62163c8c182c904ce45bc1e74725859209141b9917504da1c9c3948724a3070b241338169048a09041218f0f1e320dcc8ba826d0e4e1ca414a83d7096945d6005800d052e1cc4184516f8592099c0b4824508fa441c7878373096a0c14394800d04d9441e240848722dd12d61b9830684cf05a48be8f35048a09ac1338268879f172c77b81690b1e0b248be8f35079e3d043258755048a12d40068015014a09b43938767052e3cf41a183731e1e1e9417b890f1132441a8b7cf1908363ca225ac5cb02d2163c164917d1e6a0f3c7a084b5008e3bdc32587550072147c41989cd114625a42988f010b3a054406c4b81a30612ca25ac5cb1dee05a42c782c922fa3c7c1228ee3096a10e421d8f1908363ca427c8b810ece09b4005829306860dcc8c28f0e896b3b8c2e58ef702d2163c164917d1e6a0f3c7a0864b0eaa3c7c8b7841b1e5213e40fb84b5129622844e58832a2df3bdc7a0864b0eaa3c6440e918d124a254e44c89c7105d0f3e2c782c90b963bdc0b48f1f048a1dac136826b008e108c2148ee31e323ca40fb816b08fe10ec27c83cf124a22644a484b08b1f172c77b81691e3e0914785823f0b1e3d043b58f310882254c794842904d609c414e82d7001a003c0238f3b1dc61dcc8b7918704f6241444e8911124e462c787918d22ea3c628c6c16b079d462e05482f70f421e943e38f3ca30f0d648c68f0ea2df11f43b88f19090e3c3c18587af0f6a3cf45bec7f71e7d254e798858f1e821dac0b4824512a611f423f8f19084645ba4a9c24502d23c2c79891871e1e463478f84f9088208fc2e58ef723163b8c0fb8b7d06ee0dd479f8eed0eea015c14089071142254c8c7c87f09e12df61228f3116fa46361a1836706ca458a8c5cf0b02d23c7c79884410b1e3d043b5823f0b963bdc1228047016209b4138829d05ae108c79d8f190ee605ac1e78927113a241413d834306ce462618487b51e7d461e0b48f1f1e6213e478584410b1e3d043b5823f0b963bdc122835909024614771804704da09c414e82d708463cec78c877302d609ec2e883cea30b07dc05484b123070bbc8bfcc9d129130ce3d787c68b1f3c2c78f858f170b110479849c98a46013c3b68540936f1ffc79f48b58e721f1a3a4c523009e1db42a1458f9e162e1478c85cb1dee05a478f824518660a7416b8f3b0e921dcc2c786490c963cd4291804f0eda150c138855908361e3c4db88a3127e3cdc239458f9e1630cc16b8f3b0ee605a43a4829d047e45fc44c890304f6163c1a180571dda22d449d889d139220ca45acf1f08e613dc45a8f00a3031a8432f517f8e92441e4e388329867172c77b81691e3e45f479a87550c9630cc79d9107106545ae3e58f3ca20f0abc3b9823f138e272444c889d120624ec13d8473068613dc1dd4c338b963bdc0b4917d1e6a192c5c28f19048a1d84136826b008e106c7718f2903ee30ca5c0cee31dee07dc5c08f34993b274c4874c339e521d5479b8b939066272c450894b096d1f263d787c897033cf40c385a717012e1611f85cb1dee05a478f816b103a10f41e989251132271c5c2917d1e6a)) (q (ReplayFast.packedGroup 6 0x3c5427f82611e1e09048ad800704f6237448145c1800a0bca282c9d5116d001e78f8f0b170a001c0b482611e1e3c5428280a91dc60ccc8cc450584ce1c7c78f826102d2456c7878241053a097478a82f3121e226449c8f3109fe11ca003cf0b0e3e099c0b48f1f04c2456c7878241053a097478a8007008e3b8c05482f31e62243c27f844111b9001e390826702d20b943b0826122b63c2c7878241053a0974122827111761414794841b0b823c6477b800702d600144004505848a099c0b482e50ec209c438f826122b63c3c1208505220e0bc2282c1691e2a3c7c28288bb04ce0a7412e890f11bb226449c847291773c7c5c28f0a800f09840b4915b1e163c3c1208267053a097438f872105e62444489889d11423c7c4828929087a001c13c48a38f4e3cfa44dc7390fd920061e985d104f109860b48f151e3e098427f8f3084c3098479846538f5e442a130c8a31e3e099c14e81691e2a091413088991206194c785823f069a110438e827b04f21dd402b91628ca7200405880b70ca5200613382cd1e76228c0b48f15048a20244008f3d1e7e1ebc1c083088e470dfc03083090e620a6a329cee304ce0b3479d88a302d23c54776816306a6046c44d8ad484c324741308267053a05a478a80b1016e3b8c776835302360e92130c16904c2194c48e82670e46097c451829d02d23c54122830906860e9488581170706035c776811b1dc50986133872304c2228c6194723914605a4122872311761d84138804711ba0e0c619910a91bb3b8c12e81691e2a3bb40b1811b15ad22ee391826702d23c5479d82e511370e044008f3e8e47228c1338169048a1c8c78582cd1e76226c18487af0ca5226e451889a91570b344098f3a914705a48b6489b801a02c4516483391360022418c7670f8d1d3e4e7894a8e4709740b48f15048a459463f471d868608fc220827b04f21dd402b8f3f07063bb2329c7b5221515162e185448b97147c3aa864b0a611706122804b084e09c22dac5c10b6a1b72197c9d312490c5e45588dc84cf3c7c18b8f290b963d040b48f150a0a194c7719197065e1c6438e87551e6a45f48d1831b1e1e099c05482f3121e22644a487231dee10843a747239dc63ca412e81f7096d0cbe8cb87670ca63b8c0b48f15062e3ca428285cb1e820974122874f10660cbc137831b08423c3c1338ef7048202a40fb8031096e25244a5894d11322284451890f139622ec17980c70e46167441886490c963cd44a9c5230a8920ce3298ee302d23c5418b8f290a0a172c7a0825d009e012c79a8ef703ee192c5c9474fa32e1d9c18b85cb048a3c643a7832f04d6012c219474f8486465c0b48f15062e3ca4282825d06363c3c133874e905f019c34747c98eee1e7a329c1691e2a0c5c794850504ba0914023832f06320ccc78782670482459c13786531dee108478c874f8906460c8bf84b28ca70c5c7948047065e0ccc2e58f411e7a459c3a783191e1e1e9412082670f9219243258f350a4615142ce87bf0ca626ea3e4c047065e0ccc18c8f0f04ce172c7a083171e523cf43a7824104ba20cc4e386539132243c4d99182865f05a478a824522d209b218bc5cb1e8205a478a82451ba6194c2138ef71e3e0c5c023832f04da45f43b08f351e76192c160918118690c5e329841b1e32109c77b85cb1e8209747718031062e45f479a851f0eaa192c41785310b3a254c2d38f3d0ece1f224a9cee3062e45f479a85cb1e821d5432984271dee192c12e841b1e322074787826712a6194c20d8f190486243c88383ce905f20744b488a3139a20ba18bc653084e3bdc20d8f1902d6172c7a0881d0486097418b83311e1e099c79e87a501520bcc48988a112520f54883d1071e61194e0b48f1522d2172c7a091a31e6a1d5428f824504d609bc18b832f066200a40258f0f04ce3b8c79e8ef7048202a43d285a70c960bcc298890f13a6258a2e5c2450ed6172c3298f2908520c5c13546538b9605a4329916d863645b28b8c061052d45ae4ea891e937f3cfc77680b7223d26d67858293052a0054398830c8cab1df479d46538ed609740b48f15048a09ac136842d0846011c77b8f1f1e323b8c0fb85050ca611fc7984653848612c44a48899124a26d48c645cb8ed609740b48f15048a3c3c12082670b9609ac136842d084610a40238ef71e3e3c647948ee30a0a120c8c245cb82d245b4787876b048a0cc479485cb08fa120c78c84230ee2003c13745cb86663b8c1988f2904ce3c3c120825d02d23c542e5842d1dee3c7c282918484cf3c3c0b48f1522b60d2413380611dd9172e1998ee306623ca478782410ed609740b48f15048a09bc005804b1dee099c284918484cf3c3c0b48f15048a0d0c8ad834b052e1e0c79f425d84ba099c23e83ef048a172c78f86531e3226fc7a0840d0ca926fe12291708cab3bdc025817104e21cac1f545cb9e3e195478c825d04ce11f41f782450b963cf41988f29080a101c77b8f4102e21dc232ac25d0caa099c7878483233d195618b8f290caa45ac78c48a9915226fa32ac65502e245d232ac25d04ce11f41f782452321125e4e9890284bb0fbc122824104863c3c78c91a51e3e45cc12e83171e5210142038ef71e8205c43b8882105fe0c0424c84970ca945ce78f82431e32090478783ef048a45cc77b804b02e209c4395876b07d6) (q (ReplayFast.packedGroup 6 0x3c14204840b1dee26d47a044b7896e0cac79e852f100e3cea297c4b706223c3c78f824b1e6245d48828f0b06be14ba4dac24b232d14be8d58eec896f3c7c2978f0f000e3c1411e8f2908060c5479e875306263b8c019825911ee274c4819183096e06f40038f05047a3c7c79484030ea600cc12c88fb139e252c47c89d51276092c79b84b308f611d423e829d054210e44da452f9e3e14bc8ba8f0a93971ea419f452f9e3e001c7828f290806092c11e852f13960aec79d91ab1dda3cc4055835f1701272e78f80071e0a100c25b81bd233e23dc47c89d313aa243c49d8cc7234e0dec4e551a78496001c782823d235e0a5400b80610e661e0c1f68eed1e7e11f405587a706c60bda297cf1f000e3c147948403047a0a741d3919f11ee274c487852f0f0646b479f8eed234b1e9c1b191a181560bca297c4b7037a3ca414e8f1f000e3c14201919f11f2275449d8cc7074e092c14d80611dda3cc4055835f0a5d331e78f80071e0a100c21c847109f23cc225bc24b096e3c3c8d08f0b234e01841bc91a51e5246bc1d98cc7235a0a6a8d2d1a92349331e8d491a11e16469c1bc84b71e1e3c7c0038f051e624414794840309f2120466383d719ad46a612591a11e16469c8d58f3b00c20de432a84b71e1e3c7c0038f0523523ca420191ad053610e479884f9232146b603086551e3e001c7828403233e23dc4e9890f235946be32a8f1f000e3c14201919f11ee274c487824b052e46b63c189caa3570de43be82d122e1195678f824b000e3c1414e82bb0caa0a5a8d4c4b71e1e0ca477180a9000e3c14019832b1e7a1e943a991a11e16469c1bc8f1f049608f412a88f711f2274c4ea890f12760bd423e8f3109ba0d842658f3f0f0645c41688f3b235246ac3b88f41081611ca8d5cf1f07de11ca8d4cf1f000e3c140b88ef7081246428d3c4b71e1e3bb48d3835f1e61469e25b8f0f0156469a8cfc0071e0a08f48cf452f800e3c1411e8f3109020bbc489890f139e274c47d852f04a63b8c3a9832d1e79469e78f80071e0a46947948403096e3c3c11e8f31170313e42408b80a34b12dc8828f0ea34312dc78791751e3d1c6602b835b047a1c6413e87170e3e094c8b48b848e3308f4481890513a6275447b891104a61c645c25175800e3c14150823d1e620d6422091051e52100c8ba89d311ee467e12988dd04a21d4c7a085451e7944160038f05047a0cac1948f3d220a3b8a8b1c42522c525364e0894ca3331ddc3f6519782e210943b85191847a1d34129918188e623e44ea893a970b02ac1ad82f2939b11045c249bd890212ca469c6ed0cb920b6425881b8d561e7443044b790360c4c77183111e523bdc0fb83151e7a001c782823d0ea600cc78f8f290806096447d89cf12963cdc25b481b9e3e001c782823d062a3cf43a983131dc600cc1888f29080609648c088fb139e26f4125881b084a3d044168171000e3c1411e875300663c7c201825911fa27044e688d30331461611e82a106ce09ea8c1c0071e0a0dcc7858f3105421c72416c0071e0a1d4c006804d1e6a169c3df87a10f460c341bb8f3e903705c41888f29062a3cf41898ee32302001c782823d0ea600cc78f840304b223f44e089cd04960fac3b8881b105a3d028c0c0071e0a08f43a980331e3e100c12c88fb139e252c23e8f3109f212ca8b2c0b722c945d6481890f170945ce0038f05047a26ec1778f3f01560df4776516d8e3e0a028b4cc9d11ed459e4d2896aa2cb0dd418451638eae3d02883c5b70b8a1b72882c7a5015214bc64e82f2986b01140cb4b9380ae0a025c2c35909020bc4177871f000a0a0244ec3490156227256ac24b0e621ce414d8a2d802e0fb24d9c0ab1365272e79f8f3113771e9c88249b3800e3c144d9889c9003092c1a1880112d3005400e829b0e660fb2400c343049625a414d801700c20fb47768739069220024b4c3430e621e0c1868f3f06963c3a492c0071e0a00a401d80371e6a3bdc32b8171033915163b180071e0a00a401d803700663cd477b8ee30a46195c2a248dd847a1d5c2088252917723ec4e7894b09652286487890305e20bbc38f800504f9227611e82ee90030c34787452f8152001c78280331e6208f447b852f05e60bbc38c87a50902440479e8f290656272a297c913114224a42978f0b1222227448288f7000e3c140198f31000e3c1411e880122021c5c13d84411e3d20060038f050adb0a8478f452f92c623dc0038f0500663cc44008f3b0efa22ec78c856d07de237488089251e6a26ec79e89691e6a0a74410852e93973c541598f1e8a5f1d6c28f879f0ab214bc324883e9377147c0038f0511ee00cc880829d1376258c3d285a7234214b47a08559138f1d743cf492587de001c78289251e823c7c2048ef702e2013432b819c924b001c4928f0492d33d04492c40b1e3d23761f780071e0a1d143ab87591e823cd4410883f0cae3c7c2048ef68adb1df412380071e0a08f46e98dd504b209443a287570eb20a747a08f350f3e215c2b6844d00ca0a6245dc8f7000e3c14019823d090e226412c871b116f0f44455c43b1e3d22660038f0510bb0fcc78f480191ee001c78280330e9a440415d8f1e84cf01348a342619042440a0b4c85d0cf22192003c00702d23c54455826684bb07c40f78026800f099c14e8f1f1e163cc4220825d02d2) (ReplayFast.packedGroup 6 0x11dc489890f139e274c47d8949089a0fa439588230f3e113e355868e889b13dc23e80071e0a08f41f784b91e5212c406b8ee3006607dc12c91631ded109679884b71e3e092c0038f051ba63754226844f08e6109420e8f2909f2326c618846708820aec5998f0b1e761abc3be829505320dec03380651e7e1a3c423887f196510960038f05096e3cc4226844f084a3d043ab847307de0b8c23e8f1f047a3bdc21b80370922096478788f713a6243c23b8c31185a134c2328bbb165606ac25ac6af03b111de78f824b000e3c1411e82a105763c2c79d877d23560a54776834301560bba212c4731e3e092c0038f05083e109479484f9193630c4233844105762ccc7858f3b0d5e07643be81ad053111ce78f824b000e3c141308c8f191a118c615444f85c63cc425b8f1f07ae113c2808c8e889f0b8c1eb844d1e6212dc78f824b000e3c146ea84090816100c77b8f411e5245dc24a8f0f0a0230c415082bb1e163cec22791ab110e3bb4659835f10fe32141bd8f3e889b0b8c23e8f31096e3c7c12580071e0a08f46e98dd5053a11cc787844d1e1611048c388a113a623dc23b83d708f6102420584031dee3d047948925092a124c12a84998eb21d4c79a8f3d009a16d48a3447b800e3c1411e825304a21d5c4928f4088ef3c7c2808c9a889b0a742398f0f05c611f478f824b000e3c1411e82d11e761d34226834305060dec79f87a705e2244c4e788fb04a60fbc130c40908163bdc1308f40889b001c7828f3b0e9a11cc78782e31e6212dc78f823d1ba6375423b843907c20f5c226844f0a02323c642840908160d7c1b08ef71e823bb479f89250b12095447c89d5127611e40de819a88ef11f47988f1f0496001c782823d08ee0a6c3c18f3f0f4e0d841788c851902244c22e89cf11f6094a23bcf311e3e375403080651dda0d7c6428c8109f2134c7948bcb09260872239c2e31e6212dc78f824b000e3c146ea849109323ca420184f9233e323c47b83d713a6326c481844123063c2c64284eb19660c1479f888d06d61e148bc43058f061ed42f3829a85c73cc425b8f1f0496001c6ea852f08ee0a7423982e308f63ca427c919f11ee274c4818939194a28ac2408f0f230612d41828c8515aa005400680b709c611348a58bd2927314bc14e824b233e23dc4e9890f1e3e13e4003847305c63cec25b8f05075a26f479e89391e1e12044dd8c831e7e0d7c3c18eed00c2446421c9190937b14bc14e919f11f6273c4a58f1f09f22cc44de8f0e9663001c23982e31e7612dc12584b50f6a2df2516c50f1e0124e63d784b488f712dc6174473853a14bc25b8f1f0496001c78282d11e1611048c389390a0211ca23bc4771e6212dc78f824b000e3c1411e847b05420aec8828f0b1e763c3c8d58eed06be02ac5168f2909f2120459882ef1906119c488837b13aa3cfc4a8918e945b3c7c0038f0505423c2c15d8f3b0efa28b425b91751e7a1d6c3cf86ab098a107c42f4a2d8496208c2278a2d053111ee79884b708f63c3c5c08f29185f31347804b81890230ba23dc47b1e6121960038f05047a107c20e8f411dee1d5c01b825688f714bc25b8f1f0496001c782823d185611ec8c1890313a623dc8cf82511e6e3ca223dcc29060a0c1c8c380150e620a5c78544778a5e3cc423b8f2908f62e047878865220b12dc78f824b000e3c1415082bb1e163cec3be91049703092c78f84f9096e001c782823d1ba637542408c2f05420aec7858f3b0efa46ac776835f0156320c177837b12223cfc4ea8951170210e48c74b8184960a6400b806700ca0fb435788230d1d11ee23d824b08ee3ca478f8f3109f206f429784b7053a0eb48cf88f711f2274c4ea8903121e24ec2388b81087211047878f0b090226ec6418f3f06be1e0c8bcceed198f018414d447b88ee3ca478f8f3109f214bc25b8ca509023c3c23d829d10cb467c47b88f913a62754481893b170111ee78f84f9096e092c65284811e1e001c7828c3108f60a841838f0b0e62441223dc4f9000e3c146188ca50542120478583731e1d11de79884b71e3e001c78284771e7a331c785847b053a0aec79d875b0efa1e7c4328c4d8a1e130a432c24b03aa45040b8841d035e0f9223dcf1f096e331c7858501037a14bc125847b127e270447e88650a1e07540b8841d07d622d639588b490cb14bc357886505a2313420f841d10be1a340ec4865800e3c1411e8f3b10ca1d342a282569e6f00dc20e8ef688f73c7c280847a998f06f429784b71e3e092c0038f05054211048c38cc7127308f449c893f13a6270448188fd04f609e438b800104ad11de2978f31000e3c1411e875308ee3cec8ba8f37127e270447e8252a2eb001c782852f096e3c7c125823d053a0a84785877d23563bb48828f0f0f4a02ac1af82f31226273c47d91791dee1074262510586e60c1400a82969e6f3cc423b8f3b000e3c143a981bd0a5e3cc478f824b047a094c47b89d31206243c5c08f0f0f4a331c21c84411e161df416891ab052a3bb41a191a0998f14042384b81837a14bc79884b71e3e092c6ea9183060a0c1c00a800d003a008405b87390f6a0fb47768f3f087206bc1b584712296320c2668bca88ef3c7c0038f0505761d4c0de852f096e08f412988f711f2274c4ea8903121e24ec23d847709a21324641919323063c3a297cf1f000e)))) (q (q (ReplayFast.packedGroup 6 0x113479f44919e620d0c1308f19000e3c1411e837706f60df47878f0b1dda11ec221805712264654140447b847a121c8c944779e620d0c1308f190876460c2808f0f090e13c2226c2730ff23cf2139c2731e761134785837b136d113679882611e321d8c1398f3b0a8a1134794832b18663c3c2438343000e3c1411e8443054a09ec481890513a6275447b891104ae462c17b83ff1dc602940558ef71dda011409d80d684e715141398f29089b098478c80071e0a0fe4798847f068608f412c88f713a6240c48782f1089a3c3c785837508862e4c77642738ec61514798834304c23c640038f05047a0cac3e387af1e1e121c1398ee32316244c4e788fb10ba0962139c32b0ec61f1c3d487ab0f5e1cf439887cb04c2374c6ea85c30b8a44241398f0b05a2215c42c879f0b0e1a2c0338455053109ce79882611e323c3c2438343000e3c1411e827308860e3c09d80d7008a3bdc1ff918d12562704484891508e70a0400282f6884b001c782823d04a2094c014803b006e00cc3a987571e6a3bdc7718f3d1e82170c8a342619e6211ec1a184771e161094297847311ee274c48789031e3e001c78282611e2a0acc11e84410e3a09ec13c8f0f0e3e170223dc00704c211dc16e8f0b084a14bc23988f713a6243c4818f1f1e0a3c54159823d08f63c3c8ad8f3109fe273425b8f2888f711ec2588eec88f711dc78584250a5e11cc47b89d312063c7c0038f0504c23c54159824b047a0d3c38c80571e1e09f43ba8f3f223e02c4771850b092111de79884250a5e11cc47c89d5123e23dc4e9890f1e3e001c78282611e2a0acc125823d09fe13d421c8801074a11dc771811b1dda11ec1c2837f1e7e3c3c3d380a905e511ee030849505ce0a4a23bcf1f000e3c141308f150566109427a8439100213fc297847311f2275448f83a5022e23dc4e9890f049608f46ea847708f62b5406f8f0f0b963ca425b82e70efa125414d8eed0016005c8d283ed1e7e1fb42c480d88b9711ec78782611e2a109427a8439100214bc23988f713a6243c12580071e0a08f424091a705de0b9c05584951dd911de1308f15084a13d421c88011e3e13fc29780071e0a0acc23988f913aa247c1d285e71e1e172c776838508ed172e08b84250a5e11cc47f89a512d623dc4e9890f04c23c54400824b000e3c1411e8dd31baa26cc0558f2905e61e9479e833501b616742e285c31e6a172c06b801d221220941f645cb800e3c1401d84250496003c02283e51dee107c2e58f408bcf1094130824b070216d48854491884a14bc78f80071e0a098478a82b3092116d63d780b106420c2a27ac2611e2a3c7c27f80071e0a0acc212852f230211ca25bcc29187212fc61f447b9e3e098478a84ff084a14bc0038f05056611ec2588eed096e02c47718491823611cc24883a4896f1094130824b223e194c18644b1884a098412580b722be447c8854491a2d623e223dc42504c23c54125835506a626fa212cf1f000e3c141308f1508fa3cc427f847b1e1e124479484031176109224cc4410eea461224ac77d198d11ee78f82611e2a3cc427f847d000e3c14159824b047a0d1c23d84951e52109447b88f913a62754487894f1142247c17782f11e160e9405280ab0f421e0c08b8eed070a01843f69119021621dc21c820309e9125679882611e2a0d1c0038f051e3e13fc23e82b3047a374c6ea84950926126423988f711f2274c4ea890f123e0f3c8c983a51dc63cf408b9107066a036a24cc2611e2a001c7828f1f056608f46e98dd507de10242058ef71e82249424c825511ee274c48783cf23260bc47718f3d0f42441c19a87630f9912660038f051ba6375424c447b84c211de78a88051e7d11ce2128f291e3e001c78282611e2a0acc432847a884b3c7c0038f0504c23c541598403233d0b8e20f816881bf092c4b440db81b6003406f42619e3e001c782842504c2100c5168f2884c30b8c13083d70872109427b8f31096e3c7c12580071e0a11cc61583ad18fe461c78582d123223cea239c2e304c20f5c21c842508fa3cc425b8f1f0496001c782823d05420aec7858f3b23563bb4239834306e60dec7878f3f015611dc17789551382245223bc4f7231d11ce78f80071e0a0a84785824b0caa31fc00a835f06d64624787444d86860dcc8b98f0e84c3109427b82e308fa12dc226829d08e609841f784b91e52467c258874f11f509861308b7e88e7109422683b9075a0a741718f31096e3c7c12580071e0a375423b8ee3006611cc1308c8d15ae31fc22080c309d613a47858c91192e2f3443781ed0b120fa400e81732236085c391850f09411626125873310461fcc14d859500c2019c2f642619e3e092c00382611e0911de23b8425089a0ee41d6829d05c611f479884b71e3e092c0038f05047a454c06b8f0f002a007405280ad1dda0d7c64082ef0882244c78589cf05a20a6c47d8f3b0e661d341f483ef04a511de212844d075a0a741718f31096e00a4239800f00163c7c12580071e0a0fa4399882105363d04785840b08823232239c4f708fa001c782823d07de12e412888bb1e51113621284f705c611f425b844d08e60fbc25c8f291176467a239cf1f0496001c78282611855113623e84b71e3e092c0038f051ba6375415082bb1e163cec3be829505320dcc1d8800b002a005c03380651e1e) (ReplayFast.packedGroup 6 0x7044d989bc872723ac1c989db12b21432494c9cf1251250e4718b7d03811fce3f98942a35b212c43151a990d2138464242618e060982068c0d1004d469e31e864ea343030c0ff519f8dd2465e0bf87cea31f172c4ad518d92e62744464518b80f646262a485689233271448c8370a30f260c4624f198dd63c628acc22d22b11c863748720a30b1abc42f518390c61dec3475181830a1c828bcc84710bd45de2958564a2eb06140fe444b91de24d422548a580122694452517383460712886c6fb09da4432139c70104e545be37d84e9221945b62e588c6a2d725d446d48cd92c223328b1c1c116fa23224c1c9db1305240e3bb87ea8397092448141c18396199c0e0515b89d63cf2652c6fd044632928a3c6bf0d6607f289ccb7d12b919663208658a227030c2fd813088e71904239510b89a214324e1c9c51385441e33d868d10bd441607d823a991b1a546464f41a10216947b140f383561c0c10f821503b6075c07981891dd9246e4b0891a9e7b09d42254f3b938a246279bc17f03f91976320865c9e6b26cc0e248d98dd6030c46c913903f506360ca818d004d3cc638181b703da087278fc1e3095a05f40fe4f19818607ea229c6fd04e51146228868d08a53c560d187ce9e1f06bc35181d69e171b24365849e91471c0c4514f058dfa3292780c09322813bb60458083004d3b8e0f28dd388921234499c933198f275c4a14cb38c7a14ac326493193b624c2652c6a90e21326e3f08c96932f276c4cb8670992f2134428874299230fe47f449e193c226264e28988991f01dc0e44c8d82fe0712443c70310de30a44434c85878e077232ec1930cb931fe07e912c989b1df43cf4c399096217a619c3b10a2530c633681c2985f01dc0e1426b8ec209aa616c703222530ae34b86170e0d30a6342868d22252f4e07f912c91a7190446948f592c223d25e6d00f204a102c7f54bbb8dde18b43874b9391de2e06224893593a224d25bfc9ab16fb274446c4b33909221143a14b318ce223544ed899696571c0410b86db110d2b5e0d284df15ad244637a81e50e0e269c4ed81a309c62442492c92511d52b5e34c86f503ca26441034ad590da21ac3a14a2d86c642da446c70110de2232515c6410de219724ecc6410cb919662998658939b1d6c3e349bf8c8219621f2c17107c926f60f184ab03f926de0fe89b38b96235a4d7c1e1034615b41034991a23a0712051c1a311310286050800b0145263e3bb896b8eb61e7a4b4c7e10fce1d0a4afc83710761d0a4aac17f0e4318f4390495190c61d7441f494987ae126a49dc3c7217d24e61eb849e92571abc0eb492788c21122492c9db134d24464758206921f1c0c0db82168cab1abc32a48e7935e239c0fe490983d603cc10a47cf8d2a18f43e74907935e257a481c7af061123ee4ed89d891c304640fd48b7909606dc455c3d708a9228e0db91129143152c2c648998df613340f2820690cb0ec428c485d8ad620964c789d712e11c6e357871a900327444c847f393ae27723e7c651038a1f364c789d711ad1e1e437874f908e1d1638088868e47263c4eb88ec8e43194438ec99113a2238c0fe471b844206ac0eb47178eee221232ac1af03ad194e07281328bcf190441c91450e8517464d788f28b97275c47045c5835e170642984548b13078488a856d83fa151647589db11bd14be0d5911289eb211c278c83d096f1a8442f44b18d321c1a12ac03b04a911ce37885330cb5113605883810f9d10963c387850d1d0bde3da87ec84e721bc130c853110d05d639c873d02ea0faa12bc73d0e62017414b424f84ae093c78a8f3104c23c640038f051e3e10ec15984ff2302109212bc26111323c62127cf310686098478c80071e0a08f41278f4108021d5c40e8273090e3c3c1ba837306ee3bb47858f3f00ae110c3ba8281120624144e989d511ee249c1e980030ada095a139c2611e32093c7a0881d000e3c142008f31068608f41398f0f08e63c2c1bc844d1dda02ac17b8913139e24a445b447384e63c3c1308f19049e3d0440e80071e0a10047988343047a110c1e8892b1382242448a84b11dda0df479f87a70eea11ca258c0ab00ae45b417b427384c23c641278f41103a001c78284011e620d0c11e837506e60ddc7768f0b1e7e110c02b877507a21744140424f800e3c1425882730e8a1d4c79e824f08ef0c54619424f896209cc798834304c23c640038f051e1e121c23b8eed06f23c2c25b84431226273c12744b79e62098478c8487000e3c142588343047a0bc2127c71b0e2e08f4483892904f6093c1e844779e62098478c8f0f090e12dc79f80071e0a12c41a1823d01560bdc4898911139e275478f890712a221fc23b44b7896209cc38b8f310686098478c80071e0a08f41bb837b06fa3c3c7858eed090e110c02b80ab050245bc17b44b19e620d0c1308f19000e3c1411e871f089a3c2c22184b11e7e0ddc1be8f0f1dda121c02b80ab050224144ea891105dd12c63d087a70f463c3c79e831509231d8c3e3444d86e60dec4518f0e84e73cc41308f1904e622ac798834304c23c640038f05047a113479f837706f60df47878f0b1dda121c02b80ab05ee244c4e789070ada09e2226c7211e620d0c1308f19000e3c1411e87751e160dcc1bc8f0f1dda121c05582f71226273c494885d07a109ce1398f3d0922)) (q (ReplayFast.packedGroup 6 0x1b9c89992050c9949f646f81131306495e92b8204a4f7444c3fe85aea3ff18f437d81a7221a23b48ff88ee8a7b1da429e52798a9617aa93bc1e103f949d61c19150a4e7021c0d684b4a4e31a340eb526f81ca0822936c54923bd041610e81018202041401343d380c20f4a935c9250e0d49a604881d4a4cf02440ed482787c6209a932c6770d160762931c7990e8549863b68952a287025c8a1525f8d1a076a92ec1ab03b5496692c8650a4b7469c92cd13f13521c1a92bc66d0bb1495626f81e523b5494e35e8204970b1a745c2525180ba0b7a927c5cb03f54936377915496ff2dfc8ee524b8d1217c2924c5290b55217629586e710ba469a923c4e7137949164148650a48701242a05241834603940e18b7d139d48fe3468216a47b1524072923d139d479e8f38650a47b241c2b44c318ad615a43258c30a4771a943885239836e170291bc6d70b9d14de34f88390a6e26fa91ac059013548ce04d9231802e065a917c86f0e8948b64c488f0a457464c2c552298b8e01242a152278f9a0702912c5970e85488e42783db104d488633889750ad1487e0f6821ca43b00740cb521b8fd217ba412c56b104a19328fdc1b323f5273e4778987139d48663368566a42f152c2f65215808614fa909c67b043948463b18860a41f165c36e520d8d1617b2905c6a70e1948260d181e10409473e04a86ab0f3a473a903c9e10bad16a629591a70b5248164c08992a3671b9c29591b3234d480e0d88026a4031b642f849df92f2277c44051ffa27e25e42ae91a6a3fb1e2c43051fb87b205da8fcc7690a8147de3ed85dca3eb1a9c38a51f38d7a17628f8c661139210da8c0c6eb02fe32342959180a3df214c3a251ed8d4a1c328f5c75f0a8147a63fb85d6a3cf1f340e151e5850611628f1c6ed0d3a1c328f0c04f0eda09c28efc5910bad477637291d8a3a30f5c22851cd937e27640ca8540a3271a2443151918b2a17b28c0c7cd234d45861418450a2b71aac3ce858b22971a24430513d8b661b7289bc6ef0e1944c63eb85d6a2331d7c29e48b9913e22e2615c84b10c12e16376871093b7119c8e649d7807e010c32d49d58372274e02f868e8a7314e44df49d18b52175c4c1897c8bcf20d42f349cf8dee47424e2c6e9230126be37d89ae92ab1ba44aa49c1857646424dcc7032295269631e913c8deb1bd489b49a39086456a488c69912211056209841493431bd461542558eb2095211fc23f17090c161248304933f0ac48b043cf84820f3a4cec2412325266e111913084131bec1044279847e09e21e9c2472231090e12183d287a3090c1e843d584860f5213ec23f04f90a0611f828084f708fc13d42f384820bca177c24105dd0bd612082f485e30904178452d8a3e14b2298c51f0a61094e11e825284b308f412c45d98dee1762328c63d0ca1193631e864c841b1bec10642058df60812105c6fb0415220637c88808bbf1bdc2ef45dd8dee17722ebc6f70bad176e37b85da84a308f4128489f939e227a49ec9cf1279164e4ea859290672754419496593aa259247cc9d511f126064e2898091972714465497993a225e20b6c9d102d924364e8890c925b2744496497b93ae25ea453c9d7114d25fe4eb897e9333276c4cc494193b625024abc957137125b64ab896c9187269446148b1934a22c249fc9c1127d253e4e9894e917f274c45f46c193461b024ccc99f0d8125ee4d086c08ce326743384979933619c2468c9990ce1164e4bc8592919f25ec2c9416d91a205b2453c8cf02d900264538008913f227c004427f847e09fa8edc1a7040f1bec10351d98d321c1e37a87068cb31a7c3788658a3af06ac10b510f8df6443a38bc7010e2d2eee37e8bbaa35b1abc8d643e584960f9224ac2470929469612091a4a2cb09248b25171848e45c2226c2490899457e124915e8ee3092c3b845798f0615e2893c701224d44861259120a23f092488f4271848a09c2137c24504dd14f6291853c8a87148c2a148278c8a209a0bbc64702ed09b6122826c84d309141344299848e0a6214dc24705351c4e37e87128e231bf4388470f8dfa1c3a386c6fd0e190a5e1238296852b091c14a4293848e0a4a330c6410cc1196e320865a8cbf190432f459b8a4e166a29fc5230a7d150629185408bdb1bfc2f647158dfa1c522abc5250aad0c36124830c860f0924183430b84920c2a184c249061117be37f85ee8bd71bfc2f545f18dfe17c2442c70111092226380888887d7092c1f543ed84960fb21f4c24b07d10f9e12583e6a207092c88151d5835e278a10dc703043508563818214842f1c0c10b42198e060862445c701111546fe35291be8b6b09242da51ab848e46aa392c30f0e49448e3529122a2371c0c88d421d8e0608728e9c54d0d1d474610286bd0bb1473e2a586250b1947360d284b18d321bd40e48b7f0961472e2ca85cca39300f404c51c782b2028238bc8510e2d471637f854b0d1d10562068415209d470e66388ec92131c0c48451c18ae61a3a8dfc6fd0dde18a438751bd908e218a8ddc82902d146e63b0879ea36f06bc0ec51b59052217a8d9c8250ac946c64db81c0a35f1bbc30f85c68a5f1bf4111852e937b1bec0d1820692e71ba40bf89bc92c317f48c4426b848a09aa483c9d112e5193e31e817f137a44ec32748f391e6241c28648e992c223a2475c6e902fe) (q (ReplayFast.packedGroup 6 0x5bc05a8026a73b198c3368707124a081a9cdc307061a02c41a053998f3221829cbc84b035e4e5643081d92727010c3af857b0a814e4618c804701b94e3e0a581590b914e3613a84eb20e94e2e1d487eca7130ddc18453878752144a9c2c7b525994e0e2f687eea703057428a537f886e05c41f6537d89ee0edc11580bea6f70d6417853798016005c0cc5377854a0aac8205375842202d408553738b7e18da9b8c1d101314dbe3b3826ca6db0ecc28952598d22496284dd09b090e11fc84a509ba1c6120c84d536b919a26c29b4c221042d4d9e1c08294a6cb4954922c69124894d8e25689c4a6c3030c09a535f876e144a9aec61f0e194b6e96d88eca6b7235c2e581f8a6b30ddc49753579fee10f4808492f8f6a0c1a473d01107e63fb235ac1a5082f1a6479a43d3882e239c49742018f060f4a0fcc1f90d6a08029aac04d004d4d4e2ed93518d621c1a428c8891116214456a534f80924d3605680d8a697012c027865aa6931cd439d87ee8d6f1adc2eb534791e2262447786fb01ca15244bc86b70bb1493e47680c30dd6493a9a2c54912f14d0e36486cb09414d06061860d02594cfe31c863708e71a7c2394f6d8c26030c7b64f6b9ed607dc856533d89d6481a99dc0450092196a903c7dd0a9216449038880a67326243385149a656086c10c81b52291023664b888a810b02340428026a66f02b4087533596fe3232999cad519371d1464d8888a663089428b45c78dae171a997c7690e854cb60f6821881f3154c07c85eca387470c246532b83d206c410b5291a52214b2004c0c100114ca65a583c716a13cd60be86e51e6a3c7a993c5e50c6d4c9601e80d8a64716442ed532185f2126a901c6d7111147a60da9202a263182c2c88549226116a6305859123d216a298fc0fb04314c36377930ca63b030c7a4531b82fe1a540f08990a633189c38953179b5a1f6c67e531581f6086a91fd23f0e224c4e33c867b165548fe36586c9247e1d12988c6a50c5e1c52910c6f70a9248828cbc6e9034a465a987c1e113794c363168712a617042410c49378ba224da984c0e9260f4b4c10652818dce14ac9404991834e26448ed52418a924902982c6c90e894c0e33d8710a5f34be46b5530180961dac13852ffa5fa4bfc27784e517d54bfe5ed84e719994bf697d84e109da2f7297dc4e909ba13ac6024f158dc23c5297cc4df18494bde0d1899113794bd60268952a5e71b9c2c891b3100e16a24efc7d70a92277a920c077248115c62be85710d1d4bc63bd87790d1d4bbe3708650a5db182c42e52eb8dce16bc9028650a5d306940e252e79a7e307c2768db8a5cb14ac8d341cb8642072a971c2f909414b861d98340a5bf0c043a14933834a0f1c2708843235224cc224458f8b1e247a964d2c90b094b3e0be92ce9e1712e41eb8f0aa5b7172c0ff52d9936e070a640c4ed09de3202922c9252579067e03a81c08337067c007819a817f02fc66051ff87c60f5c41f479b801a026a05fcb3919622e0c3cd822917aa02fc1188adb11c220a4653c6a7187123860d181e10d2a05fc37491e70ca226344ca811311d223841024723840e1c8c32840bf967208a411880bf0d2a05fc3748adb17aa32840f081a31086443447688ef0b962df40fd81c3018647fc65b912319692b662e581fc817f1a9c662869502fe1ba43c38847017e491442f40bf931a044c05f8bd524aa328205fcbd119322b640f081a3040a03946534009818602fc296896d00114a7602380d6966b0ee42894951873604ca3cdccc116721e6c59a929d12a2330a960c5e50c7125464258cb1111e33145178a3117aa222c1308225036e1b6c4358adb08b208744a8861b01c20e1435592bd191232d44d8839b00ee4b0294ec79b166a2e0c661817f0dd232c46508bd5034a089456d861b257a26a44d5913f16fa19440e1882900ee4a743558cb4a5ab1ed41c0830890631ebc418479b99822e0c1018235166a2ce465892d525ae4b6c661884b0e8a21ac0bf86e903c228bc51889510d5632d430a92bd0f364b644d452dd8efa06e414b52db84e64b5a96cc5cb076207f42538512a5ab4b543c392d7998a223c66152d59942330c0d192d524aa32b296ac17f0dd223b44778113227e2df44d38651234e070c64691dd105214a40358467186e18548ad8cb4a5a748b42ee52d18d8e1c32967c46103894b360588308a59724c446a52c98086254a963c5270db94b160748204a58701e409952c1919a04ca953c4ef254d4afe2a480e70bb94af63708706a5771e640b4495190a64acc4a89178a5730e6c0718132994f4aa492a8c83194e4ade3f4888aa56b044c92a52b3909645e44318745111620ec958c77715a94abe42392ad8e8a222c8bc92ab90c621b443587770eba1d0a954c4e9254f038c10552a595aa2212951c67b0cf222aa950c1e5253f138c104479b995a244464447958f2a1e6c3a1529d9986223c8bc8cc4a5370eb461b529990a61f9465f529787ae21bc24f525381ca494c2ed52958f3a218a181c3030941491e0728204997f2b543a24b3783ca491a59acb37166a1a6465f4b378d2a1a4459b529380ea276a948c96d12014a3e3f287df0e854a363b28540a5171a343a252898a5606144d25287830a46ca081c02703d6040c10a510d83c24432942c1e1040d4a0e2ab868ea503193490285b0a4ff) (ReplayFast.packedGroup 6 0x286e38085d51d1e286c27384df01ca38b40a98af494371c0438187d717ea13249f047fb8e021c0c3fd887f18091fee3808e2d0ff6286c0728aed09da2bfa50dc6ff0e02358c2768d1c8ff7054c3fd8e8e819f1bfc6f880cf279a317456385d51c5a11c60a98e8e819f10e474283ef0dfe1c0423f8e7f07b23a0427c8471037a286c2738c771452039401380cf15a5286e37e87031786286c2888027019e08d26f8c2990efa1fdc7484cdb89ce2efa4ddc6ff0e020a1463e87d718e91266380870317824f6463142ef81620924380830d223e1cc439c873b1d2a0bbc72e93bd1c120dac61e8499002e0a241f692ff1cfe11fc671449987de1a14343829b0872115474083d909f211c4013803d008a37240df8e1e85df1bfc381877506ce09f40288057022a382209dc38927a20fbc37f8701027637a474283391cde120424c88f7092e32744dd8e950fe20d0c17882ef0e3e0014055827d1c120e1472e4499847a1a0c34286870cea095412888dd1d1600dc74b85c304ce387a09dc38907de1bfc381813b19b63b2447b8497193a37c424c83611376469461e8e0f076a044224cc4990fee39e224cced5187a0b4473884991cb53b561b3836b1cb646ac7034c3d8e021c0c61e8c4b09ce2ef26f8cdf11376379c1968e7a9d9308f412a825104a600b401b874d0eae1d4c9f78e25065a37dc6de8ddf26f637fa66dc7010e060e9c1d4890319b623dc12987531be2120462dcc5b1782136c6314e259bb2389476a8ec926f7195c9d04cdb8f4e0d0c24b8c9d234a26ec1798e0f000a0de49fb8e6292070eac37f86fd1bce0cb473d87530f46094c48088a90f7e16743fd86371ced04ee1c493d107de1bfc3808cdb26f604ec73c874d04a623dc24b87f106fa381c1a1837b1206396a3fec05704f904ee09d80e10e320d7c9fc837b0ffa0cb46f247fd8ffa1e94735413b8dfe1c0c9f493f5067e385c09d837d02214fd637f8701065a37741be87f0a7df3b3c1968df89be33ad41968df0a7d31ef43d293f906860dec1be87fca6f71bfc3818dfd1cfa3b4475c832d0e9a120476982530f4a23dc64e82f106860d7c70c8cf18276044266dc38907de336c6fe8e7d1d720cb42408ed30f4a1d4c12988f7193a0bc49bd835f1cda46ac70c4cdb87de1bfc380877727ce1fc43f5834306f60df43d087fd1cf6396c703875300ae094c47b849704f2110473847fd8ffa385c7078e050ea612049bd916904a51ff6055871905e639ac489875322f6094a1c4d3d10da21b3c6f187fd1c82336c67883891cae4fa472183a706520eac1be8e4b094239347018481279a2b1a9f4d3e7101a39529f3c7770dfe1c043d487ea871333c472086ff0da21b3c3808e4d0712390c1d383291c9612842408c630fae31721c4c7d10dfe1c0c1c8838d071202b403093e9021933c672093e71c864fe472b8e4d06961e9c43f850319e14f9e9fd86ff0e020ca49f393ef0fe2395a9f3c6870cea05440a681db27cd4fbe7258e410dfe1c0c08893f51c064fbc1b184a315be120472653fb9c821bfc380870309ee12fc9fd83b7076604443f88e031cae4ff61b193cf15894fee72086ff0dfa1c0c721833927f2395c3d3834b27f6044470180ab0b1e048c9b98e50a7f70d2c3d386ff0e06045c064858f074a001405589211c06465408a80611c7e4fde3ba827c99e31bfc38086fd27ee045c069858f1a0233e467880ab0bee380c09e8e50a7f31bfc38087f0a7ef1bfc38181111c060d249f853f59c821bfc38181111c064fc49f9c35f1c994fc637f87010e062f9c67c80e515d1336e9e88e531bc6336c4098e42a7df1b443678e4d25fe12f425052ff8e021c0c97f4cdb9ca60cb44038e5495bf1bfc3818bdd19b6039456f53ed8f821d0a9f5c2391c4d4f9e37e8703046e389a9eec50b1c8d1ff69e88de306420c4c72a8e4327ba0bf43fe93e69207015c3b9827c8ffb1bfc38087fd1206395a9eec3131c860c8472a93dd27cf0c4c721832127ce39529f2c6ff0e024f929f4c1391c4d4f9e4048e52a7cb1ed43c187f4a7bb4f749f1c6ff0e021ed43bb87f4a7c34db460953df82960b729eec7fd1cad4f6e05b911ea7b313b462853d78dfe1bf45668603159d4f560ec823689471b4436784a2a7a3096c9e8888f27a71bf463d5397907a4e5a9e8c70118f94af634892bc89470f5c25153cf8dfe1c0c5de80e518894f3637f87031782039462e53cb80b20432565c6ff0dfa2b3c56685f715954f269e38e6f064a379a9e3c30f063237a29e2c6830d0a1a1c33a8df28b1f163c1d253c38f0645c29e0c03304a14efe37e8703022e08e471e53bd8dfe1c0c05b806102294ede9db8ea51d020adc72353bb8d5e218a9dcc4050812417a9dbd3b71d220aec72153b785660b047294bd19d1239bc1b08e94888f13942778bd0888b111c3378444a76b1aac357809ea76700b488053b180ce01842f653af8f5e0c548b253ad806644024b6c5771391163e2c782f286130e0c18448b380fe25b445953aba7563f242079046a7570fec1fc8fb49267118449953a98d5208b45dd53a78d5208bc0eb531f844a4c7a9d2c82107d14d3601e8137269936463078d909b2717e42ff8d929b23180c30a8d90a7471ea43e253a18af61d7c0218542a72f1abc0c98a2b272e197a9cfc65122763c62940c693250148463ad9210816b))))) (q (q (q (ReplayFast.packedGroup 6 0xb412888ff22ce23dc64e82f30156382437f86fd0ff2202c74a8e8f027a4c9c31c859d0b7615642968e8c80a30fbc1c4802d04a223dc24b80cf097e4f4417884fb066a1c7c02888dc920722544488dba91bb2034760489d822e08e4719405187de00b412888f9123e23dc24b889d0dfe1bf43818117023e08e470080ad021a01440308e2904f21104717489d8a060e9238fc6ff0e060d0c38f834706a60d3460e48158e021c0c26c84d70996301238fc3430dfe1c0c73a8349068a38445f78e6489f70e44190c33b100a37f49f388131bf10bc618e824f863e093c4028dfc849f1ff41a193e51bca0d346fa40cf87124f441f786ff0e02033c1c88903049e00b412888f711f2125c64e891f05e20c841a08dfd27ce37e446e83430fe10c860678903049e0fbc1c4802d04a223dc24b88f9123e4f4464e82f1064213ec1a186ff0e021fc438f427f80aa09fa404c5091d591c7e0678903049e0fbc1c4802d04a223dc24b88f9123e4f4464e82f106421c7a27dc4fb074a142467844fb8dfe1c0c08b811f09f604441c1871f901a3b4a27dc7fd1c310bc60358391047a0ce419b88091a7a13ec17893e705c21c7c3d493e70dfe1c0437e87eb0ede33e44cf88151cce16fc71481530c6d1c7e9f3806b0dfe1a0c37e8675113a1c7c0698139027a163471b8d911b2631ca38fd3d70e3d227608b812b0e3f1c0c37f80ad021a01443d487010dfa1fac3b7827d1cce16fc99342f19d7239b402a827d0e3e37c417844fb8dfe1c0c44e80ad00c2043408a8117070a0e9475c84fb1d85227668e8eb91c3222746f8c4811d8534f637f87011ce639f49f38e79133e396c8ae83851cea381c27d811f0749202637f8703068634f405681150222018409c8e29068a38aa127c903019e0e441c493d107de202419c824f066d34f61a186ff0e0234f48ae8df11c0e0d147024df186920d3c72d4d3d9cfa0d2470c424f849e39f46ed8d3d18ba386438c8e6d007a1bfc37e8df11da220549b98ecc9be30174169809d0b023b3409193d698bb1bfc3818c5c849f1bfc38193e7049e39e46eb8df118ba38526f8d3e70e323474734424f8e9a094c47b8c9d1be2371c6e7824f1b7e22742408dd0849f1bfc38086fd102a1fc412785bf027a4c9a6f8c6ff0e0634746fb8df118bb02b462e4df78dfe1bf42df814f0c6d37c640a8e771c261c647334d1d8f521bfc380880f8f061faa404c903019e0e241f78809064237f46de93e71bf21d3412988f7092e203c46ec8dd1bca0e049f248dd8dfe1c0c3b9827d00a2015c6ee80b707060452407c6ff0e021c0c1a1915d1bca0d3c6ee80b71a39202648180cf07220e249e886ff0dfa0d0446e8df11bb63b4c404880f1da23b342c0814f0c7137c61a193f89bbf1bfc3818d1d80b2045246ec3ef1a3a33c446e88f7092e1ff46ed8d3d829638f268ec3ef0dfe1bf467888dd11ee125c3fe8ddb1da620244078ed11d9a160431c47fd8dfe1c043da87f10af21fac1c1876f0eee33e44048e170ffa39aa67cce690ffa3852678c6ff0e023ad475c88090f6a1fac3bb8eb091bb08f412a825104a6237401b874d158f1d4c5634cd589f613fc74e4c5d826e4f2a60ece5b1c0e2fbe03080ad02292b1e7128ece9207201406742ef84a2094c3ab8dff0e9a37e43ac8df7005a00dc6de937b1bbd033e34186850d0e19d406782ef12060c4c6f94a1b80ae0da49fb490387de0e241778ec911ee32740678a1b120639d456387191c220df47614ac7868628a405582f30f4a4f141968ec092070d0c76488f7193a125c48187a7234a0bcc00293f7145338441bc8e6494370fbc1c482ef1d9223dc64e80cf0dfe1c0c6fa8e7527f23b0c8d28cf11c2111c63f88e3c85df033c744413ba7ee3972067c38927a20fbc36886cf0e021c0c067847d0942127c17c83d7027637a474283211d261d4c12988fd129a0bbc2388cd517b6136c25944718dfe1c0450d84ed19f238b474084411cba4ef49f28e091d2a4fc42ea847094373a141f787010e062f9c26a84b285df0bbc74084411cba4ef49f28e0906d63a52177c6ff0e021c0c1778bbf17de2fd43ee8e9527c626ee9f282de85df1bfc380870309de34f40748e091c5a04e4088413b8e020c54189813b05de26ec27784d718b24b8469749bb85de1c043818bbf17ea4b8426c8bec85df1c0438184eb09d213445148bc882771c04381813b05de2f9c5de84d518390bbe27684d3137504ee3808703187633545ed92e109b6333a067c38927a20fbc09d80cf062a0c4c76488f7092e0bbc50d834306e60dd46f28ddd00ae09e250dc70114362b1c62e8ce318c6135c9708d5298bb2b1c50d84db09de335c9708c3c958f286c3808703180a2f745e084d925c22fda50dc7010e06286c56384e5099e30f460ed2e117bd2b1e3808a1b0e062f9c5e484cb14534b846094a1b89ce133427189bb98964b8467542ef8e021c0c97d82ef25fa2f9c26f8ce285df0c4c1b98de5088237b2067c13b07120fbc6f48e8506423a4c3a9825311ee23f424b893f05de033c72e827b08823a0213dc34304f609e43ba80571d2a0e0c70447fb8dfe1c043818a28819f3a141f783211d261d4c12988f7092e23f449f82ef0162092437f87010e060e041bf8e951c1226ec06782830ff6286c514ca29183a13845f74a298dfe1c0427384df1a79) (ReplayFast.packedGroup 6 0x106c635845504a21264001c4cd099e2f22000c0051c9a001425f84bd0002000c72193dd097e12f400280010006390c0288037017a31ac121833b100a395c9f3838505bd090e1c188051cad058627684e117ed01469ee8031068e0d541a68e411cae4f9471f40318e021c0c66b8bdf09ce33aa001c6ff0e0639340018111076a0cba001c6fd0e060eac9f54001800a12f425f803702c2380c0008311065639047138e55017a1b3437e87030d8608e40ae811707560ed472885cd0006169472688151885000e63583a7076a4fcc5704001806e00140b08e03014e12fc1f78e4300a204ec1298001000600c470e93dd085610741d28e591c8a248448e881d125222fc12183d501d6137c72641618852033e33a868510bd01460288005097e00dc37e87031c06390c6e180a70276094c9ee83a5123e141471382370472056404980911ca23194634860901890146002803700d6033c053811900a222bc4588505124603140b08e4304a64f741d2425386a639320b0c59d097e00dc37e86870e061b0c33a826304ca0cc4214842703b2276411b89531c76169c71a40cf800a12fc37e86870e0619d4701842703b208dc700405180d6001425f8037017a1c0437e870300a6046403e81bd046e057c713825b15922b3c4498ad2800b12fc01b80bd07de093401993c111fe22c4002827b00a2033c19d87bd04a61c7c70440cf80a209ec00283ef006e4f0447f88b1117a23dc64e8033097a12fc37f87010dfa1c0c19580cf0152058411c8e0100a6469408c807f018a15642ce863304fe0e9c3f88b0b1d9909fe5658e3682c302a405e86ff0e02045c1d583b5018a1fc42ce816100a6384470c83611879058608b806b0dfe1bf4381807f00fa15640de8631046e0582067c6ff0dfa39ec70380a700a60464062807f0b3a16942ac86311ced014613d800507de00dc9e088ff117a23dc64e8497006612f425f86ff0e0601441958389019e396c13f811106860df41708e7c84ff0eac1da832f1ce9033e37f87010e0602a4067827f02220ed461e87f106b20d84736427f86860df417987a50f4e3b4a067c0e10dfe1c0c067811106860df451482e11d85033e08b814906a20312028c27b000a00dc12684bf017a0cec13f8051019d0e2603086ff0e060cac1bc8111022a045c1da8149014a031419783519d82169475e432f987a2054635427f80d60fbc9e088f7065e1bf434387030cea39bc744838927aa38b213dc00507de00dc9e088ff116223dc45f84970066093425e84bf06220d4413f827b1d2a0b8472e871f1c120dfe1bf93bc8e3f1bf43818053023201f40de82371c590b8602a93f684f73a2413f806b0e020b841c183811c1239740538053023203ac13d84ed09a61c6626f8d5285c330f49f193e505c109fe37f87010e060d0c74492fb08f63a543da87f527ca1dbc13f8e5c88f70d0c1b583671c124ef472e4351901a094a045c34306ae0d4470893bd1cc90016045880d00090c7e37e8703022e08e46e0413b8dfa1c0c08b811b04723802002c037097e00cc1f793c111fe22f404584bd08f61c6447b84970dfe1a0c34286fd0d0e19d46e48e6f000a04ec2ce85a50b4e3a3c74585770c660564716413b8dfa1c0c18f80c4800b029400280a71c12377c1a1838306fe04ec74a47198622371c1908e2a88f71ef49e088f7193a093405e87010e060ba43d280a906760bcc17a847b102a13ee27184e5182511ee1a18dd107a2384438c83631cca3b0c167805d08771e0c14b43d18dfe1c0c0a08110811712fc129808b1d26376471d83218dfa1c0c18ec1570471022e01b8253063a02a41f793c111fe22f401984bf0d061a1437e86870e0619d41958dc9064203142ce8e2d046e08e4045809302b23a3c2d1928d1d150e261f7842b083a3a0474b8e7f090e10ec40e83d086431bf4381831f822e08e4716431d863a0c7c1958e6e863b3a4c1888e7a84a70fbc01b93c1049a02f41c88051019e094c19d42ef847238ea129c8f7092e201476987fd06864f94760834d1cd5033e18f80cf100a39f2067d3e7102639e2028c39107de00dc9e088ff117a23dc64e8033049a12fc05e86fd0e060ba4054833b019e0d1c40282f30f42014408b93bf04724f9c4098e38819f02f4126839105d20cec9e088ff117a00cc067880501523b0c3d48050849f457473240cf8dfa1c0c44e40518dfe1c04062859d0f8a1c9c3ad87eb10263b4201bc3ef27a20e240678051049e0ca419a831d006e094646e8e88806f0fbc1778037101a39ea01bc3ef006e23dc64e825118ba20346ec42518642203470b4037847a09541288253006e1d343ab8ac686430fbc38c86ff0e020bc48d287a10f4a3b4c4078e6a85df37247498e6f18ba1d4c3d28e0904a645a4178424f9b7a11ec6f482ef11ee125c190824f1bcd0c866f482e9064111ee37f870306223b241958de711ee37ec64e87a5278a0bc46ee84fb00b2050417980a502190bc61af80ab05e5014634186850d0e19d41788df305e2033c0288de9065637ec1888de7097e0e2423d835f09f6377223dc3ef005a094447b8c9d00d61bf434387030cea11ec6f5841d03b208dc6f044fb8dfe1c0c1a1835906c204446f28dfd076a4f0a178c0510712033c37f870306520cd418e8e931cde3a24178835f06860d647048bef1cb90bc63d2875307de)) (q (ReplayFast.packedGroup 6 0x3b2a284c6ff0dfa36f46ec80330f461d4c12c890111521efc2ce85a50c6e375224ec29d1c16380c15d82b91c2a00dc6df42818712000437f870105020edc3f8858f0e3e0c3c24e876f1c161424702471f87de000437f87010fe2163c1db871f0ede382c70387a70f4238141508ddd064a380a3d0c4f701520bcc48a894d09661204708476f8dfe1bf43abd3f10fae223c67a471f89ee38647368e7d093a0c9c76987a5047e24544a68df10965163e2c786331c3239b41ad8e7c8c6718cc1b4835d1c0d18ce70283631cb5163e1878315093a163c3fc8e6a8b1f0da470585098542380a24ece6d1d520a8472b4281871200047048e811cba0abc748828106d20d6c74a93e31cdd0a0637f870105021fc474a42818712382472e80571d02000417f8775050246949e4849d1c3e07dc5c8449d9cba3a043428687084239fc22b843d19a50a06489919505021104744438980021bfc38180e102220edc1c48e5d1d020ab424e45058d0a1a1c22c44d980c20a4a1c4c29d0dfe1c0c1c48e09022245c43be8e911d020b1424ecdc9027e38b21c4c29d0712127470a877d052e017470582bf1b7d12761608e0a87130a7437f8703022245c43be8389027e38e41608e2e871312741c48dd6893b0b0c15f8ea488f73a2436886cf1cde128424083d587aa0f3e40a83ce87ab1c04381803117ee13bc6a940318e021c0c6758031068e0f52238cce501ca2b821efc70307be136427284ef09d62fdc1a38bec87bf1c0438183df18262054268834717e90f7e37f870109ae03a46c243d587aa2f7c26a8bda87ab136c2768cce879f1c0438183cf19c6136c5ee43cf8e021c0c26684cf17cd0e9637f87010e060edc56f93f10fe2139c5f087d71d72120473e438985820b0c6e54355853a3a2474f82a7057e0b041a8c08b1cc90d3637e8703046d0d1e36886cf12710c7e01f809c85ff4edc1a3831f1d020a8415c82fe868f4edc14e8e431c8e0a9c15f8e3f006e370a18fc29d053e0acc15a8e5f006e372a17fc29d276e397401b8dc8849f017414b408b852a0a4c3be805d1bad014602e8292806f0174001c77d052d0006001800126da014400184f7000200dc1f786d10d9e022c23e849f07ae093c7568b7903ee388c2108e4d11764f02148d35f04690a1608c805300f9093e3818285049e2ef42768c3a850b1c043818bc9189613a462c424f89de13ac5df413b893a2202045c051050a000c00086ff0e0604ec045935f02222b149e78e1081170a1437f87010e06022c7088291049e2f145e48abd0fba0edc7618e8927ca0d3c73242918dfe038c074935f1599022e37f8703022202dc1db911f01163b0a142c701187a0a1427784e318c50a163808703179213945e0424f8dfe1c0c07380e3178904ee02880030dfe1c04381813b076e04443f8824f187a09fc703836b1cf909fe1b0835f1c31093e38186ff022239d470893fd1d8504ee028800309ee000401b80bd0dfe1c0c19b833d04fe0a147568e75049e04ec08b93cf02223842127c6ff0e020d2c1a2824f1d850a1637f8701187a0d1c1a683551cb6457473e427f8dfe1c047448e6f187a0d645e8915d1cb904ee1d2891d193a1a1433a8e750152163c1e787a709063b0c74c93e70846218206fc6c30cea108421189d8800b1a14343800480a3000c1d480010a25001622a83d907b60a42001c001000a014400183a7019e037a001c05100021b44367813b25c6000a09dc05101be0eac1c440df87aa0012028c00100a200141ea80cf99aa3a1427c8e8080a3001400080cf01be0ed413f805081bf1b4436780010942000c1c483511c65033e00280cf04fe0ed444a93d2819f0c5437f870108e21fe471d4005800a00dc1f786ff0e021c0c6358285019e0ed413f81110fe2389c7008e3d278223dc24b8c9d143646947148e2b05a20c5471c87f71c75033e1428c6b019e00140008037017a1bfc3818341066e04ec17f80df08f6006c0108115063d0bfe71682ff07ae38cc045834d06a638f471482011c010bfe8af8e3306a6380209dc001006e02f4002833706820a1463580cf07de28e406f813b05fe00c471940df8f5e092c37e870304fe08dc04882dd05ce1d6c3be874307b60f7c06f830c863f022c18f447ba7ce26ea045c08b06aa11ea045c08b1d110c7e70c8ec306a63a52142cc6b019e00140008037017a0fbc37e870306860e9c19b82f905f604ec13f823704961a1c33a809103b20b740b8818f05060a141f6873f004d04ee37f87031c4e38b49e088f9123e0e9408b812502764f2c18f438984fe38ca067c0cf0dfa36340678701065f223c6c740cf80021b4436780cf04fe0cbc24f83510712109e38184270933136c26a84cf17d5109e3808703084e34942668bf4884f1c0438184c909a630121eac0010713202474443518dfe1c041da815d028a0eac00187f11d863af470885d5188a1f6463b432f8d0a1a1c22a42e18a0e1424740427f8dfa1c0c11c40cf8002014671885071c5d001600280010da21b3c0678423093d001612d8c6b04b6000c0008051000909ee74e850b1d09094e09f8eed05f602ea121c89318f5014675684ab0e021bf45bb889316f5001612d87010dfa317c4498c6280071c043818c5b0e021c0c0018bc309ce31b2001c7010e06000a000c6850e021a1c38184bf097a000412d83230662) (q (ReplayFast.packedGroup 6 0x384408881451c650e2651e8a3f0e850dfe1bf80010e021bf41c48c8b111e321a1c4c0e10d0a19d49fc838906c618cc73888630efa0b441d28297186e390402e82b91b8d0e2673e835b1cda0e241d282d11cae1c7c61b43a58efa0b243b0826d00160a5a1c4c6850cea218a1bfc36b00021bfc38087031912331465d8bd50fba03a47618e110f6a45921b5c0010e021c0c1b58bcb19163204273834719050dae00087010e060dfc5eb836b068e111a1bfc0010e0213bc27184e9195e0d1c651436b8e021c0c5eb8bcb09d62f3a0e5c0b103950d563dd874286a3017404c434d808e4dba198c7610643011c13643118efa0a5217dc1e5137901f63b082d9008209b2002c8ff116201f2000c00500020ea413dc27b05c31c0437e890284f71c0437e8253865e363206fc7830531032637f86fd0b02050c31c40bb8b021f22045c0cd004d00ce2c0809c800300cc2898001019238ca000c34d00660004170827a800300040648253053a0bec05d8e9f054e0afc04540bb800a000434286870622092c1ec8e9f08b20acc15f828d1c9a374406f8423084202ec9d08a711d8a388c3258eba8623001434286870cea115c123828d064207640c4831086430014343868508ae0a3412386d103a247ec188ca7b01750bee0648e8884a73a2474f82c11d7d0946233931a81eb1df414c40cf80ba01641c540c98066001436886cf25c600cc06787031822094c2738d508177001436886cd0dfa1a1c3818675046e08e412881d9031e009c17d80f5019202ea128c6d10d9a0942129c7011b1d09460a582528067001400086850e021a1c3618675097e12f401982ef0a0a0944188832108aa107c20e89d903ae0d541a88bad1b160cc45ad43558e062dac606833116490d462738b9f1a9a2d3c198c17f1c350c8617786cd0d0a1c0437e86870e061b0c33a82370472115420d841f083a4edc4ec81d9274205640a5938f06420cc46a58c0909ce35f2198c33106a20acc74785a31bd10d466f685a31d450cc66f185a31ca10c8634186850d0e19d47278e8b05663a82188c2ef0dfe1b3434286fd0d0e1c0c3618675064208dc22a841b083e10749db89d903b24e84188823902b2024c9c784db099e30045fe8bff17f22fec2fe852b1d8d0c4633a86870dfa1c0c11b81d90d8627643668701062205640a5938f06a213fc6f68eab1c423a841988ea286a31b0c33a89d90e023a5c70f8e8d1d1e37a4198c64b0b463692190c5031c590c4638086fd0e0608e4716839d1586133457f42518dfa1c0c19583ab047209441bd87f91c790bbe3808703084e0bbc0b082f58e32304a177c4270e021c0c5f68d2f04b3139c68c42518dfa1c0c177403380663934191833104a100ce25f800100663a7a045ce651ba21df402e8298806f1e94179403385660ae47448dd1064238ca002c001053a1a143438005097e12f4019808b1d3e0bd419183511c9a00dc22c4033800a12fc25e800107de1a0c34286870cea33a41e782f506220c8c194832b1cea39346f98ec101521e9401982f3122645ec3a9825885eb1a1434382ff06aa106c22a408b8e060f3c04584ef09ca2fda045c7010e06304c2718d52800b001404583970001022e38086fd0063340c4478cfe800b00c40028001053a1a14343834705ea11641b58e9f1c9a00de15d82b91d7e00dc6e84031800a00041f786d10d9e0e9417a835106d611f4250831506260e2427e803109660f7c4a5917b0116391c7538ded0ea600cc12c408b8116380c1e8837f1b860ab471f408b853a0a8415d82b9011638141e88dc487130a7474e8e4b05420aec15c808b1cc50d4614e8e9f1c9a0a8415d82b906a10bd61d280050da21b3c1878325064e12841b58ead1d3e39d428386850cea1a0c3438df301523b043d28ead07de0e2474c8483096645fc17a43898d0a19d434186871be63ab421083891c450e9600280010da21b3c74282ff1d023a2423d93c709f20dac24f84211c3e0e260fb8baa86d71c0438183cf07aa13ec01842818f060a5213fc4ed19a5001600083ef0dfe1c0437e8389000a383c74283b70fe23ae413f8e7306c61d5a13fc6ff0e021fc475c8e9d061e0c541898e4b0a120a8473140058a260a04123838900020a741f786ff0da21b3438083b70fe2163c3d1827f1d52395c1318325000a02ec76882c51bb60174149829701321cd4013818923f509fe1c482810f460fbc000858f053a09fc3be829509460014720849d06c60e94726400580020a743be82970036005400582950dfe1c043f882470d9e1b3413283270f76001213fc38905021e8c1f780010b1e1bfc38087f10f7e0c941b58e071bba1e9c3d0827f1c210dae1f7800105020edc2c7876f06d60d8c73a47f78fae33da3dfc7ff1ca51e8e1f780010b1e1bfc38087f1053a093424e871f0f461efc15d82b91cf2022c1b184a3074a3afa3dfc7ff1d491e8e00086ff0e021fc438f829d0efa0a5414b84a300ba1e8c15c8e7106c60e9474f47a39b8e0d8c1d28dd08e3f0a7438f8ea88b1f1bfc38087f1076e0a7418783150626163c7548e570e3f0aec15c8ed1006e376a2c7c5090ff23952284c6ff0dfa14247538ded0f461d4c0198259120222a43df859d0b4a18dc7514509853a1bfc37e82bb0572142402e82970efa37e476780330f461d4c12c890111521efc2ce85a50c6e) (ReplayFast.packedGroup 6 0x2dde2c880e5040a48b42ec4b4f873e30da240c481213a432424190e48903120484b847f21191206243848121852c9629286430d1d2bfe1bd888482ef0f740d4817695e319e49384069835a01a256fc24b048e115a267c4cd099d254e2c685870ebe254a56ec059007a0272569c63d0dce25ea566c1af24cd2b2e4298ac7835e47921f6c437085e20841f64ac3943a287c0134abd8432086c365930281ff03fc51cc625242d1c3e0db821a8db3189c38786770cf617b436c821494531b9c97244cf8992133c5fa4a1b8dd646824e8c1a5259d217634992ec89ab1a4c42e416189aa05824e2c03f26e126f625f936c93771b8492c499f881a4ee24aac1a72551233e25d92e28c7f1b9493b416d8c7e05b2453c63f114d148629088ce8b2714842c948938e02224a223c769088d25463c19366929b1bbc9ae494b83564da249cc7b5271124a605893909247089498a42558d4e45e211ec23d04a90c161c0830492431a44370925a917706ac45d447b8d3a11ea48fc229247d24762169300922b455c8f185e312131e043f74901835e4e9a46ec22f170922ee1108c2c915f16444e848a980ee254244ec21f0356076c4848eec9127190c29286af108e1a3a40ed0d51ede169c86748158a46149c8d7480f8d3a1bb44df47a38a4e1cec29287350c4e1e8c2f64809876e1ff625f851a8ff71bbc38847bf908e4eea3ddc7d709da4c1a3d3c8750db91e8e07f87ed0bd51e863f685f08edf0b5413644b180ea12c2391d39b0671166637485988d0f1c0432185250b6b214c343450989ce49ba27cc74309f2225444785090b691c7e16b83308a1329ec553884709e2211c009802500362a5c38f867b0d5e1aac5058a850c2a1c8c50f87451656285c0cc888b0db608940bf821d13ee026c03b85088e471b843c38a65108e244495e8389134e044c4459255149a115422c828306f61e7c17185128e3f2a5c3c38a650e02211c32185250d1e45e44148723143e1dbc3d0871f14151e8637086910d9a293492a88ed022644fc4d386510e0e05e430a861b03aa2a1404989f68edf287c54b878714ca1c043b7822b0d9a27dc526861b26c91dbe50b8a1f03ca2a5c505823507be129c3abd37d0a251c8e37081ab14161c7c1128a1713ee05fc30d92588e3f14542538a170d0b078c1ef45b589f2223c44a87430b6a1a1238cc6a10cb51b3635786430a4a212c343c1af0d1d1a1644780130c8600942928a45154e285c42387870e021b941f58a65095a078c34286a10d1e1a1c0bc819703fa06bc0d588df149a4ad450f4687908e00943c383eb14ca1a143508523260a196a342ca1703c629142568013004a067454b8691030a3e9c4e283f71f5119d60d5892a8b6b1d0c53d85b5154d192e25681e303f916d62da822104561c043218525108e1abc347885f035e073452287870a46287c4fb8a1714ca20fc52681e10dca12b432d92550de223b454685cb234116d62da822513ee29145058a170f0e186c3728a650c67477489a8f1e8b6b00943c383eb143e29945228a0b142e068c256869902fa1b944d78f3509c6137c2368389149a458451345a9a48a081a2ccc18503c21c8a27ec4af09f9163e0c08fc88a8706dc22c4509a5823bda282c6ab252913f60c286e90b1113ee357917889f32a843a144b3a1ba41841f990ca84e309c41d9826e894712f412d843081ef03dc2cc85ec89174e8c3e287ab110912262a486eb0d3614ac0bf91a7236626344c185a888f71bb432d44478cae150a213c48b0d7e1222210c79324c50f7e34a895487a31ddc3d8874286ff1a9c957436b91164aac3a24309816e1ed418442ef89da139c64c42e18b6a0e3213dc27b06d60b841bf83ad000230dc17786ff0dfa39941bd8ec30fae223c65c437f86d60dfc1708001075a0ec437f87010e0630dc5eb8add197a039451482ef9d3e0abc15082ad1d7e393403e8dd085c30b840008cb10842223c223842106d60ec417780010e021c0c1e8837906e6381c1ef8bd687a30ec4380850507a211ec24e8605084e0eb438083751cee39c472d844118b20ab41578dc7019239e224ecaff09be2bd223dc6ff0e021fec6b14447888e0f44223836b0da21b3c250837306ea0d1c1d884278e02351c1ef8426888f223c210c36b07620bbc37f86d10d9e1bf43818421068e12841bb837506e6111c23d8c1917e21f5c73684411d5111ee37f86fd09da34e457887d701ca3862223c6ff0e021bf43818c25163636c46a280e5084f38142208e0a88430ec437f87010dfa1c0c2108c2516364be46d88d4501ca14141bc83731c0d108637f86fd0e0610846008c1909c21f5c5f8850506f60dcc73e442187621bfc37e84e709da2bec6af8d210fae0394282837b06f23862177c0010da21b3c37e82e909420bbc2408cab0da21b3c17484a105de1204380841b911e35b21eac06b02690bbe1ea8e0f06d60dfc1d88e9d05de0f441efc70107be039458e43df8dfe1c046d943d18e021c0c61342ef86d61b4436782e909420bbc1e8837b10fe3ae21e8c0010e061414731844107a2336c62843d586d61b4436782e909420bbc00086ff0e020df41bc8eb90a0a398c74e844107a231643eb8c5487a30ab415082af1b9e392c03e8eb086ff00041708cb085df1a1434383ad23ca0bba1b5c36b06fd0f3e005800d02290dfe1bf86ff0e06)))) (q (q (ReplayFast.packedGroup 6 0xc1a765c17d135d3b261d484bb0a213b1e2c885fb01ce176c762d18722253b0e0b781969d831904322883e915318644544b7b8f3a025c5bd4e1f8c2e387a75fc27310a60c343db88848db303f436c82270d8e1b2c2f6868b04293af610582090cda19bc35e86bf0bbe27864f088809d7716442fd80e50dd6030c0f082051bea23b4478897f119649ea758c1ab0446086a756c4eb04ea4212755c5630a593aa67e78fd308223ed2753c1e326c503ce07981e911393a960bf92f69d4713ec3df8745111620843ae83d09d4344843a2484f8d4e1c44364874e8aef1144399884f0aed3a7e0dc84549d3b05fc4d74bcf83421a2c5e74e99835e212c56f4e9790a64ada74ac45d0a193a4e3cb879115a93a464c181131c513a3e1ce92c29c3323c470c89890cc61772713c0e50226260c44587d11c4d3a3600c801f021514e641c8538977b1e6443145398d4214e2267c5f91779126626784988db3089c36c4e8b8d224bba413c84f104d28a63498a2895bb04dc56e4c318d3630c23ddc1a70f753a06374939e9cff17fc9794e7d8c024d1a73dc5f5240d39e6421933c9cef1a4c94348258d26209273ac695230139ce3499288997f214c65f4e718d2a479a244c5f9091137ce6f985c89cdf492c44544b188da12c2736c283181119ae33588809cd7108c734c821107d399e33b91929ccb22544478b089beb03946fa85da9233038c1ca8275123223c22a6c7910a9a1612731c8951b11397e44a8d829cbb06044dd4e5b911e367a72cc46b08c234b272bc7830fdd39562398d9e9ca721244314e5188420b9a727c79110c50f861f084549c9b223c68b49a388ce268a725c88f16d1391e896837d1c4139164478db28aa716542a94e438c0603a43ed8e190415319e61f80e918cd35c630a8d709c8318840b14e3b80ea38ea71fc61b252528ae3508a2a9c7b0f5c24d845106e6144a4edc07b13b538ee23381c89c73260c08980e50416082433691f281ef189407b4e378c864b1a580c6150c362c0271ac5cf030e165431c4e33835e1152718c087236d2f0e1258bc29c5b14ec32d4e2b81d22c52714c0e51c4f494c33685dc9c4b038c4544e1783ca385a711c0790ad138862ca861d24f1387e03b81329c3b23c40898989134e4d442ec436f84120dbc79d88f09c37164407292569c3323c40898989134e4d4a70bc0e3253d38560c08f149ae3180c6b84e13894e18fa708c67924bd383e3eb8ba49c1705fc3284167817a059a704c0110046065a2cfc59f15a519864ec86610d3e27226b7c6150c1e35ba703c1710096067213ec49704f938161da8e04888f01342234e0590a64a5c1eb888d093607c496a8450999b134c6664e038cb647e44ec4177831205da0b3c15f02ce03842f985d8899f136c2674ddb87ae376a700c1e102fa4bda131c263066d226608988989bff092c124849a9bfb25d44d64dfb8a9217d42b34df980c20a626fbc1a709d23cf23b2c7650ec626fa225c1a709d245bc13a844a9beb262c47a82049bcf17fc2a480e91bcd37ce3b287c69be3096c1da83409bdb096c17c84bd067137ae31091909bd316449244de789c61f6c9834de58a9247da6f1c059004d37860d181a7169507be061852b134905de0f78176831f0e641d18ae6811f023c0c781d49bbf2c340994ddd99ee03945734d1d9a3a0822666c4d7199914260f285089bb712f49904dd9a67603626ebc5f524d937561418dd190a611626e5c4af1741354e2948d529b9303942c8927d03fd371e474898a84b313b412c4dc5919a26526e1c8531119370613a8cfe9b7f06bc8a14cf18c1645da3dcc6a519e1166e3dc859a997b17ec899464d997a19326ded0eb0b4e3dd259ec39b167936c639387ee91a71a744694da58d4a152c31185869b27183409a4d91918a04ca6c5c8c50261358e14191d09aa705e423d4d4d8d3a4cec2d84d3d8c46152c35292c916f534e646581329a4b0a0c16e4d1d961a04c268ccce9074e32c267cd28f110933d637d859101ca17ec5bb82050cd225ec4764cf18c461c32671d16b0385336e2c88ad297270e641cf8c469323068c4c891db07f62e4a66bc5f901d22ef266ac5f901d208349168bbc997b26244c949998b22260c4cc866923bd32e60238bf8995f4364207905287ff4eac82790b907fe3f3a3d3c73f0e76149c3d3449585ba125417347a18e6a149439d85270f4132ae0568c8a994735142748d0099330c543e54c8b80b2042a643c45908a2213c1f54c83809e4982640d1310a924ce263bc04b04dd31ce12d843698db4dfc2184c65815a042a62dc17107d53156149829500ca10922d8c69d11a647e423d4577852e019422a45418aee275c2a045ad8b5a1ac42d84c4584b64b82621c57523d530f6071839b026130ee3b3826e983b1ebc3e24c198cf219ec22a4aed81ca176224ec49d09ce13b45764c1380b20262606c3270f953026228845903660faa602c85311152ff619687ca97f70a0c1c341658be605925fcc76b04dd2fd65fa84e709de337a5facd6b09c634022a9c5530be12fbe3de928097af2f5c1734be789c60bea5f0cd3300ee2bca5ebd25101352f4603a8134979f081407085f081ef152c07b4bcb8bde17c42a5863a978b276434f91f0978709142174bbf81c60822267c4d3099a349224cc499099e30125dec7db26452dee35286231141) (ReplayFast.packedGroup 6 0x13b442181a510d20f1c4c852318d32274271dc1a51c7537de4e2803f246124de0d289a3126e4a9a4aacdf7126e25529aec5d124a94d4e10d82190d1a1b6c3a25177908645da9a8c021004a07cc71b44d580f605fc26a48258dce20928d8c0752361324e0be8c9287270e4c104531984624c629a7c225121d3a763748e9c9b931bac6e44c9382fe324a49dc4c912754d1e2d786630ff2175a8fec07723f93b8e1e38ee2932307944c8533d912a330a97bc1e125ed4ce63ee92f29ba719946e9531b8dc61c1a98ac7dd1d8d26464c88dd289231ea424853098b76310a921c75f24854c1e1bd843aa60b05542dd80daa6071a8c4df5301900e407a626c2d118991dbe020876e831302444f14103844e1c3a047c1011371021e0d5808f1daa076c0eb8635010e062408152d1844e228a89cd1390a1949e6352862325a249e235fc9dd11da13bc95392b50fb219bc35f8880a4571aac91552958d56212c94a52f3a5e628a297fc90f0db60982387c0fb0e1d4bf611d82390356487a79ec4d308ca4c6a464c6e902fe133425589ae8417186495c80e3118a232408989071e7a082a899c84b0d5e46b44e3885e82cf15242c8816722652f6e0d3884309da2f6a97dc5490c02177297cc6d5111123064348d06906705fc8d340eb9066230407552f3931a260c6eb52ef84624552976c3b726614bae3748e0aa5d3065496452038d7a4baa4a1c17d128607e2737d2031cdd3a060bf86951d0128ae41e8a2aa5cb005406c52e18dd205fc0fd52d58d4e08a438a481b908e206a967d16d03f14b266218168997b1bac0618cbca58f1abc07952c3845a45fa578c1d515e216049dd526f82d246143c5926ea56b038c957465d907a1972957c4ef04114aae0bc8f18a5531d74978879e9b93078406185fb1b914a7e70d88dea52f1abc8f55293906a20e44b44bbf89ae2efa946c0fb265933e6355884722f2218c41d88371d2633e2944c6ab10c54a1e2ca912d0a96172409b85868b1b1aac2c64eab8b764d3a5e4c5e50fe12f065e084e309ca2f225e0cbc109de318a05ac1ab016931de3b58c768e97092c12384508d07223c63d467d8e963aaa2b9c6830cee1a2c33e92f105b615cc3cf4ec5a12a41fc1ad8f968bb3164476285d8a4fb1d6c3e2527b8212221436b86db0be21a2c10e514190961abc8d6885f0eba39a276ac09722810e561ca8ed4a4ef0e5c3ed8370a4e306a40c4892aa4df2bc4708817900d61352666c0bf0a312fae08c81c297bb18dc32c8638815f02bc06c46458c8a0faa5edce7d0419274e66689d317d6132c5ed49d3899213445ee40c792ce031a2dac7010b6906b60d689d2999b1334666526d8d1e451448452678d364572931c84b09e147f62a486f70d3618f40bf86e91ce2070c41488d511b6265c4ba884123fa4622566c6a9045a2b32497c273060e24bc442444f8f3e212c22752618d2a068c0f081851d964bdc2038598a4bf0ab477e525b85720ab481b4ea98eee1ea427c4cafa0fa0a8482b44159d52105465750478822411a92cc3fd07f1495e92b83f70816412292bd04f080242e2929c2d704d5494616b879e9d43214c75085c4a4971c04429868f0daa1d12412c60d0a562092924c5490c0203949835245a7761d7427d4083835e076422c808301263b3244cc6671132237a8bac6e922e948fe357884703561c0c1118f050d8a1b24365868f1112018c10a5227844645fa903c6af252947ee3a993aca3f308a410c51f7909611520cec65523aa00fc0ce51f3909606bc22a86af187246b43ae91fea3e31524984505f844206ac4a5905f0435414e829821aa3db1abc0d7884b0dfa329c1178901219245fc9dd91d5136a1b142b8875d25e2115c169879ea3d7222c8bc874510c61f9c3ae8ad4a3cf02740ec51e5833a07628ded20f0e8502d611186a9016a3ac2455c84b115546ce0338296922f1a9c8de40b5816a085a044c1ad01124502452c8a5122d46be353884710b523ce22e88f323b546964eb8e02a3431bb44eb85b0a3271d6c0b45105842e441410e4fb1895632c2209c84711150d5632186450da61b541aa440d88263eac812840d201d104e2098fa9080e3ec2209c405082640628c0c5a10abe14b28bfc6a90e2911fe8bd901b08fe121c7fd517b88fe120c7fe517783c2112a8b5c015001a0272461c015001a0262077c0ab234a03bc4618916a2d34d3c9a68586a2cb1b6c10e515d88ca4ba28a1c2272621444e31791eca1d708b47824c8f8d36323a86cc059266d22760d581db113a050c0f48214a1973ea41f290069b1703947488d8aa19308bc78250c7a44e28a270dc9830226078470d46d98c4e1b62861c6ab0d4e18ea00ec017003a043a0b7c16f03e542f6115909d876e1462846c245048e0b72842c6eb1b4d418605b830c98770b9c16f805d05350c260f6922f224e1a34184821c84d330ec19e8268965708840d588471655417e59586790169414e35780b583b6075c02c803f01694146020904d8ec209ba7e9c6470c8206727dac82107cd31de2168c769e7b199c33685688cbb1a8c32e4f358f6e0c2a1fcc3f9209a431c20190bc87f30fe482f83f321b10fe61f883f920a53c5630d89ba9def212c8f24eed90a61a849564ed584ea0dc2769c719107d09c602082709da3029c0624ecfa07e414415590349d9b109494143078f6e)) (q (ReplayFast.packedGroup 6 0x28c08989a7099a068c5498aa10d3217dc5468a17095623243729103152e3b2c0bc8a2b148917de2fb931a949f2a8c52781b71c6d3bde73b83de9cf7293450b8465273d39de41482549cd7148c009802508f64dfc4074e3d83c226de4db91729c6f212c6fd465f907a197a70fc70303da38da32fc6a30cbd37ee37e86a7164936160db91f699d70b648284cc580f63bc2660c84b0e0606dc5924cbb8e7e1d04396873b0e6a13e265bc1e1249e4a12367c6d50d9e1a3a4b0c69712c132d69b58e1e995336143ed8cea994312fc17746338dca18ca64fd34b209931060d193aa971f0de48b84b8ba33627325c4c76b1cd52cfe414926e965b2e245c5852b171d23464c085aa8ce319c45968077188119c603a8079167d059e37b85f50a9218f4373852b11a2265c338897f12de26240b34c9583560622649c9891bad27564ea89d7013132262a48e7697ab0a848544bc5878a07725c1c85326f506360c6933e924f06941e389268cbf064c32f4b77897238f259cc1931455176607283a31d7619b42ec48e791ce402a56dc97d0b5d28be0d18eba8613036c7ad41679bf601ac0b342ef86120bba43dc84309d639ea184ccc506124f223b4c1b71ded0c261848a2f146202d418482290d4e1c44365890f19422e1466086ef196e4b542f98b8316721da465d86270c464c2c56d8cb519120e6c6e2476996720c2435387110dde32dc3e58b85170633149c485d30fae21ec3178adb01b6030c7ae8f5f1eae20343f8846725363d52177c2ef17a919360728bda85df0bbc65b8cc505de22446588b8303c2193418486a70dde448c4a6870d25de32d42f98adb0ed232ec4e7c5490fae039496992468ed3068c59c46b980ee039491e89cf0f16218c4208e7d12f21ae4923464d998a0c2465b88910dde432465842ef86120bbc3b48cb117061bac56d92ef04622ddc37691f52622189c18491f50be633146608cb5197614ac349926f226220a43264b7797060c2497782310dda47d4988862710f72ce46608cb5091232ea3b4c89119891506235818122e50bbe5c193c1037a045c18482ef0be6478c9e391f485df33149e081a30cd2030c0f0859d10f623b446b8b37221a081495a92851912331426d8cb1034606f408b83090a8205e46178769278e066c28a84b90856329c17747698612478c65a86231975150608b80db037a0c243538b771e923d4438493c708f6234c3b485411db201d408f8c37075a3d2a5bbc3090d4e05f45bb88d3107a32525bbc17f037a0c249e38c931952327c785871090f7030c2ce85cb14363c6497084a702f205f41848cc1192a1bb441e8bc48cd31bac0f086f90b2217ec5bb92471bea19a4476887b12f54f0608b8cc527824f2c4488cb116720c2431185f3045e2bc40bc8b8319764a7e0f0929f1e314f2e662830923c647d49e3822f2793224465853c784664f1627b80bea78332d408b859d01b62e0c0618cc5112232c459c859d061208bc46e853f1eb614ac6604c2f8d3630ba90ac4d71d4914fe29f921503a930a60d180e3185208329dfc28b0fdd4ef633c8884a7731bbc86453b78c0248f29d6c62725854eae34d807724794b6e3748f36a21f1bac06181e125b6443a766cea50a0e3a72417c82f1d9933169c48cc49ef73dec3fc8f78a7130c245188a2f06fd4dc623291969b8b05fc03b8a291b8a4d829aac22f109d4cf60f080e327114c4e0f083dea5af004470485b0a55b478c407875f0aea1e7a919c1851375440e0f0863f0a8a081a3f9c84310d246a43f988809ff326d422b42f3914a0bca7f2cff905763f92184c30925ad432e4d981c2934706944d1499188c2264235ac4610d693bee77d80511fe532468038c91201d3a8e3998855199b0fac22a4cc3807e48ca656c80b21a930a658688a8909b139c765408981263c0404481d503524d52308c3c703021184865430999860c249b88a2f1462211c4268adb0c222f541129313255918463088847145e28c430a937b196918464268adb0f0e32b44238a2f14621b8432492bd134e044c92a8ca10e8a1b6c6148c890c223a8c2e24c2989ee4a5c1d88ccc909b1e1c65688470dc2192430d884d17aa4af44d381131c4e385c65d92b71911213642384f7145e28c482f8745167202fc83b91d926a6146465a89b101c20e444668e1e8c2313dc59c80bf1222243c5ea4309946228bc6608eed267a32c46618cc127562f5427a8c9519422e0c3728a2f1462417c59c8699246211845be86b5135632b4437922f18520c240f6884d044a129456d910313421c1c65a861108e632da9d5ccc119424eac3518a2f1462211c25b886310724ac29d5d3ab0f0e32b29d5ccc316722e0c3728cc124aa23b42e58f1f09ea32528b7c6e503c249ac8b753a788ca06949cfc973272326cc646467d805e19f29c4c39b018634729bfc83d032d06ee00d802503762c929bec79925614dee83b8744a6e71a84431518780ee152407386010266461c2ee5139a272323a83bc8470d563a4c431506ba0ee0adc8355371a67a32c29b7d25b1e1141c621c827508be0f1c9b19070a6d308144d386678cce1c1a958c84708264ac43a25297908e4a5a9b3d06d1f1e0d6c845536580c608729b1c70105024be462a5069a38a1e7a832d06520da120c834453f809a14fa863c181218d23ae03a88ea9d4b078434a8ea49323) (q (ReplayFast.packedGroup 6 0x4c1a518c3852785288e3a9910094271bc471647fb8c6a1fec31c4a059426281476782a7055e410a509ca1320d60acc15d906e942740d481982c12071281614f82a517a9280e79087f91e4527f63a993b293f70e0c9ed49f3836e321a4f7c25b0f3d27ae07e932c91730e9c6f647f58fd249ea359c7e9021239ba334c7e90356042493d821d0d124802038c0c500e222e22d5c6af0442497228ec4ad078e137c0f281a708c23b2c97b86b31ba5060e46f9175095a1e1c6b440c18dd203040c181fa893f18049204299937e10b432d41f5a5fa4cb204ccdd7130a25fc37585910dee14ac9798ad303ea16aa037c06f0fea293a037c09900de1e1c553409980de27f465d8a9300261cec0108735003621dc33486c90d961bbc4fd851d013227cc06c8a03045e1c244f787eb140a127c50982990fae004c00d809b1e7e437c84482ad13d5284e396873b0f8a3114518449f8e7e00941f4849e940b12ec51849ef8dda1cfc3968ca71e1620fa4f5c9ef13d5280e65d86690dde27cc04c863523e927ce65d89fb0cd21bbc43b8a930e761cd439682310fd61f143eb903114620edc4069004813332ec4fd809913e308c49884099997619a4396873b0dde1f1443b87350fd627ec3fa8a930026008400d810d01b202643eb85231f0e40c48168f5f01ca169c4f940998d4e148c0098525003608bc38480988a3b1a9c29180130a4a006c2f991f5046208bc28e80998b0a02642c3451d93e214743008a7e93e317ec2fa89f093f727f453d466993fa29ec65d86a715264bbc864870d1cd617cc4fd8a13162e28140f081a30cd2448c4e78a808cd3284c3348a8893f7285c65d92ef13ee07840098cbb2192009473581990d4e1c342f9801b0fea0084977810d152627ec5468e1b0186237c9708a0a93f72a4c07281e110ee32ec39d873522461fac5118a03139e1a4c5ed81a11c6e27ea511c0e502fe1f5c7c0406f80de2992506c6950dd223b489f8e771c15281e0f08208827713b4421813b22191fd63fa89fd80de37ec3c38a648feb1fd465d8a7b00de29941148021003633d40878ec914611fd6535806f15261cec39a801b13fa283452e8a7503da22ec3c38225121e4c7c5038aa3149228ec3fa829b0fba13ac7568a2307724374288846109722902506c06f141a295453e878714a5295648f8aa6941b1a9c1138bbb00de2a4c39d873510ee1fac5468227141a4a345324a0d8bf21f5c51f8a650d4e3304506862f25aa29ea506ca4d0a4613ac5428e7910ce387c3768a970a5643f24fec9fd10ee37ea4feca6b13fa29545518a0d151d2956535806f0f0e297452b8a0d8dde089c8aa49fd94d601bc5498dfb0e821e1c52e89fd044e39ac9888a0d14b2122452a4e1382fa384c28940998f3a02622c5c6ab0b15233e36486cb119d3c662538a869d2303a49574e7b8f1a46226f3c17f22b934760d181e1258933d60f691f899271b940f0860501ca386474893688b53137c0d385a89587172c5434a9984622e12543c6e51e6d29ae3828cba924706ac4914a6984561462510c21f03563c024fcca1b151927be4f789f8923b11ec48e880e943307946f34a0184c206dc8b249ef80ee01d451049e9870a043a47dc83d0cb1237680d917b2015028e07288690c0e028a3e9c8fb0cde2202387c2250e1d10be291873f0e5a10bc76947a787f21e9c82392568f4f0fe4203925685e749ac942406f997601bc53d82f30f4e43243778a8c8f4f0bcc86486cb12961bf43668a930dee16443d393551e32285c0f18ad311da293c92a8a4c8f4f237454b42f39cd62a5c1798013004a008400d8ac3152601bc53d87a7142e1a9c48f8f191982164437b81e315a627745538a4d0fae138442188808f4f01bc53d87a708fa008400d8a8d0dde4554114810d0fa51e9e353823117762a32179c06f15260bcc53d8a0b13d2164437e87a70346079410186a70dfa211c50081bb0d92301438687d10be637d44fb47a780420094101847d03e607943218f190f4e1b7c33589f693d339ac101823125de4c443648a011e32282c4f489ee94031a9c37e884723de06ea4f7ca191532122454349e98b22079437b8b3711da23c4569898922622a02335c1a319e90bce0f2820300de11f45498021003619ac08b80e5021a2a343e98a010346181c92388f11312232c89182f28fa71bbc35386fd0e761cfc321802500421cd4396912303e639ac3d388470376329c6028863107e4d243cf83ad137a0a0c18583868cd72a3435386ef0cd63d244f7466b8dde455411889f68a3b29ac11889f285e729a42a480770bba201409940a391ea279447889890fae139c33585dc80df028c505806f19761bf43668a4c80df2a4c0518e7b149e32ec5058c93034e1a9c37e81e5099a11f428e89e9142e2a34255911527521bbc891913711da23c44fb9351150a17cc66388cb01ca0e8c4339249091e123468e81330fb61f4c1e680a9018201bc1794c939e9643ac961862f1bf6285c3648a85222a222447887d119253d2e0d38a171d7627da7a4c62d0e193c664348aa69cf7028c73d8a0a992b087c64a4e7b8e8237ee4488aa6949f006c0108013004a2b0a3a0c1ab1125028e39f87410e5a1cec39a80a309f206f47358a4f152e1a9c6608e7a949f1c140d081a51bf6211c4488a4e814706f450f80a31cd6285c4648a968147) (ReplayFast.packedGroup 6 0x24541ce884710de12a427b84c110d61b241cf831d22aa1a9c119870d222605740ac802918290c76594817d1806130411b8c231f56105c62d81a10886116a0ebc01d073a287c50e886f095213dc260886b0daa1abc56581af0b6a17141bf8bc718b611a41cf81d724ca0c748524443a01240041b9847e873b0e7400e886f095213dc260844317ca338426685c1219a406c285845d178a42b22e0cbe510de338426690cd08ba3014669444390de007452f84f7098212a4221850b08ba0e74435886d215a170480d8bc5910621ac436886f178a0b443cc879318121fbc5258a4d251d2f1643193bb0d4e08da531ca1d143e2ca421093ba94bf135c2658c028b8342b48738e3720f20b2482a840907e63f5462d90be8887110c26b90cc888721bc60184cb21990e7600e891510de12a427b84c1073a300c5f28bc709960a2a1cec1e1073a1334221828b1891110e1cc839d099a23cc221846908d6289c5128c571cfe2cba221c4cd21990e764378ce118c2135c145c469219909a61ad8363210500a603d8f12803b21bc27b84c110d621b436d8e6f0052214c0db821d003a1c1422190610b8208ec07e8139028a01bc65d828b04d2003c1f5845b14623012145c85310d621b44378adf08b211541458c5b0e860e74493c33d05dd1706437886d00521b6c0db821d088641844298adf09ee130443585c108b21154145912118b600943a1839d096a37741678d4c8b83214c36a870108b2018414b86af0849110e4378029036e1b6c435821d10a6110c604439d8ece1d8c20a401d8db621bc27b84c1095224547378029003a0e740db821d10a6110c22c45039be61f2a1cec1b710d621bc67f8223168211ac0be839d0b81007600e8029036e214c737891510de12a427b84c110d6132c6b4822316a211ac0be8455073b316c7e7401d80521b6c0db821d10a62b7c737891510de12a427b84c110d621b4364839d0a06249c8908c5b004a3f540be818516ce2d94113869d22ae196c4ec801d0aa24cba493d2390051140e0db82231542214c56f8e7e873b00a436d81b7043a214c737891510de12a427b84c110ce382c2818223159635a458c8c7b08d20e7428690ad12b20de44a08bc508b5140e36d80291c1606dc10e891510de12a427b84c110d6140c62d8fd502fa2abc1d18e2b2159140e429845b08870e1460243c988d643320d8c9d10cca249a014c86f10d60f9c7378915095213dc2608029036221bc254893b169611ac5268a4b0db643342658cd307920dfc6a143c989ee1c147559104836321bc43583e71276088c075c8951a8500a64378e6f0052088c44a8d68805321bc691845d10d60f9c25484f709821b6c014821d219a42e4268844319c241cc1bc8503214900a648a886f16a205f46918a6314be21ac1f38e6f040612a427b84c10362084c22e90cd1f2242e47e784d10792065c0148045007e3dbc78d80a70232014c0754e6f90de12a427b84c10db6243c7378d2308ba403a737c8951cdd3aae0d081ab169611ac20b4e6f90de21ac36d890f07ce12a427b84c10d9240241e391551a85245643784a909ee13044358ba1122a0f9c49d8b9c9b974d744a34915942a285c43784a909ee13043648dcb1722245473c86a722aa1c3473f8233028e189c7378bb29cff21ac43686d50e0206bc35791ad20ee10849789132922b21bc5d08dcb172212a426584f7098221b436d81b7043a243c4298c05122a39e644a8bb6922b088c48a8b2303362ed40c08fd49cdf21bc5d084cb0db63e4c0748b73036e087271bc36906ba3e4c83090909b97214c437886b1b963022716cf13056242ca715c37d1809387e15e90369c1706dc07d821c9b9721bc5d084a909ee130436d828316f211a41418b79051e43342668b73036e08745c780fb214a0e7455c44a98952372a322c6470c8937ee30f85952452472a6f6c6af18710ace72482b31d35378e36986410d8a320c3a485750b99281616f8a05186d3776165824e8d0319fc34084549ba7096c17746738c82191c340867323c9353619c82ee99770cdc1774cb38f521fba19fc33f05dd190e01e86430c8e02b46f14cab939231dc4df4c8799f61e9c60f4c458e4e1ca43f64bdb9042115a085c01b0042042a4cfc693196524964928e168f4f184c99e4415882a2f6c4cf8fb708163f7a1fcc7a724ae0fe23d3d2590f4d272e3f682f713952f6e20a899f0806101c7de4bd58c3e08e25cbc23d144643ba5a3c6ef274528ee1678a3a95a705c40cc4aa387460e645724a939bba038c71549e9815a04f42f2806113d103be1b180ee94d71ba493047598a9229aa01dc03b0eb10a160158284893f1a6c24f47f389c21fca547c1af1ba120ce34a8832951b1a748d0492f90a624ba544c751230120c6423924486370c6c4184a858f522732540c13d1d5529fe09b8caa94fb1a5497547a38dca42123d0c7a100dd1c7e3d1806e8b370c9438f434d86660d3205cc0b90b3514e63788538902b205403740098a3e00224ccc6f7133129ae3498e7e94b34a646024a578dda353212cc4db04b128d62a28a1a9467211c92287bf0d5e104c51987e900de290c8f54a33946a28cc9584a5590921df49dd4a538e4e1ccc4248793149f4dcc41f42f38dca0bca524c28f08b121c65a3817f172d209e438882694830d0417747598eb24a4411e4a3b80ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78410288ef02262df44d392310e0e348c30a850486d71a640be867b0d1617b42f991dd13562df40e2846d177a3182179c6db0dae1ad4319866d0be6483410e421990de0384179836b0432298435a85da86d706844378a650d6a18cc33681b71499086607082190bca1fa40d0867b0d321b940be886b10da21bc94788dd23ba18cc1b589ab136233842588b7d119a22a463081c31ab21e5403588a091bb068433d80e110de237453186b50cda06dc52f4a638c362bf252fc61b15e52376070886f0d9203f430a860f11ba1ad433648dd9ab2356c29a92868cdb1b9478f81e311be044c10286ac84331f4435982188bb71d2c525421980de21bc8ee8633134e26ac5308d6113062df42ee92310a920862282cb831ab10bce07087d110de1b6c17985050d66477431989a7135635446b08afd0226260c5be85dd0bb648c433686bd1a4608149a78c028d6701bc43786030c2a35846cb8a910d6a2e0c69d450585e6220c43785e90d9e0dac28286b50d66068c46e80fd0d59237630a86ab161d1ace3728f1f11be044c35a81e310de0dac07082050d5a03f44fa8af313ee18545c18b0e8d5b287450f8bf30c2a2e0c60a45058c2a1aac6ac436b81c2477431989a715fa044c07e920918050bce070886b10de1b2417987e90bca186c8ee8633136229945308ce1119a4a3c1cd813105de02f406185051ab50bce3e8861b00de21bc8ee8633134e26ac5308d6113062df497d9231043335645c18d22840f2e5400e8d09040e2fa41798219148a290c36d894b168a247c68a8aeb036e08741b586ad17063432356c7d101c2290c52286c900ee245430b89a71362260c46682ef25f64d040968d111a1e02f452c85e50a0b1f0c8e5436b980a08662098d0515d61b6c4a58b45123e3454372886f1a0e078c5218a4510d61b5c43386c90fa2086426e8ccb0d6625a4688860523ba269c4d482ef1332172c1d48d0f0a261f0c25381fd03fe2a1c0bc80bd1a264cfc2e6421991061b6c10c821d0cf6290c522836b220d086648f8d150db6252c5a28a43148a038410c8391095241dc68644a9996a245210cc51310de247c68a86db12962d1410c82131106341c0f18a43148a129c83b84a91a1a1b3c48a86a113522b0c68942198db63414437886b07ce0864805820126ad0bce00e8d090db6081c5f4886f1a0e21ac436931f044a4d3c66582191a0a0f9c83084dd11ba3ff426283b720060d2c1a2902904023fda103c01d1a122e544378d07040e343428286ad168a068c34d8a5f1a0a137c53182f31a29298e118866a94bf219c3648c050fa2297c68a8a9904624c6498687131a26344468785f30131297e30a86e510de341c0f18a43148a24448ee8ccb13520ec42e58eed1a263c6428946ad8a0a0074684822b10de19ae28a8519076e1312282c2071a1a00746848b9510de341c3648aeb0a0a432468a89150c2e269c08992551c2e34146658853256e389c68845c1801e0272282cb4515d6081c6868203003a34245ca886f1a0e170468a82350dca185c48882ef19960ea428c42fb908e4ada174c4e30f4d081e4378d07172a078c00e8d0910ce1b2410391230d4a444c8648d0f0e1a2bac5a286eb0cd6188c688420790de341c5218a45040e137c5c18d04840f2e5468a86e51486291400e8d0910de341c435820705d22bac17d84130fa2324c688928f0c3620c44888b4485f700746848d15040e0ba4177820319960ea428b8a3304690ba69af82ee840f2e54372886f1a0e078c00e8d0910d6219c36484a7098a081c57583b7217a2d1417d8e9d135e23b468981790b96331c34f847303fe123c4ec80bd05d2211c20985050a6e075c9d1833a840f21bc68381e30daa297c17d9255140e081c5a28d0501ca06843568853238a344252fc8ed0226172c4d38a1b0c7e343c0bc84731a2624ee30d92bc85e7185417949158dca2682484d0770c71007600e88951a2a17065218a4506fd16d636486a70e1a4554423886d0daa1c042098f9304261794484868e8953104c83b806288ff211c353825508b71d744314443a562218a217ce1f20fd105e3c08556873b20e4469408390de21ac429839d035e2b7c36a87010d5e1b341bf8c090b8a076411c842501060244127439d835e0c7662d8454849721ac437865518b61712012d09b2181004e01280130a46065c38c42178356088c10b4029a22608ca00ec24b003a21bc25484f7098200a427b901b219a08dc235828b941628241bf40298496007443784a909ee130401484cd14ca29845a8837f08d608dc807424b873a007427b886f01060a2c01484cd09a6171469140838d5e211c435886f0dae1b54380824b07ce316c36681af06fe19540ec823902b204fc90d8082851721bc25484f70982406c4378915003a0a2c3578847073a12a427b84c110c61abc423886b0d920c741228761082e327c41f9184882f21ac436886f15961084532893b14990c7635781bd108e21ac43686c90e020c745658a6303c2105c0e881cd164a10841238a4b05ba0e44479441787f20ffc217845d1496108218ec3f90eba1abc36a8701144e289456a8e7f25e2315c0e6845d07fd0a2e43784a909ee130414541d7a3461dac7694029803a21bc60184a909ee1304435802907ce24ec5f94029908e0e7400e886b10de00a47368bc6805300740eb8b2908d6) (ReplayFast.packedGroup 6 0x8e2102c8c51196044c4d68667040928e6353894c894b21bc2524a27905e115a218c19b15a610c2200c401144e428c1f99044944f102c1fb903c880342ac81f8401213d19fe33f91451665289621081688ceb088c33a4a09a27628a2502c42317f126663a880350a59249605b810e91bb4a3c82f81109153179431a48a18e9a0af488048938a823322441c6a10d1d1e563b092508e0f1aac2c346b399fe1ab644a8ce88cdb01bc3f793330fd519ae7928f0d090e3c5a046c86b10da25a4046433b8676281231fc86b10de214c6048c050f060a5c00b81b91999181626e8be28bb705f423691b08b6b249448a41d798ee075a217c42f1e11163e0c2817d16a914de006921c8a0b1a84125883910b50866528837e840f0864602401d83022e9a009c53710a6004c2828b23142a285c00e8bab040e21ac43784131dda2e0c1bf8c0903362ed45d78bb70f06060465f858f23ee448400b800f0b6a20a40b4879916f2027c2368cc48b6b1b840c0886f17421b6c745913f135216d45b9934f13422ae22dac1811d1626340898e1517ce11b45c88dd516f1116e22d8c388b1f19ec22d91068a6f004c2828b2310de2e84103886b07ce2e7423083c70b1e104c4238a15142e1c0429b458f8336163c5da45058026285c50a843990d6104c3df883107a1092e3af875d137d071635a8bf28027004c209408389be372c64240138496004c103886f010607145b3843926522d2c43583e71412282c5a888830e0214dc0cd8b650a0a061459484df1f9914de36d86c90d4212dc43187770bcd14161258013040e21bc04181c516ce10e49948b4b10d60f9c5048a0b16a2220c36d819b16ca06147e48fcd09ba11045a08fbf23d60e14909443990de2d440f184ad1412282c36d8eed17062d945ae818508722ca49a78aaf22ea44d448a44398d221b9431f85cb13521854383424b81060714103886b10de1b6c3648701129613ec3df88310eee20fc125836b0bce298454e8a1d048a10e474c8a4a887312b421c83e7078e137c0d390bb220612c6204904a86d7148c44982f3839a1c62125c7bf0eee20c4357820710d621b4437824b0a3214541f384c507520ecc1c4879f05e60dac7498a6520e2289a1b5c86f14c241c451242f3949629347494219951e3a842e2851902e2060e51d81d4810707140098207003a1b6c6c68b59010630440d591d7043a087c5838a7b14f2220c435886d0daa1b2438086af0d1e1e0403185e90e863a4c29b8d8310b6362430288292465020e103801d10de3544256801316b2130443582030306020c12541c58026081c00e886b10de1b240e284c11aa22d642568ca51e0a304404181839aa20f9c69683c70305071600986c921920a2a0c1c4df217d004e009886f038a35a45308a6506fd004e0e28013153a2a8410c820710d621bc1798cff030636d477683e71a8611841e384dd2175060e54e8aa103c612b4441886b10de1b6c34a917503060f7c471811310522df45f389d11846350c0db821d02d230241e8879914610bce54e8aa103c612b444187d110d6219c95b89691b5e007c6d385391b6a1a548ba83df11c620a44838b7d13a2350c5c18c391b3a19ec0b48dd50f16462c63d401f83c61bac4cc88df1e3d004e17991e3040e12b40de886b0d92004c12a883906d6247c282801f09611416311928f0c3e4b5a00fc5d3003d12c60be8c1b152214747768d3a803f0bcc5c281bd040e12b41b58231123e1b2412a8839002605f443584b10a0a25a400c8247003e09247048a1d13ea043407283870a1e3dfa282c17d147a2f94776851d19a512c643683430fde1cdc1bf436b8d921a7412a883900262e14441801d10d621bc36d8701098229e494985e7251e33a43c08d830d9e06841b58b070466039c2da81b709ba34b21b5d113044e35dc50c8c1085e7007417984b104620daa258c6c922a90bce36491550d92081c10c920b003a0bcc1b5ca7914f60dfa179c70b03c612b444182f3152e2a541bf42f3923e06f4380869522ea0f7c4718829120e2df465391af13a206ec525878b1d2634cc5f08c308507266446f4219840e071400e86c90be60a0c179920b0ba601bc0be8d8d153a17fc3038d9d0432308c28e8b831a850bce14185f3038a007443786c90e263634303866b16310a0e0e28207003a21ac1418d8d15422a746d7928f0fd233fc1b585051632176c25882f28bb708642588c228a0b1b2430c85371b3912c654e8aa102fa14747768d4286d72a74550801d1b1a078c10384ad037a066c6da869506d645d40c188e302262df45f389d11846350c10c8b830c3236721b5c20702fa21bc7d58817101613147d2832b1f5d0bce61180fd26a50a0e2f986c92415086648f822516310716103801d04320bcc34c817d110621ac436886f09620dac6b0860323ba26ac5be9231038a348c2368c0918c21e0c14187ee896321bc36d81a103460874601836b8d6618ca179c86f0db60bcc0d081a50346087460186ad0c650bce3f486e50db61b5c1798f1f0d6a18cc46f85f3022617b4345854b043a1ab45f3861519d90bce17987e90d3205f4441886b10de1b6c36b8a6514c23544670928f06d6087460180e315fa28e46ac861523ba26a44d585cb16fa384c0e183b900f63182179c6990dca220c435886f0db61b5c1798a6514c24a3c1b5821d1806)) (q (ReplayFast.packedGroup 6 0xbec1488229185a19ec67a891f05de3aac25d87110e2a145c9a18bc919320c4c7ae87f91ebd3aae1148ec89a270bec148866119e708a4616867b19ea1c540a48c4b26612b6e27787a6919f030c37585911c362b6a333d3170fae1f64679466196ca081c6d18d13162e030c3098661040e368c6898b170cce0bec1488c1f1b32068c3528ebb1b56188c3dc8715119e4f12751c6230e29198660f8cfb01c6198461e4e7f89d21e9a333cd13162e199c17d8e7b85de38de25d93868ccf199c60f4d13852208c45aac519157b0edc17748658452042455e47fd895a213217dc29105f62d946b3891f1cf636e411482071b464554365890f1a7e24cc6898865162e0bbc3fe832307520ecc5aa827519f52196114890f1a7e247c6dc86d926224c7c6d58d9910f633ea17dc29118f22d946b38c1f0346081c6d18865162e3aec1748dab19f60bec6dc8b3711da172c50d84a71c274e1c1774865983e068c118931123ea36643138dab1432219467d4d91a422122a63cc1e103c62ffa5e5cc1f05d233ea0cfc46d033d0a461488a399c2636d21edcbcb0c6d011617c88b904b61f143b18337086e01145694291976a359c5b28db505220f6c51c8e371a7d0f6e6f983db05de081c6d186eb097e008c63c8d3e87b737cc0db91f707b6212c56f8c050e8a1b6c4368a971b210a461488db4947310746f94291852237ca35cce3b2596268a20ec01323dd081e2ce841d0d724ee46da41838306081a35cce7f249a1ae473f91231b311ae635c8a391cfd1ae673f8229183e39fc377920b0be61a9c1188b171b561ae45b245098146142235cc1a30d361bec2a486b89d43186434d807701ca31043ff8e389cff167420e8db49c7318642a492fb130e262c48388cd0ad2204c0994d91836e11646c8821c9c5720ec95848dd82fa30ba333cb0d19f50046353837f108e11fc00c8737048e004412288630f3e026c16e45c587ea433220ecbb5083a398a2c3c7031d321b349634097812e199a20ece390b0e23746d14183835e214c22c85c5180a145428c841d030523766f9884709f61efc59588310d0e38ac41b8e7f0226269c74f8b17122a0bbc6cc8a510f22104c3a2886d0fde44b4746810b11b93a7e115880905dd38ae5478df28d0f1abc74c86871c553a2e4a08c849cff34fc92a8c1e9c73398c71c8df3151e39be52882ee9c73398c7378e389cf721a46dc4e6f9be6214c3a286db151e301473781b7043a116451889bd05dd39be382829185de2a3c25f8291158538e62c38e631a7e33ec1778df316ca1ad468986e5097e008c26e81a50d322a5c63c8c1f1222390c30a8dab19f2366263cca97097e211c3a28515137a41dc1128b171b3231e430b89da9c6f1ad46894de581d23792715c6af25662a3a712d14108a9387e2f8806e84c703541314a69876229a270acd3f09d233ea709c7871be50cf63e082fd0679382639391ff02d137ce4478db881a3068c26b92848197032c06849eb844a27aa2c3c88f1b721e1c6b340898112161a6c8c7831462257c5124c1d81ca38e46c843e187c20672586c61901c63894330cb0d24110a6614c866086830d0419b876518390a664e4829893e7228c4f94ddd8d3601ec73d4dd58fee36cc3ed8d028fef1f643fb4cab81721b72330d34b19562fe43304dcb80ee11ac8b181349a7b298450a84ab14f1341e23d85bb23c5163e2c78d08963f011c826458f972a12ac683401d8b1e007458f424398d6090c63e4cdb845649a206ec00b002a03720a5c14b0a350d5e84c83571f1917ae29285270bd601ba4cfc67722951b9e373899e804700440118199178533360f081a327224b825facccd17ea2f8c2728c2496771bdc66d434f869e419a28ec17d0a3928ce5198b3a999b2fd46004cc9820245222d6c60b0a5616b2662c467271932d62738e9c9927212c883845899231ea48cc4c6390d2079427391c3166d31664148c3898a306bc8fb44b198a212c47e64c5187e60fd47dc46098a5618244904c4b89760bba5f0c2f905dd2f361d482ee978b12ec28a4ac395862a3a5e0c84725112ef65de8fe51fe52ef65de901505423fba5dec2a5055e3fa25c1d3bd18a92d5603a84671df52c961748c7086470c8c561c4bf0a29239e42b8570881b47446e183d70f061032087c0590222043c0f5894b118518fe3f88c451a79103e0d38cd484df239c137863f136a103a137c26f11cf2b0c592900911ce100c2038fe718ee4032592c3f307ee0fc41fa90251fd631dc7d54ac3a01e401c64883fb07fa3ea463b901891cf401c80484051f4d226e3ec87f28e6731dc67581688e571ccc44d440f881e403c7f584091f55103e3958fe9081e3ea2395c403080a3e8a31fcbcd0c7e10442038fe88c7f40642018ff0881b0a5414b88531d3d09be137840d0ee2003c502426f8096316c395826e8817433482a863f0816102487489b51fa918fe866905507e642fa191c515064612ec1d483b30c7e40447f68c4f08161024473902b136a3eb231fca8f18922b0c42589f3178218fc3a249f3a65606dc10d89f31d4645c2565c88f18952b0e56184e509ba3162561cc5109d6318a547c84700261d12531c61b22dd28d651a910c94bf08840d5905323ad294625f9386947b01149c2825d0949208e1f38fb51046461246cc17f11b2323204ac09522b5199e25a81d50356) (q (ReplayFast.packedGroup 6 0x15c44174085810a0b1c39043eda7363532163c2c7151d0e260c28758858f1abc423870108fe218c1638e990d9a4ac2195c5f30c0e44dc6d042c79292095441b8787135e0cac1f688470d5e218c2098777074611fc4e9874510da0b1c3f78389129a1e9c54543ed9292211c357886308fe287450f92b08657095441b884708fe252448f832b0bb2222a163c6af0d921c342f9886d0daa211c431878b04aa20dc414847f0e020b1c5268ad5084241dc9788c571a66068403c8693247a209469d894d1a6d0b1e0f086fb0d5e44540d388ed11de044c2e58cc712b20b1c0378a65129a12ac4fc42c7921a1b248aa886d10ce1b5442386af10c61e2c12a883708fe1c0456a842120ee4bc40d481cd13c2129c255850707da31846ac824d00f20b1a4f0c63d143614342318c7118c231bc4a6848d0d2631d421f93448bb307843e887e912d229845258a91099a069c30385d924922a2c8918a828657247c1d188470d5e218c23f8701143a300c5f98a1f12d212ac44486c90daa21b456a907722aa10849788c15178e073c23180791e22280c78d832b05dd25a63f4806f12d126be4d788470d5e218c23f89f713ea4ac24d7c22d109d252635788470e0206ac91f9227194a1b1434789018ae2399a1eacad5111107de0bc81f707aa12d2463c3a705dd22661d1839f159d1c8644a8720912713dc257858e90df41fc40390808e431c8454748619bda20a41454721810a1abc423885f10c620ec54e8aa125610a2e0f086e903fa2264390425f895635a20f8c86d0841021604281f1051613dc12f87158466213a12fc4ff04be1e1c0c787150956141c6918e77232d1c5638a8d230fef078c77b471582fe1a540d2846522ba4e7c5be8ce112ba442a27fc6a7098f211c0db8cc115be0dfa12fc787108e247c3fa888b0fce1f8403784f7098e097c69e837e898f292c1bf425f8d4e211c3a286c90e1a1b5c037888b02fe1a540d2846522ba467c9cf88d7105229842e591af0cda07e43af8e930eb602f42e7863483e3097c0f844a5a2ea463c74a425f810a225412f84a509fe09cc61188c91d9a135c66f425f912a1e1c252817f108e1ba444587150fd2131c464825e8e2b12ac3fb44c798022bec6af81e1034615b492344a589ee08ec423922f25fe225425240858dd2021426387870d4e089c36c914302be1c548aa85f30d9222243e8886116c62d745b08dd70a921a4c2958987115e241c403856490c3455436488890fa205fc4f088279ac235649798d5a898f021444a84c68f9f1aac42d44c796ce225442384c709fe06dc60282610db621b410e845901fa395a27fc847245e1292263c847245e1d1425286db1c1512966b493a71a8510d607e8dea881b17fc6ee40858f9e0214353815f081a305c353815f16c2232479e87871a351036353815f123e09cc2068a0d164d1036353815f16c2232476684d719b10216042825f912a308a042c08503e322545b34085912a02120afc62d226d021627b823702be021479e8d4282bf07840bf86950dd219240cd81f103fa237c471811316fa3a740af80d1112507c62578d1482bf068c0f0817f09ee1ba40fe8fab11c6131c5be83ab191a13fc7d2408582fe1ba4042834309ae24041cc89af2006129c702840c810b23246b488471b8622ac1eb91d10e9619ec0d981b90f0621bc51f840d104e1ca43ef87b51292129425384bd03e209749898085022a097c414843510c228f40af882d1899209e4af882727321d0a437d1d110de211c6ed8d6315fe2d3c7ff846f186d1f3e3e7889505162d9a3e7c8c7112a308c3e78a0d980627860f184ab1ded247e423888b0fd201bc3a5837e8f9f231c44a8c2304e605fc3748bf3034a119473b87ce918f1e1c44a88c6920303444648a0d1ad1231e0f086e90d2a05fc46487f703fa0f7c471882916fa20048b98a2908de095462f881b1aad1fde27b8d3d14ca0dfc6b44697994a1b2c10b466780ee18040994661a6c245b450d451781ce4bea207c4ab1acd00a6014923a87f717e4991429199ae48b468e4205a5fe06dc42986290e16098460286db26ca1b3a044cbb5040a1c1451c8088840f13b44218cb711de0fec2028b80840b0a4404488bb040e368c3c38517040a307c6da92e71a7e07840d38661081e2c5a330d1f50be61e1c6dc82911176307c988862714d236643fb8dab23e233ea28bc29123e60222207cc871d920bba102c22f1471060e3668a5e812708ac40440898522022454b8a9514bd02266b38c1f040e368c0448093162e223c63c8291179636d411782ef075247b428d85171a7d024e6b38c1f011221a4148822b040e368c2738093262247d48f686271b56366469f87d72262210c4f04093911e36d2044c66118f2081c6d186eb0522022458b80c301262ffc66e86130f4e038c61e84e9118e081468f85cb1aca4aac48040939796368a044cd67052208ac3308c79040e368c0448c2119fa138c6f98db72622366c305917f23da189c6a086671b5a069c8f84089852208ac63c82071b4602248bf81830c4e307c67d8e151a7e103c6d54089852208ac63c82071b46060c6da8c1f0456183c54b8a9519f6385469f86af22de069c34b8cd51b3236ac049854b0c4a03dc044466185222a5c54a92971b710a461488bb48a2f129c51a42fb80164b92148c2071b46344c58b80c30cc2) (ReplayFast.packedGroup 6 0x25c86b80631f21150642381ab03261d0412f84f70cd235a454e8daf0992181c2a041938d4220f40c987130cbd150642384c100264384442929317b9063638e825f0a9a06345518d6916ce078c2648465034a14344ac895b12ba24c42e58b7d143615046478da71a2a23ec6ce418d8a9a13dc11d871d04be211c3fa806f1ad22a746d784c90d1a181c80d800b001a409c0c684c08e3b153458c471396724e52268c04509a112d659c81930cbe12d49c981688ccf190429c86f10cc345348de464f90922ccc8a6920e8b9b1e1c481454d912215322c4c6a10c82212c34792952306155a2a6c535044e2e142a645878c821d948ce454d808a14d46dc8227109d14d629a89028a8313240d84535808a14d229fccef1a6e09d46384535899e134227ec8951b4d134627b8e631b69133e27a8a8e810b06dc04244ab8c561532042c84b010912962578d168937466c3e3443f8dd21c721ecc0c31ce50cae3068dc485171f5c97940918122497210bc4ab1ad9035606180d4842b04647b7410384ea41d206aca0903f102d68789057054a41f2047caa3192a2e4a042c45508b20f64146808e808b011451e8103010a02d406a8891093612ac0c786a70dd22c7410a8217184d08566818e1705d204064788da91312033206ac085099e224425581e30d4e2da458e80d507be31646a340b5808a28f4081808509a2109427e88910956078c1d186a7154a2a9c0808d47035e02d461384cd1bda20a4145817903b201ac10a86130cc108566d4894d1b660cac60e4101954e2a9425581e307461a9c26484a51a2e04046139115034e443c47688f1022636a4663898912b22534891850d1b660cac21f8d9e82031a9c0d582230cea329492e9271007e1b2c080821489fb0214022849a89a3021421284cf112212ac5b480d51192351c613876918fa11bc47544cf810a126e4488d6c842f088c0d58eb1042e038436581df0e2617cc4f1892b00d605e4099916d03f9022e4fc81870b9a14d49124045808a28f408180851122022a218c84b158d098e3778dfa82ef184c34980790f1a14ac9b0918d0ad5022e324808b1a2e14bc61384fd1472351a045c4250a5e0f7461386a71a8e445426988ed11e2172c4bf898905de05dc63e808b1a061e9c0668da882ef445447888cb034e0e8c0bb86131d76445c9b08db301c244bc03c8d9e82ef36a44a691231b660cac6cf80e51d1d022e17c84bd03c205dc5538aa50dd222e41d3825b0f7a0cdc05e81fb02f249cc2188da904c6022a218c7210b5a36cc5bd8d9e884b224458e43dd835e22aa1ccc68f01a310948d94045810a01144488b68808b02140818a3d008a22440bf86a7163a03441d18f31116e038468b84af08d628b46d49123129a367c6d9807722c6199a022ca3d0206021444886a70c922da46a38b1d149a0694232937114c20e8c46a88db0f9a20a44c18975119614a417780d5094e12bc68b80451a0603346d48a4b0186184c88b813501ce01ac6d28db2819b340c2ce894d224636cc6ea832b257e367a022c1ed154e2a945b482f926860cec24d86d710e60f740228399019a31f42e485f30c3e18a4082cdb31bba367a022cb691b520114061861317a231f206aca4d11ae172c0d2817f0d4e07e40618da9129a448c6d9832b23fa367a066c0cd01aa47a40824045897a0e9c022439984b60e9c21b826308610cee0f692e283b706144384103810a19240ed8103147a4ea4116833b035e2b3432a91d5099e3c040bc806b0a820e6425588608733356c630885d1ab10cee116833b112212643748c271ada351c255858902f249a463e846320210cee448833b0356325436c8203045a4ea46d48db318fa0e6468b85f901f6085436591591b3e1e3464444cf845a1bf4267433b845a4ea438f92c7048e0cec75844cf8db206ac357884b0b0e19540ce8a210c8e05c45134103912228f435381db010a1ba46b68b69119225cc34a8c2711c6193c36c822716fa36cc5dd8a4d1b52351c29585f90206367c3f88dd5147d128e42f89c710c50e666a38c271b52340c36c8eb1192a0e642688db31baa038463e84cf04ea262c48d83708677325435792c7144249743978737048a092439e814115ba1f143cf833a83b7021451e86a70a7e128c0d793a9045a2b340ed86551e0201ac0bc88911b5231f442e8d9e8a83305c5e3885d1829128e0428a3d0a7e4b4444880d196d2309c2a08d1707ae2994681921501a20bbc23788ed18fa44fc4f084a294cb376c177454183c21a5425785408e3b1c7451443e1835e212c45583e08a7f28f4353808502be2a0c532822d275a4c4444886491b5236cc6cf87590a5605e49348c7d08c614fc8094a839122351a532ca6522862244525cda916d2292c6cf4a65912229865b48f3d184d293634a8de6949706942328e74947f18bc8174a3d810a240a51cc84b035e3892516c0c3259e445a42ec78d10b910fe34985491cfa2bb421f86bb091928363c6856a94073fd41ad8ffa83df1a4c0f749f98f864fb22a0c541136645d22ffc5ff1bc927864148a7c8bef26a42fb49d384764bfa3e6c6e9191a1f3441949afa2360fa2486c3ab05dd150e42985428d1b1a34995806f19911a363fa81090d1a086a467cf8f145a422a412d22f0d1a487a390c5fb119d06a600b81a9250517664d485cb0c95141e40590b0858f)))) (q (q (ReplayFast.packedGroup 6 0xdd405b8c8b124a388418f80a10e360f0239ec0590e791c8e2c0871e889b1e0c3da844d07021c8c14d82730fd91d962208aee8a5b15d44e4414f8b021c72019c03d029e00ca063c767064e1dba01ac035018e14b239ec14301391c7e3bb82d923711c760ad863a82cf1a4c0b347138bca49d2366c6cd07460e8463446cd91322c12352c03d18251a367078bac8cd31a94751465f8f6e4182327cd6b1a8a1374680462d95c601ec56244718c5a11c407180e9160518b655f8c0b01ce2f7a314c629156e03a4558462981c603945c6460196de2db42958b708bf71aac61c417582ea1b722facab501ca2e9226dc84721863642266c4db1afa13346ae45cd8b9a36a226dc4db09ce352a2e6cd5b09ce305a2c4c7b710e915be02286eb1af5134e40785330a5235dc30c80770d36241c5be84d28adb00f45eb42ff85fe0e622b4ca552265153611288a28a8337246bf45378ada482229ad1311b8e07f210bc641042d145e3be84a28a1b2c1c06a8d7689ff124c22a43fb8fae0fea26bc7d90fae3392235d14d08d5134e90c8c2e89a305fc06a44cb8976144a244cb1d0db2450c6d984891b3d12d633184af96fa2742252c61301863dd20c1c74b0e06060a07cc8551491032e2ca862101f2032a0b7c16f0db9108e78981191f1d0ce6211833889431ba43758da2887f05fc21f446f9bd211ea235d2df094111a66618a8c88c71a74376933b01b214dc52b445b8bf64a7a222c84b08b5109e0a4932684a7240c129440b8bf6386a1e9c02d11410f262d3899887271ba44194387805e2a221b5c089174d023e351808e8123012498440878122021a147c4df1dc50a3630389ce85134234728425d8eb63aa210fc21f113902662fa8098849718046204217a21237620f9d1e11239032e0658162836323b44c28e28832b00540f941018fba145a066c3b505dd023629285271c3d018e0468c9a808b14d40318045019a065410b889104ba06c437686a7020243ac58e41019a06135c0f087a702022efa10bc8910a6a011406681950512097441a8829272e018c0d881e10dda13dc2528d17042e13046b684cd0496075c205424b80c614d402280cd03620654144825d03c220a441a8217035e212c3538e33136a46dc7188dbf04962a3210bd3971a2e129442581af22ae1bf43668e990dda1a9c563845908aa31f4147828d078a11a410b8da90dd60f4c0bc847b1e1e076411689d70ade027210bc6a70dfa085a144c0cd1bda06560318535008a03340ca8891051206c427b8b8523c608cc316862706d6340c5b48da9052236ca1b5c83d151d0a26448891f107a06c40f086ed09ee345c2528b6902fa11ac5c291e3005208cc3168d9f1b521a6c37589b6832b011429a8063032a033212fc1b90512115a12ec6fd0d9a3a641bf424b8d4e1bf44a68588842f199c047825c8363498c0d8419590961a9c27b88d3101e01345c291e310b608cc3168c42831f05f45ec40cd8a6a011403181950496033410b8a82819b033426981e10dda19740c7825f095e23cc44883a31639097e4488d16831f1bb487540cda22a23c44c481e10dda1974423801322aa0dac12a88850a0a43ac0c780cd0f0e224a066c4d311e603320c7c3a3031e27d494940cd8fa220d44238a4315d64a3c9498a93019a344497d92071a19092e10b8891184d085e376865d151d065629a804500c6085c0ca86ed151e2a0c27b911511de2df444880291a2e2da40be8b6924ce367a10bc19500c606c64488a8f184d0656022853500c620f44698195101e1a9c27b8b8523c608cc0af92c8808b14d40228a95152e0dfc12541938d42216a042c83d010903366888d051996313c07484630725023e0c88a12810b441c047406380c601140428223170a25241254085808a153403180cd0326133c04281b1112213dc26782171ada340c5b484cb24c613041e48d16831b25048d44105831a4732042c4cf1cd61a9c12f83870ed202144488104881f19044ea4105912635b45b48c7d1a2e078c03a846f0bb605f40e086eb11b636a48f18975129a448c2f98104870f133c0d8c25f1122085c6b68b691a8e078c1d18465034a1324286895912b6257449885cb16fa06c450d8c8f1a2e36a447d8d9e84bf133c2124085909606dc56f883d010a06544694193808a153403180cd162e2d940c98d3f09fe092e4488db883270e8c6b381e3081e1a9c4488465034a13246dc850d108e256c4ae87450b962df43648a1b191e1c346d186291b3106361258168819b22443c380cd04462e146dc40cd8f0e2da40c681931cd6478c2f98787074603346d486eb0186097c68b84af02fa28b40fc8dcb01c2237c47188e51b3e3cc4897898316fa26046a38db322ba16449a3425fa3c620f446992e9101d03361d18787154a478c2f986ed0c8207b435387030a72448c327894d1b3e36cc03b869b0a9213c468b817d08d6070446a88db05de260c4ba88cb019a37742b4813305f231f43c580e122560e9c42d83870f06179a0c9c787163906363c38db8811f20f425a40638b9a134448188950a9a018c04788470356064c009826101d5025e0ba9144811f13dc4e98d4280c71c7412f88470d4219042a6870309ee06340d5868f032613042a0808f1ad233fc68a84c9078e117474a895912b624c44a085cb088a32142138275228e0d741ad8c7b02f2) (ReplayFast.packedGroup 6 0x485c3e4451f837e4342285cff51dfa0a8c7f544cd94f2225454e445d88ba4dbc839445d88ba0a8c92d904e88bb3c0c1508f1a885f10bc879880721e110be405881121ed102620490f50ff243ca204c803101643ea1fac41304850fce2ca93b0824b3c341ac8f2481df03bc09290d3054241621f6cf291dbe04747754367a1f642041b390e4860f19c43168aa885630c1c15842a5a1da41ec15790ce815f02bc1f6811d1f2e0a947c443ed9ec20a947bb43878e8e1d3482d436194063e0a1a1cfeb1fea0a9480f4307860e3e2c1ac8f8c860f0d941af906685f30aec82483f51f6d0aee1f984091f950ac67c9907906b64242092c12501dd05be0b790591e060b14827416f82de0ae415d8f2a82df434c15e8f1a824b0abc152904e816705bc092891b2101029605290f301663de2092c16f024a0ac413cd0f70b4e3dda120c241085d09a6442888d060d090612082a505623c0a131cf0d1e5e0d8c7754241a0b23cac151907e847f1904441416fa1da3c9c158907a81b305bc06c908306b242620b7d09121ce0d7483c416ba5f21c04602888b0cf23152077d07f206e0aec83940d986ce0d8483340d79e6a2222059c5a321dd02be7b1811d1f1502966de85a50b423dca024d1ab0efa093c7cc8f2d00a6175409080ee807300e4841906706c63e2a01cc03904d20d747cd4039a1320da47c640358a1642d44b980350072205402489490ec24ac4285804910b61d8401a803922461f24852871f1e261ddc37786a70e2225340af91371d0642d474282630fd6453c1a187390f6a1ecc3d881df2116249c02380912212035c857825b005e029441f885f10962ebc55c8bb3173a2e545dc856100ee1174326899b164502963a886ef0b3a192468385311d86258c652816f193a11f44ce40398a1642d44b9850b216a00d4024894910b6029401c900102a6141a052c0490a1642d47b488c9176100e63b087771d063a14023892901b2422c00a8021014a02b405982410f4a3e3c0578ad522121bb464190af0a3e09e417c879d04aa23ac5c48c770fc242847e18297007205ac8368057114a08fa13ccc83215e1d843f49129165a25d43e440af808e0364056892921161e940598021015e1ddc7418e8504f2453c283870920010be631a8b0b216109e67c7908b0d4e1d843bb91290e3e1f24789829d059a014c852906d26ce08fc5c889130fc646543a18b3304f2196c42f843d17124282024c0350a1642d44a4885b1a9a012440a89730f6a1ddc353894d06fe1faa024c50b216a25cc17c8a41006a1a9c4238049109e1d140a986c90e19012642d877705f2142c85a90410ea629046a680b10f6a0364005803d0092113478990af20da0a8c9d988ff22ce0e1c85883ed0c6a1fbc3cb892a87db216c3f483ec85f3142c85a89730a1642d401a82ef10b635343da8a410eee0bdc3f5892507020be492190ad215e24c431386d92162478c8fa86010b4208c42664931948241b46a680b12082036401e8f1305460b745bc430b91222d6201ac50b216a25cc42d89990a1642d44a480350fd201bc40590b112621fa46a6830b12560c663cb8638806b256c4db885b0eee1d843cf86ab1332211c2858e83216a3a144a4880b216215c401a8927163e45e441b84f90f624a2a01ac7770ec21e7c2ba90af0ea215648a883190e2618747b48f8f1192029c01a49cf912a2eaa4adc50b136e0b343cc879d1722266485a894910b6202c85889cf124e4d9c4ad92c0939f1ddc8a889c793021cfc95849b790b626641f6c78707d92666289825293031f7c27c44fd89fa35ea1a4c349252a15b24bac2cd26cd25ce40390b28847108c7b4495da1660abc852495b863204f49b3495982423e3a0e9c1d3039e1a3a4a4c24504923532498c76100c50c2e3f087e90f0e3534520892b01621e5c18580d30c6124be0a9880892571fa40378249256124963da8383225e1faa48fc80d21a90fb66a687b507d924763bb82f69237169c7b1465b906a12da285c513101a43542858baa82df1904351865b221205ba15bc2b7053e0aac82c42b7a06e0adc83f461f8eee1dfc4314263a2461fc4622861f23c6098a2c1c041048a160c0b4895f17f1160e0208245209a1c7c2c1895f22f11b3636686ad112a0e5c1cd8ac8920709cc4fd48fb901a205c87948f3901a204c87b48a194a605a240ec8a1103923ae122895f19710c6618c9384869f47a410e434985ce46b42b64305925e0c121a2c3491f1a0d147c5434986920d3a095c12b1e52048c775456d85be1e0c61d435786ae3e0a173c56d05cd0d4602083509193169c2d290af0a5a42c245cc0e516e50a3e0d3828e8f131e2495248a1914206fc09248a19fba3d342d38fd6824b3b7c79685a71e4d047e08f8edf02363baa08fc11f024a3d1244ec1691112211c4358a4e91333a4c0d6c09d01421abc0d642c385860aa483f4893854e3c6a15fc2bf20e50d5e08f8efc85830b0479582bf21a50b0616182c11e350d2e1ab834b06923e6a438c2a7209d0ad615a8f030586416215ac2b7056a3caa292c5251c3d21862b1803a825704ac08f8f9490b7216c85a885d8ff242da42dc80d100a43ea087c15b06fa179408783c090ab0ddc3898bc90efe48ba419c57b030d1fd61ac87dd888209e23d3c3770f6a0c7a1bac37502920ef218fc313259902de16d814100b2)) (q (ReplayFast.packedGroup 6 0xa74189829f054a015415382a920ba435c4fe88f7092e03643ee90e685530ed42f2879d0c710a9e02a880b05ae0a7484990d120ae27f447b84970fea4382152cf031e523cbc04884270bca3c9c01dc59d0c72156401d429f85621aca002c02d000a27f213ccae1008a2ac2134cf5902323e0a090c1211eea04647ca4121824e04847a2426591f60992087c34526cd02964798973216900ce05280330a26222a052c033014a41b44069080814b00cc052895d05560a9c86940a5814a0a9c48f40a58066043c05290b504ca1c8c42e42658a0e42d20d6c85710b206b201cc039208106b68e081ac821f00cc087815a830f38b415582a91e55056e83682bf1e1103164b380c4821f00cc05bc0b70552224a05bcf13055a4292052c033007221c4820403985420a7c8524033814a00e4019815b108e02dc19f8245054a0edc0c3876108261d143bb88c8816f211c3c38249016e043c1d484130e8a447c01084391185061e42387bf1065056e0528039030e056c1d880b718920ac40a2851482b7061c0ad8245014a1c0401c884704d20ef4187832308262a3c3a28c490fc2099441b86d510da0ac427c85e90e6a1f94484842e84d309143a7886b08261f843b58968830f056c12280a50a161c7c3fc87610a5a1f843bb8847151e1d1441b886d09f1056e01c8abd00660cfc12480a500721e1c3a787b710d6004c08783a9061a104c48d802112be41dc3f287770c7210ba087c78726b2104a05bc8470f0e0ec41db935904d102960c38683014a00e427b827902b602dc02082a507520c3c1ba81690ea219e44378c7717f2281441e810f055e3f6c1f790c101123b147cb90f7212a10f45c880ab006e05fc489893d08e90dd602087230b0218e404e873d0aa50a963b7807d0ed605a205bc0a5006600e4341818704f2056c19f80ef0ef6160447586af0c7216543a382a50752110c2ca80b70be10a9649c83750be109e622e850b0ff214b438f87b30c3a2f343f841878d06029401c8033094a061c4b6814f0e3a15fc0b482a510c61dac425876f075219e443782af04f214fa0c3c0a50d06129401c8033030e142c17783b707520c3c3fc852d084e0ac45c88cef01862b9a296d08321ae0ab4797450ba1023cb415690d4894b11740a780ee839f3fd492f900e830f3d8c7b782ad1dbd035e2f88638814b00e4019868305de142c204842f0f6609c405281870af6035c1568cad21a1035e003880b1e59029613882ef006600e41db83a90a160c3c2178683014a468c6419393010a498c06b81cf0ea509c6840880b20f9073e29f81cf04e212945734271824a0d6415690cc839f2ae45c8807502490296177803300720edc1d4850b081210bc3bb938b0e761fc43d9854b0a624fe46228245014a1c1c020827100b2304c04286f30a2a073c9ba867f228a116429f8e608a170ea4217840908871ddc4e541d59fd63fd4150900e8073142c12980390eda0914291884708861a843558748807300e412980330e9e02ce36492368073094c423888b0a1600cc452863702b605740a4852d0ac213f402280b305de1d8418783ab0d6600e43e486ab22f231dc0ea881d16b114b62968c8313921a7c431463787824adc31b48a59116142c01988a509fa02948be91a319060eac93186b301d609d47a0907c914b094c4238245078210bc204876112d2226643587448e53407c4039020803b00745a145d5a03a202c810450b8a160f0444588a50ba9158673c8baa8a17094c019833f06ee104a1a1c24102ae0d0a190c15b04810c7e0a0845c81af419c84782ad1e1902ee7b18f09024e41f2019c03301620c4c05d80d70ac205440a683b1063e1ca4190850b0d05158601983130162035c341803322a600f40588313253a117205dc03306261e9c1e18155081100ce0198abd006605340a882ef064a142c445403385de0c9444c83a912b600f40198add269a43646098a7f0c3a08842ea83228067256c01e82ef11320ea419280330e020ac462488470e8a1b5407785d50b0206b2019c3a9064a0ac401980ef0ac100ce05d84090b02249401940bb988a02ec298495b85de22641d4832512b6258c380845d0646211c3c38413151e1d1436a87b110d6246c2f48863085e1aac96045e98eee1fbc2f4875d10b213e434782131d19258e22e868292b70ea4158845d18912546158856091330f0444c837d1263104c129489985de0c94498803d111603bc26682530e020f04423838f0e8a1fa436a806f113124c622e888a8da7019422743db924a15d42b886c50da6173c1ed49258c72154c31d491b992631b2475c58122d51a0e3418c7c81d703ac69648c990da21ac27c48a582ba056c285488b98d6225463d48158f06254440a8296910b0f04441c25306f6104a419c8630d56028240ac01504e6447a3f0d17902d21aac3d9c7610f911dee077845d0142160441947398e7221ba06bc7a701ad1d4e7258b668ea319c4293474d9d6a1fe475c47478d121dec2514527a1ee1fe487c40d7a24e035a292c79926fa1cfc29389690a491ce67628807212e0d6c7cc471f90de19e41578709855a3caa33cd0d5100e434a338c7ff100e43ea326cc05170518b629886018f0628c4140829710a6019c3a286d70f624e0a2eac5a51016416c84082a121a9169665790d08ac32b2c62345318eee1fc43f68c450f66) (q (ReplayFast.packedGroup 6 0xb24024878306f628c4140829700ce019406e805727f200ac06283b704a646b4500823726010316016833f000a0b24024878314620dec140829700ce019402b93f90056005c00588071eee3e5c08c884b235a08fc0cc8aaf21a606fc7ed402b8f2a047c2ac8de31c1a37bc75783c9014e046401585a70189015e002802d067e0b24024837b0f060a5c0328067050228ec6e78dcd00ae047e3b0844e81bb0014016833f059201241bd8783052e002c13683bd077631149c0860080930014016833f00921d44123877d23561d84034808d07aa0e941d8825281034ed4431404980921d4203ec2151f210126016833f000a0124034c2470efa1d841aa91ab011a0b241ea82530752000c188800b00ce0194826827b089d0126016833f0ec200143be82c904d601f4136800b009603d41e187950a2a1aac93191b718722e246c28234805b037403480dd000a0bbc192905b00920a7416882cf076643dc79683d3005a23fc4588751085e27a47cc80810ab2158c31d85bb21dd02060298081037a08ec810404981ba0bbc192905b000a01243c18a3b06f60a5c79682fb023e167413890f70b760af443090ee80931d4406e90fb212e0bbc7598eb5000a1df48d581f50752000c024831100ce019417d855321e60c6422741f5910a00120dcc2d10ea103c60d68dec81bb00140fa81b90f060dec07883b902aa0edc14b827101b903c600281b906f628ec3c180f103ea0bbc1d98a3105020a5c17d82710b76201c84a8f2b1f2e46b491590e306be0c1a138c783052e18041f987f083eb03c400281b904e207d44f4842e84e3055421741f5800a06e41bd8a3b01e20f0414e82c9100e416484a8f2b1f2e27f43d288f7193a0bc487141b981e21d4209ed1ad14aa0a6a078c00501e2047e2cd82d123561df4123837b0502000c0dc800b0036019c316815505f6047c4298cbf0e8a492c3ae80130afa306421b92630ad22b4a08fcc450fe244b43e440f181e2001416891ab05de0edc1d48003062201943fc874d0812212c75b8571124903c600282d101e20dec1e0815502a21752078c40902aa001416888848067047c2114005806600142894047837e3f72019c047000a249c4a4803310b602943da87770f3203c2023c005129200cc023885b014a0b643c987991a9a1ed4078c4f90e7e4ac41294047800a011c132813d01e207d411ec0d305dd07d60198005014a1e7442d82650c6224a408782530fd21aca023c005006a0114019885b014a09943ce86390dfe17842f282dd008e2c1c01d823b04721abc0d581d901564614347842d0ce5049e4ac90b081e300cc00282dc80770d5c8004005800a00ec43740ab908e094a01dc005007610bc0ae8728807700cc01b803b000a10bc3a880ab10aa27ea055c75106ee1acc0558f9906ca4392055c8071f2e0d94871403b800a00ec21787510bca0df431c8bc10fe1015602a83591ece049c8494055a1c2049c7b8403b806600dc019803b067e0b54002873901563de47cc80551e5902ae19f82d5100e015c7cb8f7700ab046417783a704f100ee02a80ad01e20014019829d0156416c217875115021794213803b21dd02ae019800500aa201c05680ab01e30c9494e40ab853a416421787511502109c2f2803b21d90156002803300aa3e6414e909721ee1dcc86d890512ca02ac16a83251e5a036c2ce867d21de4c1421740ab853a425c87b877321b6242c4ab890511f2416c1c3842f015615643c740ab8c7616ec11e90ee80ab00cc01b805480af201c7954055800a00cc4038ec505de0e9c3594005806603340198055015600141778057055209c202bc05500ae4202055c033006f0ecc177400580660b6c02a8f091f16014c84082d7006e0bbc1d383130009015e3fc9082806f0b6c7848f8b05ae40dc0169081053a419c51180ab11ee3274158803680ab00cc16d82d700ae3cb486a81f5067e3de417783a707660ed402a827d0eee0bdc4fd80f104e643cc09390e50a021d9213ec03300ae0bbc1d383b306ce1aca02ac24900aa0a747cc811904fa1ddc8a885d32042008608c80a7047608e40de820300420a1213ecf99011a43ec1b4827d0f261e641ea427d95ca223c57441f580660b6c02b8f2d00aa0b5c82d802d21aa0a7417783a707660ed4189909703ea3e6414f90f301220aa45cb90fb11ee1dd41ae827c853f4394280835915c2186c67341f586b61aca034c1512041015e01982db05ae0a7417783a707660ed440587f9053e0cfc02b8055000a01a4078905d05de0e9c07890d7076a0ecc14e89fd11fa24fc811823b21ce06f4280844108f103c63bb85e522a101a614e82d705de0e9c1d983b510160cfc2048f7521a2415c3bb82f713f647ec2ea887708fa23dc11c894f1e864384101844109e5001619f87f900660a7407882a5047608e40de8203000a41747c48f610eee45440538119050a174c010c0ed117e22b2002c1ab037a09243fc8033053a00b44fe800511fe22c404085590c720a9c2f081f500d2447c006802113710a9e7bd81191f350a961348feb00ff27f447f88b1117a00b403f8f830ab218ec2ce8ed11eb103c6405829d0242415c00285d5037a08ea02bcf031dbe3ca479791fb0eee454447b87130ba622fc7758057014e3bf411c820301e20d94792429f8ff2202c01982ef076a0ecc1d382db05ae) (ReplayFast.packedGroup 6 0x10c42387450a2a1b2436785c90426148c74692b08247001428980cf01ae0ef419383150086001c26d812301de2f0462486390bca0ac2091c777131e1874659411d806e144a067c005000e144c1db80ce82371f2c3e386211b6104363d487670f8903b65e0863881b31ea406240d7800a001c28983a9019f2a1424881688193211c3e740c78f5209143b3866c8087010c4cc40c580761f12021c043000a001c3d480c5188a094c1d987c6818b0324021405580aa0492058d01f1026400204fc09f102e2044859409fa162204c878404384a6144c0028007013e02c41be804302822af412183bb064e0902021c007000a1ea4058837d0fda1dfc3f885511792027c05693bb0086090434140438142304c35580430b0902c600280070f52027c12980ad01de0bbc18a83a912a102b63b383270f8d027e00280070f5232443bb898f0fd6391c00280070eb64e8a01ac0ad006a027a056c0ad1e89027e7c7811d2161002e1248850800f104c00280070636027c00582df0016027c0528682815b3da40918f74813f001c00283150f5e012e01d87c68083399458288911635005600a879a8017094c0058512806b04a408d8f94801700143ad8477000f001401a82450ece027c003800b0e024be444486c90db61eac020849b0162006c02f80ec8083222436b86c9108e031c3b382d919d60d3427a851b2742122c9c783750b91002e01a8005000e031c0068035000a001c0638041013e0b6428d800b00b204fc04e858101ad00360ab815a800f104c003800d029e0b94341400d813e00341d680d8801b001c341852d0ffe04aa005c10f071600c2003c09f0a26027c0028035000e0ec406c4007981a1d9c19387c70e621e54710925305ae1a0c056852d04da012c006800b04f645f41de80070b7a2e2c06281cf046a08441c740c58b5604341c740b7963a223c58c40078e0e49944018753000e147c7ec409f800a00d43b38245033202dc02080cf04a6031438092f9108e222424586c90dae1b6c24d833301620b646758187028617ac2e48e932742197404f40b1908e02c4040c0410101061e4448041048a0b6404e83750bd641da05bc005006a1d9c12988890d924be438086db09361eac0cc80b7029e222c12d8012816f094c4358245016e1e4c27c40b7816e222a0a7c187029e41b20ccc035000a094c19387670e024be444486c90db6126a0add0b70ffe42ca0abc805102643e20a7c18705863c2205bc0b702b5052e19382ee8257434c384907e815b39846e682ad1d3501fe11e8cba806b00d4095807f197602b49ef851a825702b403f8cbb006a033c09b82dc815b104c05640ed992e1e22056c0d900fe32ec01a8005071602b416e93250b7e035e06b8803102e42da06bd0b1100a43d203fc035000a03b403f83b3025501fe06b807e8257222401d87ab0f8d03b606b80d981b200c206bc413006a03261d6825280d316fc26d403b8ec6464a01ac03508261a0a01ac03500d2201401c4035806a11740ab81d4806b03bc002845d01ae01a40ea80351006169201ac75b0ae600ec2c080c9006a25ac3bc81d281af398472482a11d35033e087838b0d65031602c80cf021e1aca01cc03920d9029615b906d26ee42ca03fc0d90d6500ee3ad8573007501a6841905d0542435a01dc14f0b0216cc06b40358b02471a010c0c5062100160028021006a01fc01d885b014a099416687610f9218940348579124d02c612d889c814f052c08c407f806a0084002824710b60294132803b059a1d843d9862504a601bc958403b800a008442d8a411a9a02c409583810f0e447a01ac021000a00d44938a410076216c05282cd0702205201dc021006a249c002812b10b500d60108005014e06640dc80ed004200d402280051a9a0e0422680b10af2447c03f805d00ce0bec2ca88250bda144c5ea803b160d06e600280ed014e00840958d4d03330b34052412b8f060e0417b40ab8696233a053c0a7000a03b4518802101560a041298a0104721b3480040ab81da008400283811a9a091c05282650ec22c7c3d980ab0afa094c42f883712d1049e16090b3214a0b14789411f80a2046615a90411e260af485940ed8042216a053c0210a2501a6198892f163d00b617f82b31d0500ae09581271e250086002802b06e61c9401682d1059e047c3d385790f06174c17b8305076a0ecc03f802120b643dc79680691ef23e641e980530406029c08c88f7117e03b203fc90304010086016800500560dcc08f878305ee0c141d983b50af2174c3d382cf05a20a743928807085e3ddc7958f9720b2014c08c802100fd048611d82691df9047e00281b90059037609083ec818b1df400180670da501a611c9020805b00140158373005a1e0c024c81505ed00b63a8802d000a00ac1b980030622005475f8049076e094a024c00500560dcc188800300ca46ac01683130e9a102442583da808f1fe4797402d800a00ac1b983bb077a14540ae840880570014016833f059200ac03480dd00920dec5188281008e0edc12991ad140208dc8104047805600140248a3b1e5a00b47bc833f059228c47cc811906f61e0c14b806500ce005c005828100d23ad48d6884b047e0664557804721a901a60158eb31d6a0014016833f05921df43ca86ab05de01a41bd828100af000c4258065073100ae002802d067e))))) (q (q (q (ReplayFast.packedGroup 6 0xb46028252805b00340038513005628c403080f5024e0fd2015c01b000e00340308005005a0b4c165813d0066144c129802b108e2f04444888d05ce197c65d4033800e00b4169800d0286027a016c01b000e00340308005007600cc289802d092a094c139915f19764cdc6328c0504c221ac0764033800a00ec00d800d005a1254425899904e6457c03f848a805b006c003800d00c2001416681691332211c43186a1171200b460c829a805b00ec39888a104b61f1a00dc007001a0e14052400d8036001c0068033059e00b2019c00700360034019802d805a00d6127878500ba000c09e883280670014003802d001a006c01582d300ba04f428982530d66211c4448bc1015622343d58015061900ae16582d30f521e0c2b687ed04e615b48d69295069200541868cba803700ac00d8033001a00b40038005077a0cb418a832702d61a0c01880b704c602ec15c807c8037003401980070f060a5c00d8281000a1ea41238cb30fda00ec52c40338066104c015803704a500ce00680050f52001c3c1802b0fda0b44016803b108e1f1c9dd83b3065a0484091402b8a2600e2006c02b000e220c006402b979a0036003802d006a01040068999082601741c080df235a47241a88cba801b00ac01a800c80570014020803500660d3408c802d000a1a0c5688069005500ce0038381000a1ea4016803319761d9c02180b68083001c0028287048e144c020808d00aa094a020c03b009100e6016800504a6048c0158069006500d601a8007005a00e44428bcd00730014003877d0eb6091c289804b011a0f5412940358072029c046800705a60b44002875b0efa00b4123879d07aa010401a8032814f00e4003800500971d6c024c7a9016900e600382d10a2500d601585bf0c7500b60028007009601240168155029a00d401c832d069a0eec05780c500cb05bc34140398efa1d6c001879f00ce1c1c2e18bfc806b0124016800706f605540a8901d1006408a016c005009601241a68007006a072c01c806501563124602802d023d019601a80050096001c12387a90f061fbc1278297002e006c06580d88073012400280350396012c1a680070f4200e405586b31892029c016c77d0eb6000c188879f00ca212c355802c806b001402480350162449c17040b1800e00143d4803b008500d6002804b00920d3400380b104a61a0c3e585bf0b6e00d405389cd0f5e0e3201ac7a90f061fac3e380350bd902c69c382528093012420980b0818b4be438083b70762301432682950d921b6c393849a816302c412940bba0ba3e241b1903a81632af40528049800e1e0c002804b00920dec6598297015e02c431083f281630014003837b07760c9c51d87a9111649f40b740af8f061ea41bd87ed19660edc30086210f950126003804b009200143d48cbb0ece144c05780b1016b010c12940b18f061fbc1278e40815f01240868cba80931e0c1c080488097033402580a58826266202ac03b07a9012e4cc8007000a1e0c3d4803b27461f1c06980430fde18842ca81630bda0b4c73340438f06091c0644039848e1ea43c18c450e561d0a01ac6770d124842003c043000e001405d804b099a222c02a8123006a02941e083c3065a0c9c3f487e70e9e0df4057806f10d602d44fc84da806b015405d84cd0096010c00280070f521d6c3bb803501920f0201ac007000a1ea43bb875b00aa012c05d888b099a010c01a834d007203243664035800e0014025898f0f521ddc3ad80bb00aa048c2668043006a03bc08e4035806a16040194055809602ec445800500aa0294058834d029a0902058c055014a012c05d888b0086001c00280b107760c9c1a140b18f521fa43f3874f07561b2436b80c70642140a052c0430176211c025888b000a001c3d480a5029e0c6c040801b00b2043c35987e70b05015605d804b1116001400387a90eee49f44c78a8500aa0c9c1d58cb3063e44b202ac007000a012c4c787a924fa18ac05d84cd018a1ddc3ad8043023a1ddc3ad87a90fd203bc495806f02c6160c65d404b800a001c3d4805501620cb402540c98fd219b2062c7a924fa034c5424055808602ec4238005000e02c406293af06fa1acc06480cd0246015416d93bb0476033a064c37d0f5205242f287ef0c721ddc5e040c58162010c05d8847000a001c064811b0246037416d81692776124418a83a7018a1aca08dc7a9075e0ed43e587c70e4e48446598677232103260038043017602c4002811b099a032435983bf062a0ac2091cb07112a2c62064c11b0fd20e9c29286390922032208dc7a9075e0ed408d411d938e1fba077c7e90fce0e0c0638cba816302c402180bb108e13340028007013e226412e40d7899a018a058c005000e1ea402580b1000a010c05d84db108e001c3d487c301ae226407686390fde1aac30f40ed899a1f944c040d78162035c02180070fd203b206bc005008602ec26680070eb61ddc3ce89c70c7102c6077815901ae02c2077c2e501af02ec2668005000e1ea43ad877724fa188433640cfa03a204480f40c584760d8205dc0d7000a144c05d832d116a001c3d487c70e5a124406783bd0e5e289205dc0050a26033c06b811d077a0c9c18a8043000e1ea409180c5024a1efc0778bc115a23124050805580aa02ea092c007000a263c3bb8cb3225a16542a586ab0f86) (ReplayFast.packedGroup 6 0x4ee4354803d14ce0342064c787007b01f402280110d5225343778ca5277243ac08c803d15822c0c58480650fae21a409d8aef023a130201ec07d008a0044354894d2772360c891801127721bbc65286a90e1a17cc03e8119021e03940f080450982047401e8209023603246bc411d9bda212c0d7841f08a9046603e80450dde00449dc90eb160e0044354894d2772037c03e810f03c2011437780110d521c342f993b92246039465884bd023235dc08dc5491b1e1eec696411980221aa44a6806f0dde448c37e91ad1bda212c0d78e9909fe1d7476092f1105e2f6c3304101820248b474840ad808a304203ec0110d52253403786ef277243ac891810f015a01f455a8a0f17462e94423874510d621b40098687122e19745cd878b08420dac0d38b750d2601e49db407d80221bbc8758ab900221aa44a68bb30dde0044354870d0be602b408783a3277225340378119108e01f489184c1122e095441b8a15175e01e45bc81f10e8904663c380ad821e1bbc00886a90e1a17cc4a693b921d6448c0568ba3174a17d45d6868d0a9217744c588f51d7a13b42778b9b021a2e1a087c6ef002232949dc80b4821b212c0d784310ad2116207ac1e5173d01f671388c500f903c60228b5880230044353815e81bf2ecc0228d82816b30440228b72815717fc91692a0813725bc4b88983227e026c2eb409f893200f2008c6ef22461a9c4a68711013e08a428780ab155e01bc0088b2918962da45a8850916c502ae37786a70e22027c891894d00de143c00882290e1a17cc05a8ab9161e037c56080ab0d362c7457580ed15e61f5c2a480c481572ae437786a70e2208a425380df158230e4414931301121a9c61c88350dde212c431878b0e2208a456081a322462c3c38685f3129a2c745758b150fae05f4078806b00f62b4407a8e6d01562bf207ac6a718721bbc3888a5315d62c7441a874b0a1e253403786fd097607cc69286670fe22b9c24984ef096503c634d8ce3231103be0f98d2481bf448c37786a70e2208a455c8b0f0d361c342f9894d094e12e456080dd093a3a74987808911de20f44838169101e1e2c29485650a922c5206ecc3924c620a4989808881b3212c431845122c2145a05ac6ef0d4e1c4404f9123129a01bc287801104521c342f980b501b21a6c06e8ca101be3a84076cdb31a2234ec276817d08c24bda06fc69b17e6306c2a48c2717d21f5c06240dd813e1bbc353871122462534037850f002202d406c807704521c342538c391096111443180dd1d82037c60d8b0d014e022432d82ef097630243be84a31cda33da06fc0770d4e30e406e884b10c61e2c414869b0be61bf4067824b231225c44bb913f062e29f4044865b05de12ec60482c70efa06842518c2f1cda063a06ec8291096498c20f808908aa1ba40bf81a11ce1036637786a70e2208a44a69123182a365c072920905de12ec6cf80c98146356205ac6ef0d4e1c4404f9123129a01bc287801104522ebc5d98bb900ee1a6c3eb88b91c71027e37786a70e2208cc05a809f019227fc35380d1929a032e037837e81931e1c25384c109ea032458b8ab50fee0192064c787098213d4353894d2246129c06480cb00ee1a9c4a6806f01a2078c06c81a500fe29bc1bf40d98dde1a9c3868205129a01bc523837e819f0e6c06740d18f0e0862065c06f0195033e3ed91868197283c1bf40c989821a9c2538ba31a92078c8bc84f510520f7c6b9409f808a2c8c04f80451571027e05a86ef0d4e1c343888233040a448c3c384a707460324065809f008a2e72065c045174103260228bae818f46d453e40c58dee032205ac0c5016a130437786a70e2208cc38685f3129a448c0578045018e038479880451b06363c6bb8d2d1a121bdc3eb85490d3603260d2884313a223544c186b7132d031e6c18b071b1e35dc3eb869b00ee38e205ac0b5018b2c8c02280bb86162d6a05ac6ef0d4e1c4411980af008a1bbc353870d0be625348918b071b06363c6bb87d70a921a6c03b80b51b1228ac41e926302f213c40b48d2d09a621043c581a5130e1adc91040b5808a2c1c6bb8077094e02c46968cb1034a12f4005807e8163011442588b710be35444148684815f2eac056c891177102ae50c8ae6814f07840d1807e814b2b0465a8afc813f11940d284c92271026e358865080b71a744eb805b0135017e6b08d670fae209a02dc05b00be455a046c0c31a95020634a817f038501fe34a92db02fe432a03ec6070ca501a6376865c80cb2bdc0228ab280bb363c6c48d771b060a2c6bd404b9a1239645ac40498572319a021c1e117ed010626b8ca8807b00b417a8d2e807330442768d2c805b0964016403796a2139c594403389ce13b45cc402d82c22fb2015c17f26b6323200dc5e3047d00366d091bf1b2d002e0f18d50800f1a2c0684005800e0034005800502820de41678034800b006c49880050036001c005803b001a094c4238379048e1ea43c187ef1132260200dc01b000e00340058379235600ac51884d9180a0192015c0370015006e003800d001600141648b8f0e6202b2005c007001a0014015802d003645c412b87270e6a144c01c8a3104a61f1c019800b066d00e68b8878500c2000c0404033826e1a941238643007a317401981af01e246b2019c1370d4a29546fc402d800e0034289802b1462)) (q (ReplayFast.packedGroup 6 0x3840929169011205fc0fc88e311ca200446583930a5236942c2806b00b21e7409689c50b423d4a00fc07d0c26006c09086eb0056129c17784bb097e007c6e48d61109a344200fcc1b0fae300c00f8be8824b00ec5a34121803601f40de89f100562dcc55c81a30c2604845d987b90c461bb4044806903362e540c08fd108c211b45ce929516f1048630985910fae37d40f28c4b174101f6064802b00360044253807d0f7244bc36f86ed01c202240bf8c17021f078429b40d5996a2be203ec01b019227c401580111626368460b80e524120bbc05184bb1ab500ae015807d0d2e2da2015c07d0036129c087822922aa1b2c48786df170a02245dc8d47091206940bf8695018603540fc802b1b3e238c233880118fa19443ce91ba821f01f406dc0111b5101f600d822922aa1b2c5c2808925aa1a9c03e89f10db24c7c034810f01b604940908b4516ba2d8c5a08185267104860378120824b4b542d581431d6104865918a15043d036e034801b04522e1404491550d96243c03e89f10db24c7c06d810f024205fc0de819b098a0edc3f88011024a14ac08d8fc5100a3f82092c13719d904860688baf173a2ecc43d8b90821f01a403e86d900de006c11491550d964c7c48786a725aa004408781251422087c590410f80d2006c11491550d96243c00880db176234dc68789331ab5036e03e8cf3003502364c986bd11a101f600d822922aa1b2c4878b85011201f404680db00d2043c0908af315d62c3c5578185145222ec4c6818d15f9043e00d822900d201f406d91550d96243c579810f15d504860088b1301b701f4008801b0d4e08a45c291550d96243c046806925aa1fec4328121024a030c34b80da826f3434699889b1ab1036e044819b16822d2c5a284eb0fb206143f98b510976036c7a7412599de34dc6878b610fb222ec3f98d5a824301f42538069011a006c11491550d96243c5c28089002206f40cd82ef097604840bf81bd024a01dc77780a107661462092cd0b1a6224cc6aa4121818605fc34a80d503f2343469984af11c5023600d822900d21a5c046807d22aa1b2c4878af315d62abc087c933018f312c57e408d803608a45c2806925aa188c34b819b00fa4554365890f0112004404680b116962d8c5a287d70fe6312c5a840b182fe4c7406d833506523ebc4068fa4811b004469b8b611a1e24cc6258d5a80fb006c17784bb00d208a45c2869722aa1b2c487808916462e845ce8611172901a6650801a80bb1514886401f90d2007a01ccf31135d006e05780450036363a016c62f2585007641e81370209006e00880af0ade0114253802d003635ec684801d0072047c87592c3275a1bb4317814880730114353830b02fa00e46c491e30c5e189c02280b51aee360c0f08534807304844148c39007100760228d7b021e007402e864123c601a402280b5011a2b6c0868ce880d31bf409d884b235a06bc2b8405d947204ea00ec0451af60c2c11991f5170a362400e86231b0628bc05a404b8a822c5a00dc0af005a01140088d0900361b648a18227170a36240c2805c803702bc01684c1021e14bc00880451af6030c26086fd094e0c2c034801d1b12478c31a801b008a35dc03b804a8037212c79881b70035007600e811c80d30c2c00880451af6030c2538069016236248f185f30c46030c0228d2d1b06342403e87d702fa260c0fc91df096a238a058c01d024a07e441488e3100229f2034c30b002201146bd86fd094e212c0db80691b1219048f1890122ad01a606186a7003a07e44718801018d012e0228d090096250a016c011015e0114058802d00d21a5c0a0822d275a4c446bd814998223624022863d0df235dc6968d830d26210c0d38c80828302bc058802d0d2e00442538127027702b4046c1e1008a2c1c51a8d2c805b0c2c057808d008a00b409d8d89020b20f4082413b808a444c3768d88805b02bc058813b008a129c01684bd196100b6022802d1d3a304201cc045016a00e474e413d89da3a7209dc0af0022023436c9143044e2e1418580451b1201140bf805c824f01146bd408d8616004405780450276049c0468d89020b1a9c00886ed0209023600880af0276049c253817f023a023209dc045105220f40328d88824f02bc02281271b1204de8f1880f025715d40b44127816202bc253808d024e0496022812502d21e74094cc6b08ce34b2093c0c3021d0496022802b034a34b2046c0af008a00446bd406594fa2654474817f008a129c1ef81f903c632c425e808d00c90476022850c8163047418580af0162212c353885f1052498c02284a71b1204860229313182102c635380af094e0c2c93180450162362208fd0eb0d8a08b498886a70dfa46b46f681af159a4aa208dc53d223205a2087c425160d03464348ba0803b1924022817f0039032e90480e1225d03260088bb0815707448d2407d8186237c4be81f91aa632f201ec1e11469004e03b8d9280231bbc00890eb2772004c03e8019808a2c1a009c07d008a00449dc86a9129a004c01e8a6d0195004e064803d00fa011400886a9129a01bc3778f052772448c423810f01ca32c4068874500260954214811b003202ac51b837e8033211c3a2886d10d61b5403786a90dfa0dfc00c87370aae128c0e983a70511046e0228218823306bc163845681a301f402291230022) (q (ReplayFast.packedGroup 6 0x2d4c27a8da31cee019200fcc1f008a012a00ec84f0019006e35384c70019004e0068a15142e0dfa006c0110036003400e801323ea2e14044801f00d236a401586271a2e0e246d9402b803a004400d800d0026007c0348da9170a022401581e1163a0f6468b402b80560034613401f8036003400f8011003a004c006802b094e36a46138b1d1b9236cc3348d9e803f27c46cf4013803a0034015801b0022129c118801f006e2c7411782311b52309c5b480c30dd607840ff88e51196238c5be85590346134403b8013185e0224406880502f211a42318ee71dd20e749d1401f803608c4117801d001a00ac253801f184e2c740f08dc91436237c0898b691b3e032c6d9401f801a036a00ecbb9001b129c00f801d003601f45c28089014a003402e91f500d200cc02f862705de12ec04c8d1116c635840c28a3910d2139c5148d3b1d16263204cc7d70eb202640c288c080bf2abc5758a39030a2bcc514898d128246a4063400d80fa47d4253800d003e00cc00e806900362e1404480a5161e189c37580111b2e34343eb818505de12ec02f884d0fe62d7451c8d32814b006c03e8b85011247d400f8069003a00340158c15014a189c5f48389183501f600f80b103c201f400d850f046208bc034801d0dd600cc2538aaf15d61a6c0d1884d1d9601740be8e3d25b22bf427684ef011211b403584bb15e62b9c0778ad08163006c11880a5806600ac560407d803608c4019800d161d01760f0843e803b00cc00f801b0d4e004425380a50192078400e8b1304622a64044805d153208c48fa86270be62d846d08a390a9234dc3dd8a6901d233ba02ec13d2626029c414807b0a3230e41dc8c52803b007c06480a5006600ac00d86a70022129c25c801d011218f4349805d23ea01f45b091ed0df22c4c2e68d371ab6189c42181a710d2277c6d0407d81ba32d409e8d1a80bb08bc11880d5155900ce00f801b094e02c401980c30c1a01740f08a1b11c6200403e80bf170a022426886e7167e034205fc01f094e01f402e81e10066286c46f8113256a28d405880c3001a006c008822f017e0344044801b0d4e00445a58b4105de30e406c84bb136a1dc400785b081a339cc5a240bf83c2286c4718b7d120e28d430680c30dd6045c27b86a700ee1a6c0d184d103924b64044817902fa1bb423484630b6211ec9a585291db627042b5407d803e00cc05880c3022e003400d84f7097e0074044852b00fa08bc05f405d816200cc306801f018600ac00d84a700ba2e1404484d100d22ca45f4926f147220a45f992810ff2039202ec0330162007c006802b00360044253822f0a1e00dc59480c3022e01dc268808923c611a423186351dc23b7443f8ee911523b5c1a98be5102620343f18ee524fa3b9a01bc01b045e13dc25f801d017d00ce058801f003600442538037170a022401980c900d207845b08d0f147245d402e8d36819300ac0088c16806f02c400f800d0056006c008822f006e02240828b61182e068c687817d185e2354089930f18961732058c01f001a006c35384a701622e1404480a50192078451a8d33187220a44708b5d0caa10ac51c40c9801a00ac60a40b1803e0034015801b094e08bc0528c1503c2286c46f811316ba2cdc00d82ef09763562052c00d0022365203ecb850036004425f811b061100de00d822f003e00445b08033805600442538077014e305a00fc00d0056006c008801f006600dc5d78bb1170a02248fa8ab916462dcc313811f17662e741778843034e0edc0b34037806e004400d801f00662ec45c2808923ea2ae43138bb30fae0bbc97984bf03022e5201bc00d175d00ce00f801b04622ae200fc0c9006e006c00f8b85011247d42f9800d0056129c5d78b2316e649bc41486e7131a250417784bb097e03445d091ed00662e540f2848d078e2e7201bc0c90036007c8aa86df170a0224006802b094e2ebc5b9807703460bbc25d84bf17422e546318181218e0fdc738401f8036003401586a7094e2ebc03e8b730d360bbc25d84bf17422e5427381e51322318c6148b9d078a03645c8400d814a19a45c291f5006e003400f801b13e21a9c5578b150fae02c45758a3915e61fcc06340a5801a007c00d89f1045e2aba01bc00d003627c455c400d814a007c015801b0022129c01b8b850cd2003409081e11b9228d45b18d3b07c247b2090c02b006e19a4052801b003e2e148fa86a71652306c3eb80b117d228e45f980e58fe6312c601400d970a12848fa85f30cd2156460b8b61001a078457887d702f22b640d84037814a007c00d89f100561a9c00884a7045e2d8459482ef0186184c6e484bb16c600dc897854b0c4645a47be40b195e210ac0b4885f0b023842052c01f0df200ac00d8011176201f48fa8b8522aa19a42f980890dbe2dcc5d9863d0b2203943eb932313120bbc25d80d117420794360407d803608bc591401f80fa007c33480a480fb006c090801f170a022403e81bd13e20044034819b0161007e03e81210dd6006c4f8802b094e007c09287b9225e1bb4070808902fe043c5604125803e029600d812100fa27c4375802b094e2c5456085f90fae07840528aeb1d9605f443e828303f90296015801b094e12e400e80a5011101662f991e30111007e00d812100fa27c43538011094e030c00f87b9225e49e42a586230dda) (ReplayFast.packedGroup 6 0xf947e98e4d0e66032c0328bbd0946037442b83b7072e100202fc84923a500460c1800980be01141978009151e0042030c46d00ea3bc2001c06122e2000c704401180da01a40088705016e035c44786991a8e186c5bf89d081af004438280b700d201b40be80d700121c0c0db8f311096038422c8e7b006203c494a888f073612a46cf40f1816e1a0c01b803508da01d40cd8ef081af01a4008806d0e0a02dc04ac88f00fb35b430d863280db002472640699c96017e0048a8e802300443c3805f044a2d5202fc0090e0a007602280db000a163c2568d50802301141978225001200442a689eb251a392c3f882251c9a223c6ea8d4708c2405a008c0111c960024726888f1a8e1ad46b640118012089484e82250e1e228c06e8511077227ca004c7050022007411d80e5110e4bfc4238705008a1b945ac8d51027a048c34c81e3034a29dc30d91dd135226ac27885cb227e2df4731839302fe19449708069185e070c3aa806d001101560228d76803b04ec078807d0022211c00e84f11cc50076022801d1a5a06940bf80551af6183c304892113764cd46bb8529105202540944055808a015430a86031aee31fc72f405581a605fc0228705003a34b40d2800b14f613344dd9335105204a40b4917904b60ed402f81370f2619dc65d80d700aa10d48a8401d84c23014500854310da03ec07e93bf003904f60228d2c8277004407240f1802203c209bc00b1be101a60bd806881cb0114197407d808a0044658407b9a8e119c63e403b878a0392008c2ef0076186c008800b108e104c3c384f50e8a26f43e88a510a26008c04486db10d60e4434892bd135226ac4d889ad227e241c46689c300f629f4414917902d2441c35587770f6608748b88459024d01ee5978a0b20ee2d7406a878d00f22d8440c856b026a1ef429480bd016500ee008870505de26f409b869900161b9442384f502761d1497680230112078c36489f715a205fc83b8b0f0f1a185403d84d500fa276c49086f516262c545798529017a296401d8e348277002c3c38afd044a145209bc00b0a2a089455740118e0a0042055c6a3015504b63498cf0824f002c636406983ce01a2092c403057504860058c72823f1aac25540238016008a08ec00d0a29046e0058b34820b211432d40ef80160d1a072c00b0865037600584c481b7002c26040d980162f0a06ac3a102ed034632381a8819721248c140978c8a025a032c3ef04dd012e439830280231b9417780cb0ea602dc447861b23b226a44d5913f120e2df40258d47034a38fc63e825b0022002c0b484370f3a05e46178d9e8097223c93189bd01121a0c53e804b10520192065c2251011032626c8293036a487a063c00b0a2502fe4478d468163002c28a40a59b1e01145dc409989c2139c5f84011905220f4008407d8bfa25846fe91d880d30f340b6400b80160034650825280cb30e43558d9e80bf20ec95d400b8016011427b800d0ac1002e650800d099a29ec423800b2776211c0058e2b230900ae3a0884701ae20ec8c2401f973a2de471f8ab8801732840068d8d0016007c1398d50803f11f4261800b00560034253805f046e31ac5ac8bab016a1b949318d8902fe007c74e80a7021e172c271806b00ea03844d48ce9160e47741d5816480bf002c015805d803a150a025c07b0c2a1e3461840378c821a841cc401d980a28c4500400b801a36345ac88470056129c0948d2d1756069427a8d89003a48bc0054033907a064a015cca1001a36340158033006e003402584cd1cc609cc94a81691aa220ec02e404b806600ac1719238806f20f43508c2a806700ac006827300be29cc53a8b571a9e1e4c3ce879907aa2b546ba804b006e00cc6738c0f1302068c50c8d8080bf00ac139800d0f261e743cc9263099a3544731803700bb012c3568b59001a129c2b0801f11be172c08989a917ce477430a8c068097018c74b806e806f13344648260806720dc911402b994200340158033108e05a441484f51b0e48bc0068d4f16ae129c3428ba8806700ac0068a7514e64df2015cca10056211c9178d50805700ac5ac84f5001a129c01988291cc61a142b0403389ea0034253881b1a5a398c2b081a5003e078c03f88df11c6172c0898801135249541c992bd0abe301a015cb5909ea003401588290ac2129c0f183df1cc500ae27a800d094e45e440d8e630ac219dc00f85cb13524af45808d71086a35ba00fc1e3150d006e00d8d8c803b32344d98a86803701145db401194fa0222006c00d00222a3a009c74b25650046650800d151e003400d8011045a43ac01686c9122e222412a847f0f9210ac934401180361aa40098045001a004437e84a7003a080c0f08847122e13d412a847f106e049c0158033162e007c5388a6f14364a3c46f92f911120f5408986d7179e460a019c255105207840228b07008a286c47188010dce35da015c25504061e440159279225e1f7c3f4810b1d1a257a015c847008a01bc01589ed26f500ae6e480de803b006c0098045001a095421586751821006e01580130036011400684a716b239dc989401b8036004c0228c11044e007200dc00d0036080c38a401b803600ae0098045001a13d46c4401b8056004c022800d094e02d45ac8b07122e1e1c00d817f1aa234b408e81e3034a1e7409488d88057004c022800d0022)))) (q (q (ReplayFast.packedGroup 6 0x29c5f884e319a1029e26f8604812b210c14740938d2a05fc0498095014d03ee1d08aba81f335a46dd8d431a2a24cc5b340f789d6193a03fcb230d3201fa079c00501e335a42568d1481df35a467f84dd1a8503ae1cb83a115c9029e5608bf317ca01d40d289a32596071a04acea509de09fa049cd471a0603ac613408b9186322a041c44b199501fe5ce8ab917722e4435c8b2280fb2da45a08aaf16ba04045b1406d80a606bc6ff8037109620e4368845914aa11aa034c10b0f41014e1f18576806f212c01b8458800300bc2678001083500ee4da877100a60762000c02f000201b4034803b010a208c0f18e4d017e12b426f9255010601fc4768869163a172c50d8da8807701a4036803b1c9a02fc28e8e4a807701a4036802f107a13c4082884105de049c12d8de10e0a02fc725868309be495423388ef15ae24d40bc803b089101b60179263111e345c25680011b521c14177806900da06bc350884b10c604142228641217a2c741748dc90062391473680f920d101b601792630dca393472587fd0c66183c6d4400180022a3c036841a80f3068c46e406d80022a3c03c800100da00bc3728e4d095a01f405f84df24aa069c0418113220621a44d381791342395203ec07d005e1a8461c808b109601f40d7802f020a01e4000806d0e0a396c2da803101f239b4899407d800201e40368a8f0dca393472587fd00f9022e23989b518a101e60008009151e035a000c02f05de498c000406d80da01e4382808a80db01b485e82ee80ff002406b822b0e0a02fc1e381a7200e440c22f817919b61a0a03cc02f167201b6382806d00f201fc045ca8f016d01fe03f888f151e35b203fca8f0dca1c147268e4b095a18cc76586030c2a138c7228e5b17a600c2036c02f0e0a01b427a80b680db01b41774001800219043508539107a19640b48105220e4bc44f7812680f300bc0048c0300f2029c50f8a1d1dda035a03cc02f001213d406b40578a66196408f862b106a022a029c0170b8100be03f80890d22014c017807907de1e1c02b8e4b147239ec03d40578d22015a03fc089005e014c03f882900f206141f78a8f012a37b405f81a7111e35b42568092812b014c1f78a8f005e025472540ed8a2a14641d480dc80ff061478a40798112014c0c2802f00121b9406b861b0f0e4af42ec8c0280a7014c03c406582f6229a029c0650f0e019473d802f01121a44029807b80121c1406b803114c602fa029c05307ba0196032807980122fa45228a4300a606f401780890d22393494b86871466186c8b78d0480cb39bc03d8065005e0224348807919c2298c691407980f601940f0802f011201e4669861b0b5101ee02986870016384c032802f01121c14018841b00f3385c08989a712750196029800901ae002450e8a1f09f638ac3df405380a600bc044869100ca015e02b861b23b9019603c8b4480af26ac5be89a90b96269c08981e102fe068c9048beb25c1014e004807917d100be017878700a61c1405b4053805e1e1c04480f1030a015c34880090e0a035c029806514d200c44478d47034e13a42cc910307fa101c20880ee80cb002406b86911c9637844478d4700f6118466693350f9a168c30186151b5203b45e98d9e80a70224078805700ca392c447807f094e014a03fc00901ae068c0f08705030a1a44372917500fe38f498988e30b9611b4414880113521a0c1c991dd105a157c6cf40f180ae00bc3c38e4c81df08ac8038fe91c0e3ea2075c4e904a1015e01787870e0a02dc74f805681cb36cc07b8d9e80af00bc0058c330112039402b888f01d61e1c02b807b834e223c3488e4b1a0613a48b78ea51c86185403d8db3239e367a075c7871a8d0396017878700d1035e4478c2680af0f5c95191d1109603bc5bb86810236015c431409389be440a017c093151e00ba053c00917d207145944093801600bc044869105de01e4049938700121a1c4fa8ac113ee2b9c579916f0c06185458a8cf9161d01e600580090e0a145411a80538eae1452017c41b011201e4034888f0d221b940178e4d030a3a9c325882911be172c6f69107022626a492a92bd15ea18541158f011a6900be034888f0d221b940ed8e4d095a3a9c32588291056237c47185cb022620044d49255234e4af430a80d71c7a029c087846d005e014c459911081af2d342fd8b5e80d3223c034407985de1c1405b806d80164d7a034c009184d019611581af033a19540b891f680570e841cd8c3e801300243c380648013002400880451aa1007603c8a0c8013002423e80110e0a00740058d3d00090026382801108fa007401580850011019600880e480571c14008847d003a01940088705001600147d88009008a01a43578a7b022e002c382832f108e41dc8bc802b1782481c13088890e2e20dc4af86ad07824d8c44580eb04ba1ed41cd827506724192034c0450022362402a89151362233430b80090d5e1c140058005002206ac022832f22f200ac41486ad13760e6c0fb406580221c14005800500120114583847d008a34f425686af1a1229ec079401180122cac008405189ba040a008c0090b5601ac38d8179002208840d586e51296086c0ef80e10a2a1464253839103fa2394465861b02650046004871b0b5600fc3578011117608840d587030e0a02dc4918189144200c434180511d3e) (ReplayFast.packedGroup 6 0x4401780011a2a350c54e8aa11ad236ec8d489470ba2443452f8c22805f2a3c08d4023976e29ac5b3401f803e000a010c7931ca5007e006936c80271abc4258ded235a314422c89b505a646da008c0030766132a007c9bd151d000e03f8003001e2de45688013045e08a45978bc7003e0044624401f801a4e1a008cb0d18de007c63e8adb0021007e2298c6122462c92009c00f0006004c02e86828027003c001807f046a1a1c341400f800601fc5bc8ad118ae003c006822f04522cbc5e38013270e3122009cb0d1cfe31bc008d12318e1003e63d86830f0e0002001c003001a003c9c3807f045208bc37e801f0022004c0118ac117ca309c3538ca7109601d43ec88290042300c43484e5005e02248929263081e2fa423684ad1e3500be374817f14fa39c43e9898c804301d435384451096218c65383a117ca1bf402980b1107e3b045f486ed23c6103c010817d08da067c2f98f1d1e0e236c1b28d38804701fc00f8003045e08a4006800f270e004400986fd0d4e329c4258863088a20a401188e101121904376926323c6103c08280210be63024425886324c6327c03a9387099600dc1c881b3005e038c6ef9208805f01d46818ccb02fa11b40308f1d032e21fc99d84431e45008e653882903462c7457387d909de4a1447688f111ea44fc4c489e514fa0224376926323c62bac2f9846d1c02198c332869b11022c3c35d87b90bae2c52009caaf16522da45a086a703c22b6c5b09123129a01f2008c22900ce19ec429801310c5003e03f8003001a007c0118011270e08a40074011801a4e1c11782290021008e03f8003045208bc37e86a7108e09540118862801f003c117822900221a9c37e84670126022432080fd18aa00bc0188be5271a309a018c07508ce0784076930f11de2df471d81c10cca05f4041402f95822c748bb8ae680232d2c5948aaf16d201ec5a0400f97e62bcc669807500b1000e001807f001e08d4017884b036e116402e801f00221d4c05b80751ad236ec1d0803b0016498c9c38089006200d40bf87d909ca3bd47999379087500ee11a80111a2a03cc0be846d0a1e3f046fb8f10800701fc0078235005e38dc001402f80fe007c0078235005e00445b38d43163235a403a8467074200ec6dd84e108ce429c78e83a9006a0144018403b95422a74547874f20ee294405080ef1e3900be00887871c6e03243a980311a8633146dd400f811601fc110801f0d5e00bc0d78ded235a01a4032938718a2002c01d91411042316c3b8864503b2003c2bd81ad0d861c62032c001035e212c35780b7044200c40758bf500da00140799397011218f43748d691b76308c54d8a9f03c621a43ec86bf05d21be495a80a301c60dbc2e5897b11e223d417682eb0906030479d89e50a420dc444082770cde019444f406d8a1e0252034cded09760f7471b8a3900d201b2017c08b00fe088400f802f075238dc0008d691b76350c6118869013244344768cc7190a031c68a402f811602dc03f8221003e00bc06b8c22805f00c40178dbb1a8601ee3ec811e805f00bc05f807b010a1994726845f12a9022e43b807f0442007c27b878700de1a1c27d87bf00024e1c00280eb01e2029c58c8d4309ea022431e86e90116078c61191db0df6225c67f88ed11e239fc4f3827501c63cec1ca836d24ee1f5424282eb0b2625ea045c78714b62974715401f81b21a9c045884b10c61e2c006938700fe08a4117801f16462ae45dc8b73172201d40d192a709de23c410588cb175e4ae489186131761022e03f80d9045208bc00f8b2302060ea455c8bb901162e72081c00d0a25036608d801f80fe211c0379387003e08a435388630026211c00f86a710c6095403f8229045e1c04011c1bb0045007e03f806f003e1a1c02e823480df002c547401f908e01bc54784f101122c8c5db86e1003d0146233805080df4e1c03f88310f7e13ec3578847151e1d3c20988370daa21b43e487770fde47140e680d909f1004e353844523de107460280130dae1f24037810b225103f641e84f102d2212495640598346038c90488ef11e22df4465808100b24ae2001c703036e00dc425845923ee000c79840fb8d56017a07bc8490d56393a076c4e909da340a053c0a71802029c66f84e91a4102c645592dd23a1025622c8e891d0e0e62045cb73126e2e42033d1ef10da1b5c36a8c0510a61c046e88a3108761e0c1cc80670fde1c2c2f64023951e38ac27a802280ff040c03f809501622f1407b8515001603b44f9800d006200043a980b700ea36ec0458c2281ef02c428a800d0235022e27780e31dfe022c7c240b180fe02c420e407f823a040c03f8ac3017e350a03fc0fb00fe2b0c04a875308ce03dc1d48fff074202da07bc4672022193c07b84e119bd03ee03f8ac3012a3b243a98467202203ec0648dc11fe503ee07d84eb09da2f8a07dcca3184901fe561809501fa000403f83a91646119c7ff888f01f503f656180951d9201fc01786410d42392c2338e2f18aa3fcc13a8030812b025419180fd15861a0a04ac11d0d5e02540d7865523aa212c28a84bb187203b401a8ff88237043c5db409582361454253800b097600046a18a9d154234546b4845f151e297c6dd80951845047e27589192219046e5db8ac3021f223c5dc41038646146207ec00d0a3502564348094814f)) (q (ReplayFast.packedGroup 6 0x15bc6bd8b070186164400583fb130a262c4bf88cd0b5e2034098400b81c2039c67480390131000e022883d1a121bb4353800d08fa03bc58384ad00061ee44a68d77001602ec231846900ee3b7c0618d7a80171a9c4a686ed0f7211f441e8d09106a2e140068ca50156002c008884b063a0762008c47d1a12027c1f390bf078e34b2005c6ed001a06bc0e6809f07ce11ec70190cd009e12c2001c045107a3424256847d01de00c441a883923c61bb45c286410d4e003437e800b194a0054013801100c2014400180f725e218d40d781cd011e005a008c00d08fa011441e8d09095a002c3768ca5002a009c42b91e3170a190435386fd0e62004404b80250232073404f8fd50b8a42fa013d1ad013e438c40390e4804b00c437686fd00a61904353885711ce08fc0688195082d004600a86ed00163294022883d1a1212b423e88351072478c32086a7001a1bf401288570022239c11f879f01a2155c1f5825f013e439c3fc90e48023003423e8045107a342425686ed194a009441a91e3170a06bc0e6809f07ce11ec0088fd521ce15d40488795100a3daa00ac6ed00163294022883d1a1212b423e80ef23c62e14320800d0dfa00543d480870c6a00942ba82f311cd00968d6809f21ce1ffc8714015806220d441c91e30dda2e1432086a70dfa1f1402885b901461c62005c045107a3424256847d01de20d441c91e3170a190437e82330016005401287a927461fac3c0877f016e083c8ab4025906a11f400a80bb160e00c441c91e3170a1904353800d0dfa009403987c500a2448c05b8d7700b6083c03b92f10075009641a847d002a20f43768b850c82003437e87ad233600dc3d7820f004e00943ff90c52132121c873402781762c1c8f18641001a1bf442b88e700b6036c6bb40158f5621d2005c045017620f468484ad08fa03bc58381e3106a003401388750f62002c891856f0bb619c4293879d18d5002e013883508fa21d43d886db008a20f468480bb01de2e1411984ad160e00c437686a7001a35dc03b8047002a275c91a800a808f011c7964027808a02ec41e8d09095a11f40778b07006220d441c91e3001a009c0508d770c6a01dc2cb807300a2016c79687f9100e3cbc3bb8f2a814305f42568835107a20a437686a7001a1bf4891856f042e02e478f833f124e238c12681d7072224b420c88c7252a118406e402788fa03bc5c28233008a20f468484ad006220d441c91e30dda190400686fd0dba07ac0f4820f07d6009c07d805111ce028440988070ffe42d424080d321f5028629390c10f6a426a013c47d01de20f48f18635004e30d46834027808a11f40778b071aee02ec03b91e30c6a20f4684817d095a00c4376800d0dfa173c223853b004e029c0548fdd1de6201c05082db1fb502a6022883d1a1212b423e80ef001a249c04287b5008202a40be80bf216d029e01888351072029c2aa805081df20d441e91e30dda2e1432086a7001a1bf4875911302be189c0ae815300f627249a587191d86161c4938589195503b606187d70e4220346c5403d807a44340d3820681d70e7c1d08b0681c71bac061845b081605e44be846e802f10540088e69274a11cc00b817323cd004600883fe80c720ec03140dd808a2bbc5a48d2b199e033c3ed8d271d8e448c694403b80763cba02ec03100b9036e03b866a81b311c4022862881af02d46c48bab1b0601545ac817f093d034e1bb82f6819328a490285ac80b71bb402d401d8c32007202ac055175d031e02b81688183004c68c8c6a817f2cf455540b78b7a44f2058c691167617da000c00101b502a67f1880d1f8d029e039823e814707340654099a6420bba04ac12105dd024e19d82ee81170cf4177408993960bba043c7c105dd021617e82ee81070c04177407fa3c62e1440788d304660644964405fa2461a9c00686fd0c461ee43349279225e152c3628109042645a4622863f00be4e8c3ce82f70782249a03ec6f9108606945988c2e80f70d0417740798aba156c09a400b80160d3a039c00b1665018e005806280e3002c83b406f8016021a036c00b256101a6005929280cf002c749406580160f42030c00b08410176005837e80b3002c94740578016257a029c00b0bcd01460058742804f002c013403b8ffe3caa01bc64502e900d625b91850335000600080dc8063004c017ca79008a2852008c01105f1008e36485c68017002c009c00105dd002e53d8045142d000600081170026129c006800b097600c401b80351b76308c5db8a9d1542345454d8a9f1ad20784273802f0ea621a4765802302fa4c3c0d186eb0f46022447688ef18c600ec2e58cc716fa0f2c6ce81f9091e1a6c05481c300e601c201bc037000100ee06986f100ad00de112909c806b00c400984bb001a00d2018c06f002500be85e8000803f44fc2e592e10b3e0e4a009d35f000100461ff8125080a0fc47d9400fa4063a02001c6a323464d2c5fc93028003000c4de801f0006003c0088013005e00045db8d15163235a46dd8b6710d205f442592951b3a01dc34d8031184606dc3b4845519fe0f1427281dd128a331c5be89dd038619bc3ec888080632cdc88e8078800300bc0088000802700440078003035e004a000c001021d00be20e800f80060ecc017800f099600c401ac001023500c607c8bb6801f003c001402f951e) (q (ReplayFast.packedGroup 6 0x1d3c435805d00261334000800b0f0e001444a8d510db61b5436487d1108e1c040f280070a0a1a8403480590d66397c93684e30c0603a40d08e190419002e3ae8064800f004c0028e6300ba133444a874f000e01c46bb400780020014009805d099a211c30a93bb0dc220a43c388951aa22d644888e5d19d2018c684400182d2004c002805d099a002c731889500021d3c43584130f621e1c3c5806500ce01843af8007001330440048baa800f22546bb861500ba222c3488d5110ce001c95e84fd135626c40598023120e23344e780bd047a18e400c87e90056007403c8e2280171d3c36488470a0a01b40c94007a57a269c08986e300ba079492a80b11a5a360c6f687e916b2244435940058026017400d40018e9e21ac20987b10f0e2a3c009805d0002001400d8d3d139e01140048007108e02d46a8825d0066398c34880c70dca1f943f38e5f0d66180c27180e9273a38745034007800e078c021400781ea2daa001c253008a1a9c0018d8900162c1c0af8d7b001e00b43179143017602b437d81e10346001c00680e1002a4c3c00b88d7010201ac01280bd0021005e022801f10fa363a00ac8ed11de172c5be92e1010202f40358011921a058a006c003008a002c58386a702be003c0069143015a00b405d8d7b241223c44c48d8f07f6037a003c003008a002c58386a702be003c006802d0176450c05681a31b1205fc98891130d8a18bc6bd86fd0fe20104008802100d6009405e8163019a001c2948c8307261f344c68113241200541338c6705723eea00ac6a70c5e009405e8163019a057c0b48ca70f2e0c4400b40078e0e001c00a402583c21a540bf92e1134a238c29488010e0e29f434491b48043068c0f0869502fe01140e188d51b1e037c67481131d21005e0d1817f008a058c00a852919064bd43e68f811f76012477c40158346011400a8c670042005c3e69087055a3ce2010cccd1eca0ab477440178b4e168c87f90891e7e052c1519062802b3e847cf85a31e8d00460d181e10df61a542ac863d01c204fc1e7920912a623b447788f10a8e153c00f89791312045435d88790bbe0392006d1130d8e4c440069279225e03fc09c81450c7e324448e8926801f0114353800b160e057c6bd80031b1200346bb86930a56003c9d686270db202ec38680ad02fe0e4c36381e1034626344ca89a502260c5c05e92090102038403585ed02c617bc2a88e67121a1e54044400f808a000c6c486a700162c1c0af8d7b0dd20294295860b01be44c42a487d7130e22bc48388070259002e02280031b1218f4353800b017605fc34a80a5001e35dc30c80111af6253406b80df019e15243eb8ce900fa34b4425876910be31ac414809b0819003e052802f008a000c6c4800b01761a540bf8117001a448c6bd86130186005c06f80ed0fae02b400a8829001e29f4740927f101a26344c981df03c614a498a89831196354467491df26c2024c2a3806b00ea012c40f858b00c231aa00ac0df0b2205fc3748045002a008404081a5194e34b2010c0c30c26235c46d897f119616bc4069360802b0114035807518d61e744cf858d002a162a00bc66900be08ca005c0a5008a000c6c48025022e1a9c01780270016088c6528675244e3ac492e86ef007e1fec03781070139002e02280271aee186401780031b120094353800d015a002c6bd80c3002e2b6c06a817919d231ac01080c11ba60254014882917de3532014c095010a015a005c00b0159009e02281170d4e448c0138d7b0d8e184c34b80ad01da2b6c06f8ce916f644a4311854b24f231ac8b4837d01d63db2012c0451a1200946bb91231af6030c30981850dd2045c00186a71b1e00a411181ab1d62017c76a80e101be31ac1fd80eb13162334097806b24b900a601386c7008a363c8918d7b0186184c08b80ad03c203b40fd80df11ca2dec89488cb18d603840758130804f01146c791231af6184c65287b9015a03b406f4025830a01140128d7b0dde3294056800b1b1d009630c801781861bac0f78a290a560232007c0c30d2a003a008c0c30656203406440038dda1a9c00189bf23c62e1400680112226057c0ae8153139201ea008c6a70dda000c4ec89bf009a478c008894d259100460228b8500060044056822301762c1c37686a7137e27640bc91e3002b14a42f986a701be00540958054802b011434d80770a92159c42f897710960c5c69681a5185d004637686a7137e27648f18b850c82003437e8045040608cc03f8ded00621974684818b039a448c4a685390b7216ec01a8105019605a41f480730f3e0fe416b808b124e1fc4088804101b2020c04f8f9c8007478c2f986ed008a20f46848003194a43ac58380a5016a002c6bd80e315b6037c67487b9021a00f4696400b83c21a9c0229123129a35dc06f828d0202069c674810d1a59000e0528045107a342405d817d0006354401891e30dda2e1435386fd0016037c3dc8627129a35dc58382331af6118c234807703da030c2c38ed91dce195c3fc880716223ba43bb8052801720f402280bb00063544684883523c617cc5c286ed0d4e00343eb80111aee1a6c2a480c51a5a002c0af822702ba051c0a98d7b016a01ec148829919d22f845fd400b808a02ec34d8b07046601dc0058e38802320f402280031aa220d48f185f30dda003489191130052) (ReplayFast.packedGroup 1 0x2017400980028003004c0004003800602ba000c253000a225400980090826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37264 : (runProg 6 (evenMask 217) (s37264,get4 s37264 0) p37264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h56 h62 h64 h78 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z2847 56),(R Z7334 u16 16),(R u1 Z3 1)⟩,⟨(R Z697 u16 16),Z4084,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1316,Z5263,Z1316,Z1316⟩,⟨Z2056,(R Z6108 u16 16),Z2056,Z2056⟩⟩,⟨⟨Z165,Z3237,Z7535,Z165⟩,⟨Z962,Z4600,Z962,Z962⟩,⟨Z1468,(R Z5419 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2234 107),(R Z6456 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z340,Z3496,Z340,Z340⟩,⟨Z1077,Z4859,Z1077,Z1077⟩,⟨(R u64 Z1632 64),Z5580,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z475,Z3675,Z475,Z475⟩,⟨Z1187,(R (R Z5094 u22 22) u78 78),Z1187,Z1187⟩,⟨Z1882,Z5769,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z7050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2928 113),(R Z7366 u16 16),(R u65 Z30 65)⟩,⟨Z809,Z4280,Z809,Z809⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨Z2079,(R Z6196 u92 92),Z2079,Z2079⟩⟩,⟨⟨Z192,Z3322,Z7634,Z192⟩,⟨Z991,(R (R Z4704 u62 62) u126 126),Z991,Z991⟩,⟨(R Z1516 u95 95),(R (R (R Z5452 u22 22) u62 62) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6544 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z360,Z3547,Z360,Z360⟩,⟨Z1131,(R Z4913 u78 78),Z1131,Z1131⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5658,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6844 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,⟨(R u56 Z1220 56),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1955,(R (R Z5821 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2681,Z7160,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2999,Z7425,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4452,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1365,Z5331,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6300,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z258,Z3384,Z7700,Z258⟩,⟨Z1007,(R (R Z4782 u62 62) u126 126),Z1007,Z1007⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z5497 u22 22) u62 62) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R Z6616 u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z385,Z3589,Z385,Z385⟩,⟨Z1147,(R (R Z4977 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1780,Z5697,Z1780,Z1780⟩,⟨(R u113 Z2520 113),Z6872,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3823,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1252 u120 120),Z5197,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1986,(R Z5968 u16 16),Z1986,Z1986⟩,⟨Z2770,(R Z7228 u92 92),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 (R Z3102 u92 92) 124),(R Z7465 u95 95),(R u65 Z126 65)⟩,⟨Z924,(R (R Z4546 u62 62) u126 126),Z924,Z924⟩,⟨Z1416,(R (R Z5371 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2206,Z6366,Z2206,Z2206⟩⟩,⟨⟨Z300,Z3452,(R Z7770 u95 95),Z300⟩,⟨Z1038,Z4816,Z1038,Z1038⟩,⟨Z1585,(R (R Z5540 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2330 45),(R Z6723 u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z401,Z3620,Z401,Z401⟩,⟨Z1163,(R (R Z5034 u62 62) u126 126),Z1163,Z1163⟩,⟨Z1852,(R (R Z5736 u62 62) u126 126),Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z6937,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3884,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1292,Z5228,Z1292,Z1292⟩,⟨Z2028,(R Z6040 u16 16),Z2028,Z2028⟩,⟨Z2828,Z7275,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z2853 56),(R Z7344 u16 16),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R Z4114 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1321,Z5269,Z1321,Z1321⟩,⟨Z2060,Z6124,Z2060,Z2060⟩⟩,⟨⟨Z176,(R (R Z3261 u95 95) u128 128),Z7554,Z176⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1487,(R (R (R Z5429 u22 22) u62 62) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2238 107),(R Z6464 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z346,Z3503,Z346,Z346⟩,⟨Z1091,Z4867,Z1091,Z1091⟩,⟨(R u64 Z1640 64),(R (R Z5615 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,Z6797,Z2476,Z2476⟩⟩,⟨⟨Z488,Z3684,Z488,Z488⟩,⟨(R Z1196 u95 95),(R Z5106 u78 78),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1886,(R (R Z5777 u62 62) u126 126),Z1886,Z1886⟩,⟨Z2626,Z7073,Z2626,Z2626⟩⟩⟩,⟨⟨⟨Z35,Z2946,(R (R Z7374 u16 16) u95 95),Z35⟩,⟨Z813,Z4312,Z813,Z813⟩,⟨Z1351,(R Z5313 u22 22),Z1351,Z1351⟩,⟨Z2086,(R Z6240 u16 16),Z2086,Z2086⟩⟩,⟨⟨(R u1 Z200 1),Z3328,(R Z7647 u92 92),(R u1 Z200 1)⟩,⟨Z995,Z4737,Z995,Z995⟩,⟨Z1520,(R Z5458 u22 22),Z1520,Z1520⟩,⟨(R u107 Z2275 107),(R Z6560 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z369,Z3557,Z369,Z369⟩,⟨Z1135,(R (R Z4935 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3759,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1229,(R Z5152 u78 78),Z1229,Z1229⟩,⟨Z1964,(R (R Z5837 u62 62) u126 126),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R u107 Z3033 107) 124),Z7435,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1383,(R (R Z5338 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2155,Z6314,Z2155,Z2155⟩⟩,⟨⟨Z276,Z3394,(R Z7708 u95 95),Z276⟩,⟨Z1016,Z4789,Z1016,Z1016⟩,⟨Z1573,Z5516,Z1573,Z1573⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z389,Z3598,Z389,Z389⟩,⟨Z1151,Z4992,Z1151,Z1151⟩,⟨(R u43 Z1789 43),Z5708,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R Z6901 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3843,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1257,Z5207,Z1257,Z1257⟩,⟨Z1991,Z5984,Z1991,Z1991⟩,⟨(R Z2783 u120 120),(R Z7238 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨Z139,(R u45 Z3121 45),Z7501,Z139⟩,⟨Z930,Z4556,Z930,Z930⟩,⟨Z1424,Z5377,Z1424,Z1424⟩,⟨(R u43 Z2216 43),Z6384,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z320,Z3458,(R Z7774 u95 95),Z320⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨Z1589,(R (R Z5549 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2336 45),Z6728,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,⟨Z1167,(R (R Z5056 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1862,(R (R Z5745 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6973,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z3966 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1304,(R (R Z5245 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2041,Z6056,Z2041,Z2041⟩,⟨Z2833,(R (R Z7297 u16 16) u92 92),Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u56 Z2857 56) 64),(R (R (R Z7354 u16 16) u92 92) u95 95),(R u65 Z22 65)⟩,⟨Z752,(R Z4158 u78 78),Z752,Z752⟩,⟨Z1325,(R (R Z5275 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2064,(R Z6140 u95 95),Z2064,Z2064⟩⟩,⟨⟨Z184,(R u64 (R u56 Z3273 56) 64),(R Z7597 u95 95),Z184⟩,⟨Z982,(R (R Z4666 u62 62) u126 126),Z982,Z982⟩,⟨Z1497,(R Z5435 u22 22),Z1497,Z1497⟩,⟨(R u43 Z2243 43),Z6476,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z350,Z3519,Z350,Z350⟩,⟨Z1123,Z4876,Z1123,Z1123⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R Z5636 u62 62) u126 126),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R Z2484 u128 128),(R Z6819 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z500,Z3710,Z500,Z500⟩,⟨Z1201,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z7128 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2971 u62 62),(R Z7392 u16 16),(R u1 Z40 1)⟩,⟨Z823,(R (R (R Z4364 u22 22) u62 62) u126 126),Z823,Z823⟩,⟨(R Z1355 u92 92),(R Z5317 u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2096 u120 120),(R Z6260 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3357,Z7654,(R u65 Z226 65)⟩,⟨Z999,(R Z4754 u78 78),Z999,Z999⟩,⟨(R Z1540 u22 22),(R (R (R Z5471 u22 22) u62 62) u126 126),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u45 Z2299 45),Z6584,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3572,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1139,(R Z4955 u22 22),Z1139,Z1139⟩,⟨Z1756,Z5672,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6857 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3764,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1235,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1235,Z1235⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z7186 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z3042 107),(R Z7448 u92 92),Z88⟩,⟨(R Z904 u22 22),Z4514,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5352,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2178,Z6328,Z2178,Z2178⟩⟩,⟨⟨Z286,Z3405,(R Z7735 u92 92),Z286⟩,⟨Z1022,(R (R Z4797 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1577,Z5527,Z1577,Z1577⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z393,Z3608,Z393,Z393⟩,⟨Z1155,(R (R Z5010 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u107 Z1827 107),(R (R Z5715 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6911,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,⟨Z1276,(R Z5211 u22 22),Z1276,Z1276⟩,⟨Z1995,(R Z6000 u95 95),Z1995,Z1995⟩,⟨Z2787,(R Z7251 u92 92),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z150,(R u109 Z3150 109),(R Z7512 u92 92),Z150⟩,⟨Z934,Z4568,Z934,Z934⟩,⟨Z1434,(R (R Z5395 u62 62) u126 126),Z1434,Z1434⟩,⟨(R u43 Z2225 43),(R Z6412 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z326,Z3464,Z7782,Z326⟩,⟨(R Z1064 u22 22),Z4844,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1594,Z5565,Z1594,Z1594⟩,⟨(R u109 Z2360 109),(R Z6754 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3653,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1173,(R Z5067 u78 78),Z1173,Z1173⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z7001 u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4016,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1308,Z5253,Z1308,Z1308⟩,⟨Z2048,Z6068,Z2048,Z2048⟩,⟨(R Z2837 u120 120),(R Z7305 u16 16),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z2863 56),(R (R Z7360 u16 16) u92 92),(R u65 Z26 65)⟩,⟨(R Z774 u95 95),(R Z4188 u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1333,Z5293,Z1333,Z1333⟩,⟨(R u56 Z2068 56),Z6160,(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z188,Z3318,Z7602,Z188⟩,⟨Z986,Z4692,Z986,Z986⟩,⟨Z1510,(R Z5443 u22 22),Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z6504 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z354,Z3540,Z354,Z354⟩,⟨Z1127,(R (R Z4896 u62 62) u126 126),Z1127,Z1127⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),Z5653,(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2491 49),Z6833,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3718,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1210 56),(R Z5127 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1931 109),(R (R Z5805 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2669 124),Z7141,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2986 124),Z7406,(R u1 Z44 1)⟩,⟨(R Z827 u78 78),Z4384,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1360,Z5327,Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R Z6276 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3375,(R Z7688 u92 92),(R u65 Z239 65)⟩,⟨Z1003,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1003,Z1003⟩,⟨Z1546,(R Z5489 u22 22),Z1546,Z1546⟩,⟨(R u45 Z2308 45),Z6592,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z381,Z3581,Z381,Z381⟩,⟨Z1143,(R (R (R Z4964 u22 22) u62 62) u126 126),Z1143,Z1143⟩,⟨Z1774,Z5688,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6866,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3800,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1244,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1244,Z1244⟩,⟨Z1981,(R (R Z5862 u62 62) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7194 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3092 124),Z7456,(R u65 Z115 65)⟩,⟨(R Z908 u22 22),Z4532,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5362,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2202,Z6344,Z2202,Z2202⟩⟩,⟨⟨(R Z295 u78 78),Z3434,(R Z7739 u92 92),(R Z295 u78 78)⟩,⟨Z1031,(R Z4802 u22 22),Z1031,Z1031⟩,⟨Z1581,Z5534,Z1581,Z1581⟩,⟨(R u109 Z2326 109),Z6714,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z397,Z3614,Z397,Z397⟩,⟨Z1159,(R (R Z5019 u62 62) u126 126),Z1159,Z1159⟩,⟨Z1837,(R (R Z5723 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6923 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z615 u92 92),Z3880,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1283,Z5222,Z1283,Z1283⟩,⟨Z2018,Z6016,Z2018,Z2018⟩,⟨(R u56 Z2796 56),Z7259,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3212 64),(R Z7531 u95 95),Z160⟩,⟨Z957,(R (R Z4582 u62 62) u126 126),Z957,Z957⟩,⟨(R Z1438 u60 60),(R (R Z5406 u62 62) u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2229 107),Z6432,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z333,Z3489,Z7788,Z333⟩,⟨Z1070,Z4851,Z1070,Z1070⟩,⟨Z1626,Z5571,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6761,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨Z1180,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1180,Z1180⟩,⟨Z1877,Z5760,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z7005,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4060,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1312,Z5259,Z1312,Z1312⟩,⟨(R u56 Z2052 56),Z6084,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7315 u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u56 Z2848 56) 64),(R (R Z7335 u16 16) u95 95),(R u1 Z5 1)⟩,⟨Z724,Z4088,Z724,Z724⟩,⟨Z1318,(R (R Z5266 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u56 Z2057 56),Z6112,(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z172,Z3248,Z7536,Z172⟩,⟨Z967,(R (R Z4614 u62 62) u126 126),Z967,Z967⟩,⟨Z1471,(R Z5420 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z6458,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z341,Z3498,Z341,Z341⟩,⟨Z1083,Z4861,Z1083,Z1083⟩,⟨(R u64 Z1634 64),(R (R Z5586 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6784,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,⟨Z1190,(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),Z1190,Z1190⟩,⟨Z1883,(R (R Z5772 u62 62) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R Z7059 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2934 113),(R Z7367 u16 16),(R u65 Z31 65)⟩,⟨Z810,Z4296,Z810,Z810⟩,⟨Z1342,(R (R Z5305 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2080,(R Z6204 u95 95),Z2080,Z2080⟩⟩,⟨⟨Z193,Z3324,Z7641,Z193⟩,⟨Z992,Z4708,Z992,Z992⟩,⟨Z1517,(R Z5453 u22 22),Z1517,Z1517⟩,⟨(R u107 Z2272 107),(R Z6548 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z363,Z3550,Z363,Z363⟩,⟨Z1132,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1132,Z1132⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6845 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3738,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u56 Z1221 56),(R Z5148 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1956,(R (R Z5826 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z7173 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 Z3018 43),Z7429,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4462 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1371,Z5332,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6304,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z262,Z3388,Z7701,Z262⟩,⟨Z1008,Z4783,Z1008,Z1008⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R (R Z5501 u22 22) u62 62) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2313 109),(R Z6620 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z386,Z3591,Z386,Z386⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨Z1781,(R (R Z5700 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3829,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1253 u120 120),Z5198,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1988,Z5972,Z1988,Z1988⟩,⟨Z2779,Z7229,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7476,(R u65 Z127 65)⟩,⟨Z926,(R (R Z4547 u62 62) u126 126),Z926,Z926⟩,⟨Z1418,Z5372,Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z6368,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z308,Z3454,(R Z7771 u95 95),Z308⟩,⟨(R Z1039 u92 92),Z4817,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1586,Z5541,Z1586,Z1586⟩,⟨(R u45 Z2331 45),Z6725,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z402,Z3632,Z402,Z402⟩,⟨Z1164,(R (R Z5040 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1853,Z5737,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6950,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3885,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1293,Z5230,Z1293,Z1293⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨Z2829,Z7287,Z2829,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u56 Z2854 56) 64),(R (R Z7345 u16 16) u95 95),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R (R Z4116 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1322,Z5270,Z1322,Z1322⟩,⟨(R u56 Z2061 56),(R Z6132 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨Z178,(R (R Z3262 u95 95) u128 128),Z7569,Z178⟩,⟨Z971,(R (R Z4642 u62 62) u126 126),Z971,Z971⟩,⟨Z1488,(R Z5430 u22 22),Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z6466,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z347,Z3506,Z347,Z347⟩,⟨Z1093,Z4868,Z1093,Z1093⟩,⟨(R u64 Z1643 64),Z5617,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,Z6800,Z2479,Z2479⟩⟩,⟨⟨Z489,Z3688,Z489,Z489⟩,⟨Z1197,(R Z5107 u78 78),Z1197,Z1197⟩,⟨Z1887,Z5778,Z1887,Z1887⟩,⟨Z2628,Z7086,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2966,(R (R Z7375 u16 16) u95 95),(R u1 Z36 1)⟩,⟨Z820,(R Z4332 u22 22),Z820,Z820⟩,⟨Z1352,(R Z5314 u22 22),Z1352,Z1352⟩,⟨Z2088,(R Z6244 u16 16),Z2088,Z2088⟩⟩,⟨⟨(R u1 Z206 1),Z3339,(R Z7650 u92 92),(R u1 Z206 1)⟩,⟨Z996,Z4741,Z996,Z996⟩,⟨Z1522,(R Z5459 u22 22),Z1522,Z1522⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6564 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z372,Z3559,Z372,Z372⟩,⟨Z1136,(R Z4937 u22 22),Z1136,Z1136⟩,⟨Z1742,Z5665,Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3760,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1230,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1230,Z1230⟩,⟨Z1965,(R (R Z5841 u62 62) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z7179 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R u107 Z3035 107) 124),(R Z7436 u95 95),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4506 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1385,Z5339,Z1385,Z1385⟩,⟨Z2175,Z6316,Z2175,Z2175⟩⟩,⟨⟨Z277,Z3395,(R Z7709 u95 95),Z277⟩,⟨Z1018,Z4791,Z1018,Z1018⟩,⟨Z1574,(R (R Z5519 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u109 Z2317 109),Z6656,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z390,Z3601,Z390,Z390⟩,⟨Z1152,(R (R Z5000 u62 62) u126 126),Z1152,Z1152⟩,⟨(R u107 Z1815 107),Z5709,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6905,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3845,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1260,(R Z5208 u22 22),Z1260,Z1260⟩,⟨Z1992,(R Z5992 u92 92),Z1992,Z1992⟩,⟨(R (R Z2784 u120 120) u126 126),Z7239,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z141,(R u109 Z3143 109),(R Z7502 u92 92),Z141⟩,⟨Z931,Z4560,Z931,Z931⟩,⟨Z1425,(R (R Z5380 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2222 43),Z6388,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z321,Z3460,Z7776,Z321⟩,⟨Z1056,(R (R Z4836 u62 62) u126 126),Z1056,Z1056⟩,⟨Z1590,Z5550,Z1590,Z1590⟩,⟨(R u45 Z2338 45),Z6739,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3639,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1168,(R Z5063 u78 78),Z1168,Z1168⟩,⟨Z1863,Z5746,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6974 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3988,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1305,Z5247,Z1305,Z1305⟩,⟨Z2043,Z6060,Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R Z7298 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u56 Z2858 56) 64),(R (R Z7355 u16 16) u92 92),(R u65 Z23 65)⟩,⟨Z755,(R Z4168 u78 78),Z755,Z755⟩,⟨Z1326,Z5276,Z1326,Z1326⟩,⟨(R u56 Z2065 56),Z6148,(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z185,(R u64 Z3274 64),Z7599,Z185⟩,⟨Z983,(R (R Z4668 u62 62) u126 126),Z983,Z983⟩,⟨Z1498,(R Z5437 u22 22),Z1498,Z1498⟩,⟨(R u43 Z2244 43),Z6480,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z351,Z3521,Z351,Z351⟩,⟨Z1124,(R (R Z4881 u62 62) u126 126),Z1124,Z1124⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R Z5641 u62 62) u126 126),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2485 u128 128),Z6820,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z501,Z3712,Z501,Z501⟩,⟨Z1206,(R Z5119 u78 78),Z1206,Z1206⟩,⟨Z1913,Z5791,Z1913,Z1913⟩,⟨(R u124 Z2663 124),(R Z7137 u95 95),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2972 u60 60) u62 62),Z7399,(R u1 Z41 1)⟩,⟨(R Z824 u78 78),Z4370,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5319 u22 22),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2097,(R (R Z6264 u16 16) u95 95),Z2097,Z2097⟩⟩,⟨⟨(R u65 Z227 65),Z3359,Z7655,(R u65 Z227 65)⟩,⟨Z1000,(R Z4757 u78 78),Z1000,Z1000⟩,⟨(R (R Z1541 u22 22) u62 62),(R Z5472 u22 22),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u45 Z2300 45),Z6586,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3574,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1140,(R Z4956 u22 22),Z1140,Z1140⟩,⟨Z1768,(R (R Z5678 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z6860 u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3765,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1238,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1238,Z1238⟩,⟨Z1972,(R (R Z5852 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7191,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u107 Z3044 107),(R Z7451 u92 92),(R u1 Z89 1)⟩,⟨(R Z905 u22 22),Z4516,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5355,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2197,Z6332,Z2197,Z2197⟩⟩,⟨⟨Z289,Z3412,(R Z7736 u92 92),Z289⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨Z1578,(R (R Z5530 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z394,Z3609,Z394,Z394⟩,⟨Z1156,Z5013,Z1156,Z1156⟩,⟨(R u107 Z1828 107),Z5716,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z6913,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,⟨Z1278,(R Z5212 u22 22),Z1278,Z1278⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R u56 Z2790 56),(R Z7255 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨Z156,(R u109 Z3151 109),(R Z7522 u92 92),Z156⟩,⟨Z936,Z4570,Z936,Z936⟩,⟨(R Z1435 u60 60),Z5398,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2226 107),Z6416,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z328,Z3465,Z7783,Z328⟩,⟨(R Z1065 u22 22),(R (R Z4847 u62 62) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1595,Z5566,Z1595,Z1595⟩,⟨(R (R Z2381 u78 78) u126 126),Z6755,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3654,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1175,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1175,Z1175⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z7002,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z665 u78 78),Z4020,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1309,(R (R Z5256 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2049,(R Z6070 u95 95),Z2049,Z2049⟩,⟨(R Z2838 u120 120),(R (R Z7310 u16 16) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2893,(R (R Z7362 u16 16) u95 95),(R u65 Z27 65)⟩,⟨(R Z775 u95 95),Z4192,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1338,(R (R Z5296 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u56 Z2069 56),(R Z6172 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z189,Z3319,(R Z7607 u95 95),Z189⟩,⟨Z988,(R (R Z4701 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1513 u95 95),(R Z5444 u22 22),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u43 Z2251 43),(R Z6534 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z356,Z3543,Z356,Z356⟩,⟨Z1128,Z4897,Z1128,Z1128⟩,⟨(R (R Z1677 u92 92) u128 128),Z5655,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2492 49),(R Z6839 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3719,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),(R Z5128 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1939,Z5806,Z1939,Z1939⟩,⟨Z2670,Z7142,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2987 124),Z7414,(R u1 Z45 1)⟩,⟨(R Z829 u78 78),Z4404,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1361,Z5328,Z1361,Z1361⟩,⟨(R Z2101 u120 120),(R Z6280 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z244,Z3376,(R (R Z7689 u92 92) u95 95),Z244⟩,⟨Z1004,(R Z4767 u78 78),Z1004,Z1004⟩,⟨Z1547,(R (R (R Z5492 u22 22) u62 62) u126 126),Z1547,Z1547⟩,⟨(R u45 Z2309 45),(R Z6604 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z382,Z3582,Z382,Z382⟩,⟨Z1144,Z4966,Z1144,Z1144⟩,⟨Z1775,(R (R Z5691 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z559,Z3810,Z559,Z559⟩,⟨(R Z1249 u120 120),(R Z5193 u22 22),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1982,(R (R Z5868 u62 62) u126 126),Z1982,Z1982⟩,⟨Z2731,Z7199,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u124 Z3099 124) u128 128),Z7457,(R u65 Z116 65)⟩,⟨Z920,Z4534,Z920,Z920⟩,⟨(R Z1412 u95 95),Z5363,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2203,Z6352,Z2203,Z2203⟩⟩,⟨⟨(R Z297 u78 78),Z3436,(R (R Z7742 u92 92) u95 95),(R Z297 u78 78)⟩,⟨Z1034,(R (R (R Z4811 u22 22) u62 62) u126 126),Z1034,Z1034⟩,⟨Z1582,Z5535,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6716,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z398,Z3615,Z398,Z398⟩,⟨Z1160,Z5020,Z1160,Z1160⟩,⟨Z1838,(R (R Z5730 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R Z6925 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z616 u92 92),Z3881,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1284,Z5223,Z1284,Z1284⟩,⟨Z2020,Z6020,Z2020,Z2020⟩,⟨(R u56 Z2797 56),Z7260,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3213 64),Z7532,Z161⟩,⟨Z958,(R (R Z4584 u62 62) u126 126),Z958,Z958⟩,⟨(R Z1439 u60 60),(R (R Z5410 u62 62) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2230 107),Z6436,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z334,Z3491,Z7791,Z334⟩,⟨Z1071,Z4854,Z1071,Z1071⟩,⟨Z1627,(R (R Z5575 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6769 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,⟨Z1181,(R Z5087 u78 78),Z1181,Z1181⟩,⟨Z1879,(R (R Z5766 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z7006,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4076,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1313,Z5260,Z1313,Z1313⟩,⟨Z2053,Z6088,Z2053,Z2053⟩,⟨(R u56 Z2843 56),(R Z7323 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u56 Z2849 56) 64),(R Z7340 u16 16),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4100,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1319,Z5267,Z1319,Z1319⟩,⟨Z2058,Z6116,Z2058,Z2058⟩⟩,⟨⟨Z173,(R Z3258 u128 128),(R Z7543 u95 95),Z173⟩,⟨Z968,(R (R Z4616 u62 62) u126 126),Z968,Z968⟩,⟨Z1475,(R Z5421 u22 22),Z1475,Z1475⟩,⟨(R u107 Z2236 107),Z6460,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z343,Z3500,Z343,Z343⟩,⟨Z1089,Z4863,Z1089,Z1089⟩,⟨Z1636,(R (R Z5596 u62 62) u126 126),Z1636,Z1636⟩,⟨Z2435,Z6787,Z2435,Z2435⟩⟩,⟨⟨Z478,Z3682,Z478,Z478⟩,⟨Z1193,(R Z5102 u78 78),Z1193,Z1193⟩,⟨Z1884,Z5773,Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R (R Z7060 u16 16) u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2937 113),(R Z7368 u16 16),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4306 u62 62) u126 126),Z811,Z811⟩,⟨Z1343,Z5306,Z1343,Z1343⟩,⟨Z2082,Z6220,Z2082,Z2082⟩⟩,⟨⟨Z194,Z3325,(R Z7643 u92 92),Z194⟩,⟨Z993,(R (R Z4730 u62 62) u126 126),Z993,Z993⟩,⟨(R Z1518 u95 95),(R Z5454 u22 22),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u107 Z2273 107),(R Z6552 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z365,Z3553,Z365,Z365⟩,⟨Z1133,Z4927,Z1133,Z1133⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6848 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3756,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1222 u22 22),(R Z5150 u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1959,Z5827,Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z7176 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R u107 Z3028 107) 124),Z7432,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4464 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1381,Z5333,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6308,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3392,Z7702,(R Z270 u22 22)⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (R Z5508 u22 22) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2314 109),(R Z6624 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z387,Z3593,Z387,Z387⟩,⟨Z1149,(R (R Z4989 u62 62) u126 126),Z1149,Z1149⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨Z2522,Z6892,Z2522,Z2522⟩⟩,⟨⟨(R Z588 u16 16),Z3830,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨Z1989,Z5976,Z1989,Z1989⟩,⟨(R (R Z2781 u120 120) u126 126),Z7231,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7489,(R u65 Z128 65)⟩,⟨Z927,(R (R Z4548 u62 62) u126 126),Z927,Z927⟩,⟨Z1419,Z5373,Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R Z6372 u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z309,Z3455,(R Z7772 u95 95),Z309⟩,⟨(R Z1040 u92 92),Z4821,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1587,Z5544,Z1587,Z1587⟩,⟨(R u45 Z2333 45),Z6726,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z404,Z3633,Z404,Z404⟩,⟨Z1165,(R (R Z5045 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1858,Z5738,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3886,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1301,(R (R Z5233 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2032,Z6048,Z2032,Z2032⟩,⟨Z2830,(R Z7293 u16 16),Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u56 Z2855 56) 64),(R Z7351 u16 16),(R u65 Z20 65)⟩,⟨Z750,(R Z4148 u78 78),Z750,Z750⟩,⟨Z1323,Z5271,Z1323,Z1323⟩,⟨Z2062,Z6134,Z2062,Z2062⟩⟩,⟨⟨Z179,(R Z3263 u95 95),Z7584,Z179⟩,⟨Z979,(R (R Z4644 u62 62) u126 126),Z979,Z979⟩,⟨Z1489,(R Z5431 u22 22),Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6468,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z348,Z3510,Z348,Z348⟩,⟨Z1094,Z4869,Z1094,Z1094⟩,⟨(R Z1646 u16 16),(R (R Z5623 u62 62) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2482 u128 128),Z6809,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨(R Z1198 u95 95),(R Z5108 u78 78),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1888,(R (R Z5781 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u56 Z2647 56),Z7098,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2968 u60 60) u62 62),(R Z7380 u16 16),(R u1 Z38 1)⟩,⟨Z821,(R Z4338 u22 22),Z821,Z821⟩,⟨Z1353,(R Z5315 u22 22),Z1353,Z1353⟩,⟨Z2090,(R Z6248 u16 16),Z2090,Z2090⟩⟩,⟨⟨(R u65 Z221 65),Z3351,(R Z7652 u95 95),(R u65 Z221 65)⟩,⟨Z997,Z4743,Z997,Z997⟩,⟨Z1525,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1525,Z1525⟩,⟨(R u107 Z2277 107),(R Z6572 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z375 u16 16),Z3566,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1137,Z4938,Z1137,Z1137⟩,⟨Z1754,(R (R Z5670 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6852,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3761,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1232,(R Z5156 u78 78),Z1232,Z1232⟩,⟨Z1966,Z5842,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R Z7180 u16 16) u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3037 107),Z7442,(R u65 Z70 65)⟩,⟨Z883,(R (R Z4508 u62 62) u126 126),Z883,Z883⟩,⟨Z1400,Z5342,Z1400,Z1400⟩,⟨Z2176,(R Z6320 u95 95),Z2176,Z2176⟩⟩,⟨⟨Z283,Z3399,(R (R Z7733 u92 92) u95 95),Z283⟩,⟨Z1019,Z4792,Z1019,Z1019⟩,⟨Z1575,Z5521,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z391,Z3602,Z391,Z391⟩,⟨Z1153,Z5001,Z1153,Z1153⟩,⟨(R u107 Z1818 107),Z5711,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6908,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z592,Z3847,Z592,Z592⟩,⟨Z1266,(R Z5209 u22 22),Z1266,Z1266⟩,⟨Z1993,Z5994,Z1993,Z1993⟩,⟨(R Z2785 u126 126),(R Z7240 u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨Z146,(R u109 Z3145 109),Z7503,Z146⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨Z1427,Z5381,Z1427,Z1427⟩,⟨(R u43 Z2223 43),Z6392,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z322,Z3462,Z7777,Z322⟩,⟨Z1057,Z4838,Z1057,Z1057⟩,⟨Z1591,(R (R Z5557 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z6742,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z429,Z3641,Z429,Z429⟩,⟨Z1169,(R Z5064 u78 78),Z1169,Z1169⟩,⟨Z1866,(R (R Z5752 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6976,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4010,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1306,Z5248,Z1306,Z1306⟩,⟨Z2044,(R Z6064 u92 92),Z2044,Z2044⟩,⟨(R Z2835 u120 120),(R (R Z7299 u16 16) u95 95),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z2859 56),(R (R Z7357 u16 16) u92 92),(R u65 Z24 65)⟩,⟨Z772,(R (R (R Z4182 u62 62) u78 78) u126 126),Z772,Z772⟩,⟨Z1327,(R (R Z5283 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u56 Z2066 56),Z6152,(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z186,(R u64 (R u56 Z3284 56) 64),Z7600,Z186⟩,⟨Z984,(R (R Z4686 u62 62) u126 126),Z984,Z984⟩,⟨Z1499,(R (R (R Z5441 u22 22) u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2246 43),Z6484,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z352,Z3522,Z352,Z352⟩,⟨Z1125,(R (R Z4887 u62 62) u126 126),Z1125,Z1125⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R Z5645 u62 62) u126 126),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2486 u128 128),Z6823,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z505,Z3715,Z505,Z505⟩,⟨Z1207,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1207,Z1207⟩,⟨(R u109 Z1918 109),(R (R Z5794 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,Z7139,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z2975 124),(R Z7401 u92 92),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4372,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5321 u22 22),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2098 u120 120),(R Z6268 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z3372,Z7656,(R u65 Z231 65)⟩,⟨Z1001,(R Z4758 u78 78),Z1001,Z1001⟩,⟨(R Z1542 u62 62),(R (R (R Z5479 u22 22) u62 62) u126 126),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u45 Z2301 45),Z6588,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3575,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1141,(R Z4960 u22 22),Z1141,Z1141⟩,⟨Z1769,Z5679,Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3794,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1239,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1239,Z1239⟩,⟨Z1975,(R (R Z5855 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7192 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u107 Z3045 107),(R Z7453 u95 95),(R u1 Z91 1)⟩,⟨(R Z906 u22 22),Z4520,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5356,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2200,Z6336,Z2200,Z2200⟩⟩,⟨⟨Z292,Z3432,(R Z7737 u92 92),Z292⟩,⟨Z1027,(R Z4799 u22 22),Z1027,Z1027⟩,⟨Z1579,Z5531,Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z395,Z3610,Z395,Z395⟩,⟨Z1157,Z5015,Z1157,Z1157⟩,⟨(R u107 Z1830 107),Z5717,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6920 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z612 u92 92),Z3868,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1279,(R (R (R Z5220 u22 22) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2006,Z6008,Z2006,Z2006⟩,⟨(R u56 Z2791 56),(R Z7257 u95 95),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨Z158,(R Z3153 u126 126),(R (R Z7523 u92 92) u95 95),Z158⟩,⟨Z941,Z4572,Z941,Z941⟩,⟨(R Z1436 u60 60),(R (R Z5401 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2227 107),(R Z6420 u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z329,Z3467,Z7784,Z329⟩,⟨(R Z1067 u22 22),Z4848,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1598,Z5567,Z1598,Z1598⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6756 u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1177,(R Z5078 u78 78),Z1177,Z1177⟩,⟨Z1875,Z5756,Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z7003,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z676,(R (R Z4042 u62 62) u126 126),Z676,Z676⟩,⟨Z1310,Z5257,Z1310,Z1310⟩,⟨Z2050,(R Z6072 u95 95),Z2050,Z2050⟩,⟨Z2839,(R Z7311 u16 16),Z2839,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u49 Z2902 49),(R Z7364 u16 16),(R u65 Z28 65)⟩,⟨(R Z776 u95 95),(R (R Z4246 u62 62) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1339,Z5297,Z1339,Z1339⟩,⟨Z2076,Z6176,Z2076,Z2076⟩⟩,⟨⟨Z190,Z3320,(R Z7608 u95 95),Z190⟩,⟨Z989,(R (R Z4702 u62 62) u126 126),Z989,Z989⟩,⟨(R Z1514 u95 95),(R Z5446 u22 22),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u107 Z2269 107),(R Z6536 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z357,Z3545,Z357,Z357⟩,⟨Z1129,(R (R Z4903 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1678,Z5656,Z1678,Z1678⟩,⟨(R u49 Z2494 49),(R (R Z6840 u92 92) u95 95),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3721,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1218,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z1943,(R (R Z5809 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u124 Z2674 124),(R Z7149 u95 95),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z2988 124),Z7423,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4414 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1362,Z5329,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6284 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z247,Z3378,(R Z7695 u92 92),Z247⟩,⟨Z1005,Z4768,Z1005,Z1005⟩,⟨Z1550,(R Z5493 u22 22),Z1550,Z1550⟩,⟨(R u45 Z2310 45),(R Z6608 u95 95),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z383,Z3583,Z383,Z383⟩,⟨Z1145,Z4969,Z1145,Z1145⟩,⟨Z1778,Z5692,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6870,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z565,Z3813,Z565,Z565⟩,⟨(R Z1250 u120 120),Z5194,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1983,Z5956,Z1983,Z1983⟩,⟨Z2734,Z7200,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7458,(R u65 Z117 65)⟩,⟨Z922,Z4536,Z922,Z922⟩,⟨Z1414,Z5366,Z1414,Z1414⟩,⟨Z2204,Z6356,Z2204,Z2204⟩⟩,⟨⟨(R Z298 u78 78),Z3439,(R (R Z7745 u92 92) u95 95),(R Z298 u78 78)⟩,⟨(R Z1036 u92 92),(R Z4812 u22 22),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1583,Z5536,Z1583,Z1583⟩,⟨(R u109 Z2328 109),Z6719,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z399,Z3616,Z399,Z399⟩,⟨Z1161,(R (R Z5027 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1841,Z5731,Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R Z6928 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z617 u92 92),Z3882,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1286,Z5224,Z1286,Z1286⟩,⟨Z2021,Z6032,Z2021,Z2021⟩,⟨Z2807,Z7261,Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z162,(R u64 Z3215 64),Z7533,Z162⟩,⟨Z959,Z4588,Z959,Z959⟩,⟨Z1466,(R (R Z5417 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6440,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z335,Z3493,(R Z7800 u95 95),Z335⟩,⟨Z1072,(R (R Z4857 u62 62) u126 126),Z1072,Z1072⟩,⟨(R u64 Z1629 64),Z5576,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z471,Z3671,Z471,Z471⟩,⟨Z1184,(R (R Z5088 u22 22) u78 78),Z1184,Z1184⟩,⟨Z1880,Z5767,Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z7010 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4080,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1314,Z5261,Z1314,Z1314⟩,⟨Z2054,Z6092,Z2054,Z2054⟩,⟨(R u56 Z2844 56),(R (R Z7324 u16 16) u95 95),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u56 Z2851 56) 64),(R (R Z7343 u16 16) u92 92),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),Z4104,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1320,Z5268,Z1320,Z1320⟩,⟨(R u56 Z2059 56),Z6120,(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z175,(R (R Z3260 u95 95) u128 128),Z7549,Z175⟩,⟨Z969,Z4620,Z969,Z969⟩,⟨Z1477,(R Z5426 u22 22),Z1477,Z1477⟩,⟨(R u107 Z2237 107),(R Z6462 u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z344,Z3501,Z344,Z344⟩,⟨Z1090,(R (R Z4866 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 Z1638 64),(R (R Z5606 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2457 u16 16),(R Z6796 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z484,Z3683,Z484,Z484⟩,⟨(R Z1195 u95 95),(R Z5105 u78 78),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z7065 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2942,(R (R Z7371 u16 16) u95 95),(R u65 Z34 65)⟩,⟨Z812,(R (R Z4308 u62 62) u126 126),Z812,Z812⟩,⟨Z1350,(R (R Z5312 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2084,(R Z6236 u16 16),Z2084,Z2084⟩⟩,⟨⟨(R u1 Z195 1),Z3327,(R (R Z7644 u92 92) u95 95),(R u1 Z195 1)⟩,⟨Z994,(R (R Z4732 u62 62) u126 126),Z994,Z994⟩,⟨Z1519,(R Z5457 u22 22),Z1519,Z1519⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6556 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z366,Z3555,Z366,Z366⟩,⟨Z1134,Z4929,Z1134,Z1134⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6849,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3758,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1228,(R Z5151 u78 78),Z1228,Z1228⟩,⟨Z1962,(R (R Z5830 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7177 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R u107 Z3031 107) 124),(R Z7434 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4474,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1382,Z5335,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3393,Z7703,(R Z272 u22 22)⟩,⟨Z1015,Z4788,Z1015,Z1015⟩,⟨(R (R Z1571 u78 78) u126 126),Z5511,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 Z2315 109),Z6632,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z388,Z3595,Z388,Z388⟩,⟨Z1150,Z4990,Z1150,Z1150⟩,⟨Z1784,(R (R Z5707 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6898,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z589,Z3842,Z589,Z589⟩,⟨Z1255,(R (R Z5206 u62 62) u126 126),Z1255,Z1255⟩,⟨Z1990,Z5980,Z1990,Z1990⟩,⟨(R (R Z2782 u120 120) u126 126),Z7235,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3105,Z7492,(R u65 Z130 65)⟩,⟨Z929,Z4554,Z929,Z929⟩,⟨Z1421,Z5375,Z1421,Z1421⟩,⟨(R u43 Z2214 43),Z6380,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z310,Z3456,(R Z7773 u95 95),Z310⟩,⟨(R Z1041 u92 92),(R (R Z4824 u62 62) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1588,Z5546,Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z6727,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z405,Z3635,Z405,Z405⟩,⟨Z1166,(R (R Z5049 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1859,(R (R Z5741 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6962,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3888,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨Z2831,(R Z7296 u16 16),Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z2856 56),(R (R Z7353 u16 16) u92 92),(R u65 Z21 65)⟩,⟨Z751,(R Z4150 u78 78),Z751,Z751⟩,⟨Z1324,Z5272,Z1324,Z1324⟩,⟨(R u56 Z2063 56),Z6136,(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z181,(R u64 (R u56 Z3272 56) 64),(R Z7588 u92 92),Z181⟩,⟨Z980,Z4648,Z980,Z980⟩,⟨Z1490,(R Z5433 u22 22),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6472,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z349,Z3517,Z349,Z349⟩,⟨Z1122,(R (R Z4874 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1665,(R (R Z5630 u62 62) u126 126),Z1665,Z1665⟩,⟨Z2483,Z6812,Z2483,Z2483⟩⟩,⟨⟨Z499,Z3708,Z499,Z499⟩,⟨(R Z1200 u95 95),(R Z5109 u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1889,(R (R Z5788 u62 62) u126 126),Z1889,Z1889⟩,⟨(R Z2652 u60 60),Z7109,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2970 u60 60),(R Z7385 u16 16),(R u1 Z39 1)⟩,⟨Z822,(R (R (R Z4362 u22 22) u62 62) u126 126),Z822,Z822⟩,⟨(R Z1354 u92 92),(R Z5316 u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2093,(R (R Z6256 u16 16) u92 92),Z2093,Z2093⟩⟩,⟨⟨(R u65 Z225 65),Z3352,Z7653,(R u65 Z225 65)⟩,⟨Z998,(R (R Z4749 u62 62) u126 126),Z998,Z998⟩,⟨Z1531,(R Z5463 u22 22),Z1531,Z1531⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6574,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z376,Z3569,Z376,Z376⟩,⟨Z1138,(R (R Z4950 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6853,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3763,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1233,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1233,Z1233⟩,⟨Z1967,(R (R Z5845 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7184 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3041 107),(R Z7444 u92 92),(R u65 Z71 65)⟩,⟨Z898,Z4512,Z898,Z898⟩,⟨Z1401,(R (R Z5350 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2177,Z6324,Z2177,Z2177⟩⟩,⟨⟨Z285,Z3403,(R Z7734 u92 92),Z285⟩,⟨Z1021,Z4794,Z1021,Z1021⟩,⟨Z1576,Z5522,Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z392,Z3606,Z392,Z392⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨(R u107 Z1819 107),Z5712,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6909 u95 95),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨Z1275,(R Z5210 u22 22),Z1275,Z1275⟩,⟨Z1994,Z5996,Z1994,Z1994⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7248 u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z148,(R u109 Z3147 109),Z7507,Z148⟩,⟨Z933,Z4566,Z933,Z933⟩,⟨Z1430,(R (R Z5388 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2224 43),Z6404,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z323,Z3463,Z7778,Z323⟩,⟨(R Z1063 u22 22),Z4839,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1592,(R (R Z5564 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2357 109),(R Z6748 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1172,(R Z5065 u78 78),Z1172,Z1172⟩,⟨Z1867,Z5753,Z1867,Z1867⟩,⟨Z2575,(R Z6992 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u109 Z663 109),Z4012,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1307,Z5251,Z1307,Z1307⟩,⟨Z2046,Z6066,Z2046,Z2046⟩,⟨(R Z2836 u120 120),(R Z7302 u16 16),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z2860 56) 64),(R (R Z7359 u16 16) u92 92),(R u65 Z25 65)⟩,⟨(R Z773 u95 95),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1330,(R (R Z5290 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2067,Z6156,Z2067,Z2067⟩⟩,⟨⟨Z187,(R u64 (R (R Z3287 u60 60) u62 62) 64),Z7601,Z187⟩,⟨Z985,(R (R Z4688 u62 62) u126 126),Z985,Z985⟩,⟨Z1509,(R Z5442 u22 22),Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z6488,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z353,Z3524,Z353,Z353⟩,⟨Z1126,(R (R Z4892 u62 62) u126 126),Z1126,Z1126⟩,⟨(R (R Z1675 u95 95) u128 128),(R (R Z5652 u62 62) u126 126),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R u49 Z2490 49),Z6830,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3716,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1208 56),(R Z5126 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1924 109),(R (R Z5800 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2668 124),Z7140,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z2976 124),Z7402,(R u1 Z43 1)⟩,⟨(R Z826 u78 78),Z4382,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1359 u92 92),(R (R (R Z5325 u22 22) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2099 u120 120),(R Z6272 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3373,Z7657,(R u65 Z232 65)⟩,⟨Z1002,(R Z4761 u78 78),Z1002,Z1002⟩,⟨(R (R Z1545 u22 22) u62 62),(R (R (R Z5486 u22 22) u62 62) u126 126),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u45 Z2306 45),Z6590,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z380,Z3578,Z380,Z380⟩,⟨Z1142,(R Z4961 u22 22),Z1142,Z1142⟩,⟨Z1771,(R (R Z5685 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6864,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3797,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1241,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1241,Z1241⟩,⟨Z1979,Z5856,Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z7193,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3080 124),Z7455,(R u1 Z100 1)⟩,⟨Z907,Z4524,Z907,Z907⟩,⟨(R Z1410 u92 92),(R (R Z5361 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,Z6340,Z2201,Z2201⟩⟩,⟨⟨(R Z294 u78 78),Z3433,(R Z7738 u92 92),(R Z294 u78 78)⟩,⟨Z1028,(R Z4800 u22 22),Z1028,Z1028⟩,⟨Z1580,Z5532,Z1580,Z1580⟩,⟨(R u109 Z2325 109),Z6713,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z396,Z3613,Z396,Z396⟩,⟨Z1158,Z5016,Z1158,Z1158⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z614 u92 92),Z3875,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1281,(R Z5221 u22 22),Z1281,Z1281⟩,⟨Z2017,Z6012,Z2017,Z2017⟩,⟨(R u56 Z2795 56),Z7258,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨Z159,Z3211,(R Z7526 u92 92),Z159⟩,⟨Z942,(R (R Z4581 u62 62) u126 126),Z942,Z942⟩,⟨(R Z1437 u60 60),Z5402,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2228 107),Z6428,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z330,Z3488,Z7787,Z330⟩,⟨Z1068,Z4849,Z1068,Z1068⟩,⟨Z1625,(R (R Z5570 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6758,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z455,Z3660,Z455,Z455⟩,⟨Z1178,(R Z5083 u78 78),Z1178,Z1178⟩,⟨Z1876,(R (R Z5759 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z7004,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z688,(R (R Z4044 u62 62) u126 126),Z688,Z688⟩,⟨Z1311,Z5258,Z1311,Z1311⟩,⟨Z2051,Z6076,Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R (R Z7312 u16 16) u95 95),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u113 Z2924 113),(R Z7365 u16 16),(R u65 Z29 65)⟩,⟨Z808,(R (R Z4248 u62 62) u126 126),Z808,Z808⟩,⟨Z1340,(R (R Z5301 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2077,Z6188,Z2077,Z2077⟩⟩,⟨⟨Z191,Z3321,(R Z7633 u92 92),Z191⟩,⟨Z990,(R (R Z4703 u62 62) u126 126),Z990,Z990⟩,⟨(R Z1515 u95 95),(R Z5448 u22 22),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u107 Z2270 107),(R (R Z6540 u92 92) u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z359,Z3546,Z359,Z359⟩,⟨Z1130,(R Z4911 u78 78),Z1130,Z1130⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5657,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6842 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3733,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u56 Z1219 56),(R Z5138 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1950,(R (R Z5816 u62 62) u126 126),Z1950,Z1950⟩,⟨(R Z2677 u120 120),Z7155,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2997 u126 126),(R Z7424 u92 92),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4416 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1364,Z5330,Z1364,Z1364⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6296,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z249,Z3382,(R Z7697 u95 95),Z249⟩,⟨Z1006,Z4774,Z1006,Z1006⟩,⟨Z1556,(R Z5494 u22 22),Z1556,Z1556⟩,⟨(R u45 Z2311 45),(R Z6612 u95 95),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z384,Z3585,Z384,Z384⟩,⟨Z1146,Z4970,Z1146,Z1146⟩,⟨Z1779,(R (R Z5696 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,⟨(R Z1251 u120 120),Z5196,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1985,Z5960,Z1985,Z1985⟩,⟨(R (R Z2759 u22 22) u62 62),Z7204,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7459,(R u65 Z118 65)⟩,⟨Z923,(R (R Z4545 u62 62) u126 126),Z923,Z923⟩,⟨Z1415,Z5368,Z1415,Z1415⟩,⟨Z2205,(R Z6364 u92 92),Z2205,Z2205⟩⟩,⟨⟨(R Z299 u78 78),Z3451,(R Z7756 u92 92),(R Z299 u78 78)⟩,⟨(R Z1037 u92 92),Z4815,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1584,Z5537,Z1584,Z1584⟩,⟨Z2329,Z6722,Z2329,Z2329⟩⟩,⟨⟨Z400,Z3618,Z400,Z400⟩,⟨Z1162,Z5028,Z1162,Z1162⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z6929 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1287,Z5225,Z1287,Z1287⟩,⟨Z2022,Z6036,Z2022,Z2022⟩,⟨Z2827,Z7263,Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z164,(R u64 Z3220 64),Z7534,Z164⟩,⟨Z960,Z4592,Z960,Z960⟩,⟨Z1467,(R Z5418 u22 22),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z6452,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z336,Z3495,Z7837,Z336⟩,⟨Z1076,Z4858,Z1076,Z1076⟩,⟨Z1630,(R (R Z5579 u62 62) u126 126),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6771 u16 16) u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z472,Z3672,Z472,Z472⟩,⟨Z1186,(R (R Z5089 u22 22) u78 78),Z1186,Z1186⟩,⟨Z1881,Z5768,Z1881,Z1881⟩,⟨(R u113 Z2612 113),Z7044,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4082,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1315,Z5262,Z1315,Z1315⟩,⟨(R u56 Z2055 56),Z6096,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z7333 u16 16) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37264 ok37264)
