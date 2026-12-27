import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114816759) (lf 90117) (lf 90117)) (node (lf 17044242358287) (lf 927840490224205876) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953542815) (lf 927847081589604392) (lf 12953542815) (lf 12953542815)) (node (lf 2056413) (lf 140752455139384) (lf 2056413) (lf 2056413))) (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 6715326490739862650896) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 9003083039456151584776) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955783) (lf 3490139) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446929) (lf 7822239225953552613400) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898083468) (lf 131955220676686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 828759099197292592) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 107212584484888) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 954875276826345500) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 140752454844436) (lf 1744981) (lf 1744981)) (lf 141303419314353))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 927848738104918074) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114259615) (lf 1008922871206674472) (lf 17114259615) (lf 17114259615)) (node (lf 6241755165) (lf 140753864745076) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885804043) (lf 3359031) (lf 2885804043) (lf 2885804043)) (node (lf 1342130966965346338) (lf 98965710602256) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128107132035269) (lf 105565599039546) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 8560172032700990390284) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 32439284441139) (lf 86864103194652) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 1004399483054063624) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152652) (lf 1099005863165591656) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691241495) (lf 13086556188) (lf 3691241495) (lf 3691241495)) (node (lf 16577388723) (lf 927828389891735582) (lf 16577388723) (lf 16577388723)) (node (lf 974931) (lf 17181696160) (lf 974931) (lf 974931)) (lf 9224480056519836713138))) (node (node (node (lf 10000343173) (lf 3440913) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 13825835086) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 936836692550746120) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577765) (lf 8855364976076177129488) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 109964048269376) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 792721505279934484) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844690577) (lf 3228021) (lf 114910844690577) (lf 114910844690577)) (node (lf 6863008549520194945170) (lf 116553870016540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 1004393985764278284) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 1153018272770555942) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 878307491057238046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 112160789856286) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 140752454991910) (lf 1630359) (lf 1630359)) (lf 17114783987))) (node (node (node (lf 4765048839) (lf 3473693) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 16107724912) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 112162266251316) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 8560081958509419560968) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 16040468623) (lf 774706007527112728) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947084) (lf 8855365006862502707272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 9002893894868871446548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 954863182198259740) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 950360685974847502) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 7674728341350577111096) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161560200) (lf 116561319460904) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824107) (lf 12080021544) (lf 12550824107) (lf 12550824107)) (node (lf 15101272217) (lf 1044957720908464176) (lf 15101272217) (lf 15101272217)) (lf 8523833459)))) (node (node (node (node (lf 155655) (lf 141304358772929) (lf 155655) (lf 155655)) (node (lf 1288081172555022350) (lf 1144013272338382900) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114341559) (lf 1144019866924613672) (lf 17114341559) (lf 17114341559)) (node (lf 1826971) (lf 1044949469739245648) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3244331) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061861) (lf 864770297587630096) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 112162400469046) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 7674485122781442850828) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1369155863667154960) (lf 105563317338136) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 100949364644900102929465358) (lf 9372026969911710318676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 936846589766008882) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 878301993096364056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 13825064988) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 116010289201200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818464107209818288))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 1008894837821472912) (lf 1080971125435793466) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362543153) (lf 1144037459110920232) (lf 4362543153) (lf 4362543153)) (node (lf 123160135106764) (lf 7674476113383164837896) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 10403029131) (lf 3522871) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 9371765723749927010320) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 112162668904506) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1153049057351761932) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 3178861) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319406406334308386) (lf 918821190502694940) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192783) (lf 936823494854443016) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 6789149506826970382372) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10268893319) (lf 107214866432028) (lf 10268893319) (lf 10268893319)) (node (lf 3825655861) (lf 11544018974) (lf 3825655861) (lf 3825655861)) (node (lf 581655) (lf 1044957720103157796) (lf 581655) (lf 581655)) (lf 7852433461))) (node (node (node (lf 11074117765) (lf 3227925) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599102173218) (lf 954873085252239432) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 17047060606) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 6493992579054663139336) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112709673787531) (lf 3342663) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 131951059927056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 9371864829330008408128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 1098966279941685268) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8929061901273685835922) (lf 139646432772124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 828739302820610060) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 9003056034351061729318) (lf 16175194319) (lf 16175194319))) (node (node (lf 84122774184073) (lf 1008895937332641822) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 9371900839435329765406) (lf 106115288703129) (lf 106115288703129)) (node (lf 729173) (lf 1004410480452206634) (lf 729173) (lf 729173)) (lf 16577781943))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 10847144904496058220550) (lf 83572547584016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 9371900851529957670964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 7674674271766769500168) (lf 876647) (lf 876647))) (node (node (lf 43432789794823) (lf 3391829) (lf 43432789794823) (lf 43432789794823)) (node (lf 1400975) (lf 819738698689347608) (lf 1400975) (lf 1400975)) (node (lf 130305886871693) (lf 131954818023496) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582820) (lf 1153052356423565332) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 864793387331960860) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906966728) (lf 1044957718626762766) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107217) (lf 8560226106682844512324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 131954482479144) (lf 3959676955) (lf 3959676955)) (node (lf 16845856939) (lf 927841584031383592) (lf 16845856939) (lf 16845856939)) (node (lf 1007709) (lf 140752455073840) (lf 1007709) (lf 1007709)) (lf 17114816747)))) (node (node (node (node (lf 1106053) (lf 141304291655872) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 954870335600754742) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1532087) (lf 954875276826345512) (lf 1532087) (lf 1532087)) (node (lf 1663131) (lf 1062977070374420584) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3178801) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 1080943082922639376) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 116560447045686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 747685508469276684) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 113259898847256) (lf 12953460881) (lf 12953460881)) (node (lf 8191291231262545068174) (lf 139654083887216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 1044936279357980728) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512781245968597014) (lf 1144037459110920220) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8117540287063797563540) (lf 122607895838776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8255348851))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453030032) (lf 13087752250) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17248559289) (lf 12081004596) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 6493893499862860808200) (lf 1040479) (lf 1040479))) (node (node (lf 11476787339) (lf 3326269) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 9371810759746200797200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 8855446063959214129210) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 828750301896310798) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 3309933) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617462112403) (lf 1144001175226662940) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418185) (lf 1044957718224109576) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 6789203550022498926628) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 112163272884252) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 6863008537417445982238) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 1004400584578973734) (lf 1777863) (lf 1777863)) (lf 134706416615636))) (node (node (node (lf 13221798021) (lf 3408153) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 13691805772) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8855256909476329340980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 6494001586253917896712) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112711552868493) (lf 3457353) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 810731499300290584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 9002749779680795328532) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 819754091852234780) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573265) (lf 1044957718492545036) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 8560118009296671146032) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 13087522846) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 102266124582952) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288921) (lf 1099000916034355242) (lf 6510288921) (lf 6510288921)) (lf 7852466233))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 819734300642738192) (lf 15503515783) (lf 15503515783)) (node (lf 6912811079) (lf 139650057355316) (lf 6912811079) (lf 6912811079)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3359063) (lf 87420906365063) (lf 87420906365063)) (node (lf 1958055) (lf 10200875032) (lf 1958055) (lf 1958055)) (node (lf 121509793800333) (lf 113263388508236) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1044925284241702948) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 107212047613968) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 1144016568389681180) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 122606285127700) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363537)) (node (node (lf 12550660251) (lf 139651063988264) (lf 12550660251) (lf 12550660251)) (node (lf 3959857181) (lf 864793387331960872) (lf 3959857181) (lf 3959857181)) (node (lf 1007699) (lf 1071979318806954034) (lf 1007699) (lf 1007699)) (lf 1144052310303654074)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 106113677910161) (lf 12214362166) (lf 106113677910161) (lf 106113677910161)) (node (lf 2089147) (lf 1008919572671741992) (lf 2089147) (lf 2089147)) (node (lf 6510321741) (lf 1071986468652433516) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803498022609028) (lf 3162419) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128457) (lf 1080958478233501712) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 936836692819181580) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833297) (lf 9371900836136794882072) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 122606285029384) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 936856485370658884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669491) (lf 819741997224230942) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 129757338665068) (lf 729159) (lf 729159)) (lf 16443662515))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 13423181896) (lf 141300197695649) (lf 141300197695649)) (node (lf 2089183) (lf 9002677715489687502856) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 109960827043856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 8560226076996030562318) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773261) (lf 3457393) (lf 97317584773261) (lf 97317584773261)) (node (lf 133602810945683) (lf 105557411561500) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418129) (lf 140752454746120) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291535) (lf 9002839860469435924516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 31337759301641) (lf 1597468) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 102265185058846) (lf 3825639465) (lf 3825639465)) (node (lf 1827015) (lf 1044957720237375526) (lf 1827015) (lf 1827015)) (lf 134705476960436))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 810742502000967812) (lf 15033720928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 102266661453876) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 1153012773199069192) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468651) (lf 900803493189877784) (lf 16040468651) (lf 16040468651)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 6789203541226405904404) (lf 7584161865) (lf 7584161865))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 3825639461) (lf 1144013269854748700) (lf 3825639461) (lf 3825639461)) (node (lf 114912724066449) (lf 122606285078542) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 1153035865627951152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969714099905612644488) (lf 107214597963816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840795) (lf 837768490630152232) (lf 3959840795) (lf 3959840795)) (node (lf 15101272277) (lf 1004403883784994864) (lf 15101272277) (lf 15101272277)) (lf 13872483031964266987576))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 1008885487810871312) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 9002947931467330224136) (lf 1876131) (lf 1876131))) (node (node (lf 113810124972175) (lf 3490135) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 139651667968076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 828753601639153702) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980840616371454885892) (lf 918841536031588368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025317) (lf 918844280247222300) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745107) (lf 1004403881905946644) (lf 1745107) (lf 1745107)) (lf 132507057856689)) (node (node (lf 1946329101) (lf 1597612) (lf 1946329101) (lf 1946329101)) (node (lf 173726729928732) (lf 1008908577555300392) (lf 173726729928732) (lf 173726729928732)) (node (lf 1007643) (lf 1044957721445335096) (lf 1007643) (lf 1007643)) (lf 1720444884563640414))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 155653) (lf 155653)) (node (lf 10551960965571011592206) (lf 954870335466537012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341563) (lf 1008911876090232872) (lf 17114341563) (lf 17114341563)) (node (lf 1810587) (lf 1062972120760156228) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 86871082516496) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1153055654153191432) (lf 1990891) (lf 1990891))) (node (node (lf 13892706439) (lf 3539291) (lf 13892706439) (lf 13892706439)) (node (lf 1369129474381381648) (lf 100065759117336) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028331806735) (lf 139651802185806) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 936845490254381104) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 878288798956634136) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 1008918473160097820) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045589) (lf 122606553661476) (lf 64327672045589) (lf 64327672045589)) (lf 141303419117745))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 123708011454617) (lf 954870335869190202) (lf 123708011454617) (lf 123708011454617)) (node (lf 2089119) (lf 14227767336) (lf 2089119) (lf 2089119)) (node (lf 15101305045) (lf 5239505895649074839560) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885902347) (lf 3408183) (lf 2885902347) (lf 2885902347)) (node (lf 1342130965958639626) (lf 6863008529720864587792) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912455598217) (lf 8855337977568157040698) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1153029266142167052) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3260777) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 32439284424723) (lf 819741997224149020) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412361) (lf 1004400582565707784) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 140753058922600) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691175943) (lf 98966985670684) (lf 3691175943) (lf 3691175943)) (node (lf 9076626847213796245654) (lf 954849988058611742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 1004393987374891044) (lf 679959) (lf 679959)) (lf 2007157))) (node (node (node (lf 11074084997) (lf 3457297) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 13087801408) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 14228488276) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1098966279136378888) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 113259361976336) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 828750302298963988) (lf 6912794663) (lf 6912794663))) (node (node (lf 6493974569610265067656) (lf 3277173) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929061901273753084066) (lf 123151745089564) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085573325) (lf 1004396184787566604) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 9002812839971183280166) (lf 16175194343) (lf 16175194343))) (node (node (lf 84628054252196339615170568) (lf 900827138461597726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 113260301500446) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002143725928598) (lf 1004399485335765034) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880247))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 30239321546759) (lf 17047249022) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670172896167502018) (lf 113261777895476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 1153018270757289992) (lf 942181) (lf 942181))) (node (node (lf 17043571204107) (lf 3457359) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400999) (lf 7822131139562495524888) (lf 1400999) (lf 1400999)) (node (lf 100344827939107644646129676) (lf 113263120072776) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 8560226080294565445652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 1008906378532012060) (lf 3557072917) (lf 3557072917)) (node (lf 123709085524113) (lf 1004403881503293454) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312604388730732592) (lf 8560172056890246201400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080612379) (lf 123156241842216) (lf 2080612379) (lf 2080612379)) (node (lf 12550824091) (lf 837769590141796392) (lf 12550824091) (lf 12550824091)) (node (lf 14564270233) (lf 1062972119417978928) (lf 14564270233) (lf 14564270233)) (lf 8523833451)))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 864791194952532022) (lf 10805829787) (lf 10805829787)) (node (lf 1581215) (lf 954873077803057192) (lf 1581215) (lf 1581215)) (node (lf 1728715) (lf 1062972121565462608) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3260715) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 918813493921382416) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 113261912113206) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1152999579327774732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 7822320290746845429784) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929432590) (lf 139652204838996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1098976176351641650) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 900827138058944536) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1008922871206674460) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 122607358967856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464106941382832))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 12482723875) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926222979120) (lf 16107044904) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826911) (lf 8559919828922833928200) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3178813) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 102264245534736) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 113262180548666) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1153055654421626892) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 3195245) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031301390908245950482) (lf 954849988058529820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 950373879711924232) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 107215269134364) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 7822230222052832739358) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 140752454975524) (lf 974871) (lf 974871)) (lf 13724904574675183108148))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 1080973874818842696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 6789140484234552836104) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552835723) (lf 3375433) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 139647641436176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 140748226986004) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1482805) (lf 112161729380380) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1004403881369075724) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 7674638261661448142890) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954929289) (lf 10603487262) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532897460) (lf 123155906297886) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385241) (lf 1004417077522071594) (lf 5973385241) (lf 5973385241)) (lf 1144050111280365750))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 711647907975233552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 8855446060660679245876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3424597) (lf 87420906365067) (lf 87420906365067)) (node (lf 1958059) (lf 837753097467265048) (lf 1958059) (lf 1958059)) (node (lf 114912724033677) (lf 139651399532616) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 792723705108496420) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 1008908577555300380) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265082710607389065360) (lf 1062972117136277518) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107185) (lf 1153055658179723332) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959644179) (lf 1335336) (lf 3959644179) (lf 3959644179)) (node (lf 1126002723126591642) (lf 1008906378532012072) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 1004403883919212594) (lf 761883) (lf 761883)) (lf 17114816699)))) (node (node (node (node (lf 1138821) (lf 1157564758318907584) (lf 1138821) (lf 1138821)) (node (lf 88521357598865) (lf 1008906383028650038) (lf 88521357598865) (lf 88521357598865)) (node (lf 12550856863) (lf 1008918473160097832) (lf 12550856863) (lf 12550856863)) (node (lf 2056347) (lf 1071984269629177960) (lf 2056347) (lf 2056347))) (node (node (lf 900799099506311300) (lf 3211569) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 9664004112) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9371900852629469298742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 792721504743063564) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686353) (lf 8265096191712208519192) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 1004379691844468744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639370194860933196) (lf 1062950677867495480) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 954862087049461892) (lf 10200834072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639155) (lf 16107044892) (lf 12416639155) (lf 12416639155)) (node (lf 9003002018649834406036) (lf 122608701145156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 17248559265) (lf 12215222326) (lf 17248559265) (lf 17248559265)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 7527172381168909221904) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 123157785346106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 140748226936846) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3342701) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945179827) (lf 98959536488476) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 1062972116733624328) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897103) (lf 9002812838871671652388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159239) (lf 116559171977244) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 7822239229252087496734) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 1004403883113906214) (lf 2023641) (lf 2023641)) (lf 134706416615604))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 954876383787122766) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 6789149491433807593480) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552835717) (lf 3375437) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669927) (lf 819738698689249304) (lf 11879669927) (lf 11879669927)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 9002758786880050085908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 7852171315) (lf 864790088797028380) (lf 7852171315) (lf 7852171315)) (node (lf 132505178595473) (lf 1071979316256817164) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 1153022671488221232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715631349897) (lf 1144021518340046878) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565532881048) (lf 105564659515432) (lf 105565532881048) (lf 105565532881048)) (node (lf 729161) (lf 140752455024682) (lf 729161) (lf 729161)) (lf 1693418338862825560))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 837748699420655632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 8264979114614571089974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3408215) (lf 9731956871) (lf 9731956871)) (node (lf 16040386703) (lf 1143997876691861528) (lf 16040386703) (lf 16040386703)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1098968479770247204) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 878288798419763216) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 954868679756480540) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 1004393986301149204) (lf 696403) (lf 696403)) (lf 141303419363505)) (node (node (lf 12550627475) (lf 1409059) (lf 12550627475) (lf 12550627475)) (node (lf 4362510365) (lf 900822184887795752) (lf 4362510365) (lf 4362510365)) (node (lf 679963) (lf 1004410481391730744) (lf 679963) (lf 679963)) (lf 2089087)))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 13087719478) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114292383) (lf 1080977167783411752) (lf 17114292383) (lf 17114292383)) (node (lf 6510321693) (lf 1099008066416705644) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3195187) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 11543904272) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 1044923083876270092) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3260771) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607889) (lf 123155503644696) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535523156041) (lf 1004392885984198664) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 140750643003460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 1144021517937393688) (lf 3691192343) (lf 3691192343)) (node (lf 12416639143) (lf 837756396002148382) (lf 12416639143) (lf 12416639143)) (node (lf 974937) (lf 130856850292846) (lf 974937) (lf 974937)) (lf 16846348531))) (node (node (node (lf 4630683653) (lf 3260685) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 1153027619828400288) (lf 1080976072298594380) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559947) (lf 3473729) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 7600977371862391160848) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 7600959383852160712768) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 1153035863346249742) (lf 7047274567) (lf 7047274567))) (node (node (lf 114909770817677) (lf 3482023) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 109955994943516) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 1004380791624548364) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573222) (lf 1153055656032239652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 31337759285257) (lf 107212987236382) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 105563719991326) (lf 3825639449) (lf 3825639449)) (node (lf 2023647) (lf 1062972118746890278) (lf 2023647) (lf 2023647)) (lf 1040503))) (node (node (node (lf 2617368583) (lf 3375389) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049378) (lf 15033983072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 105565196386356) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005126304) (lf 7674611221371986198536) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 918828891648401546) (lf 3539277) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450151) (lf 1008889885857382424) (lf 1450151) (lf 1450151)) (node (lf 59929625468941) (lf 8855355999663247949896) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584161833) (lf 9002812830075578630164) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 3825639445) (lf 837769590141796380) (lf 3825639445) (lf 3825639445)) (node (lf 132506252353741) (lf 1004393985898496014) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 9003056039848619868208) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822190145161576596) (lf 109964249595944) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8254873651) (lf 864790088797028392) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 950367285326413872) (lf 14564368585) (lf 14564368585)) (lf 1693418338057388088))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 9663905808) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 7527136373262611120182) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 1153035862943596552) (lf 1925351) (lf 1925351))) (node (node (lf 13892722831) (lf 3539287) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 7822230218754297856024) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707800064226900869260) (lf 8855392031758801862734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 140748629737510) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237060) (lf 954870333050617872) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 954873077803057180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728707) (lf 1004410478975811604) (lf 1728707) (lf 1728707)) (lf 141303419347153)) (node (node (lf 6241361933) (lf 819754099167117364) (lf 6241361933) (lf 6241361933)) (node (lf 173727132581916) (lf 12482723880) (lf 173727132581916) (lf 173727132581916)) (node (lf 104576584825608356753915930) (lf 1062972119954849848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 548869) (lf 141304358904033) (lf 548869) (lf 548869)) (node (lf 1288081172555055126) (lf 1008905283517022260) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1581239) (lf 1080969471201902632) (lf 1581239) (lf 1581239)) (node (lf 1827019) (lf 1099000917779185732) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 819734300642836496) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7822338321638029361206) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 720654015100207116) (lf 1925315) (lf 1925315))) (node (node (lf 13892837519) (lf 3318163) (lf 13892837519) (lf 13892837519)) (node (lf 1369155863667154984) (lf 102264782405656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100949364644900102929465414) (lf 123159530176596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1044931881311469616) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 107212584583192) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 13690830876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 122606687879206) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464107210014896))) (node (node (node (lf 1597579) (lf 3293443) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 1008908582051905594) (lf 123708011454609) (lf 123708011454609)) (node (lf 1144019870952112286) (lf 1080987063388209192) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 15101305037) (lf 720652915320127496) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033517067) (lf 3424567) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 7084369458605781860368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 8781587004781436207116) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 3309929) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 63225878470707) (lf 837756396002066460) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843434569) (lf 950360685572194312) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 140753461575790) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893331) (lf 100066497314844) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 1008893184392364062) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 1004399484933111844) (lf 778263) (lf 778263)) (lf 7852679253))) (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 1144021520621748288) (lf 55528088969221) (lf 55528088969221)) (node (lf 1630403) (lf 15033794656) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 140748226887688) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887797112474035109892) (lf 3227973) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 116557896908816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 7600977398250670227520) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 882793497827508244) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929043885775664726162) (lf 131948911853596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178595533) (lf 1004399483322499084) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 8560118003799113007142) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573028832560988168) (lf 918841536971112478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 8855392005370522796062) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288981) (lf 1004400584847409194) (lf 6510288981) (lf 6510288981)) (lf 17114783975))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 10846928731713944436742) (lf 684626310076760080) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7822338331541218279556) (lf 8265096207105371308084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 6789203534629336137736) (lf 827459) (lf 827459))) (node (node (lf 43432789811215) (lf 3539279) (lf 43432789811215) (lf 43432789811215)) (node (lf 11476983951) (lf 86871619387416) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871749) (lf 116561655005256) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 8781587009179482718228) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171301) (lf 12214255644) (lf 7852171301) (lf 7852171301)) (node (lf 132505178546321) (lf 1004410478573158414) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 9003056044246666379320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 123158389325864) (lf 3959660571) (lf 3959660571)) (node (lf 16845856947) (lf 864791188308672552) (lf 16845856947) (lf 16845856947)) (node (lf 761939) (lf 1071979318672736304) (lf 761939) (lf 761939)) (lf 8523833403)))) (node (node (node (node (lf 548883) (lf 141304291786976) (lf 548883) (lf 548883)) (node (lf 10805829775) (lf 900827140072210486) (lf 10805829775) (lf 10805829775)) (node (lf 2089153) (lf 13422362664) (lf 2089153) (lf 2089153)) (node (lf 1728667) (lf 1071979320820219984) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3309867) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128485) (lf 927820693310341136) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 8265096208204882935862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 720657313635139596) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 109961363914776) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 131956428636256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722662989) (lf 140749435043890) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 954846693886673028) (lf 918841536568459288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512781245968695318) (lf 14227767324) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134704470204565) (lf 122607493185586) (lf 134704470204565) (lf 134704470204565)) (lf 9445818463007429755056))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079184) (lf 12483584058) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953526449) (lf 17046683688) (lf 12953526449) (lf 12953526449)) (node (lf 794719) (lf 1152998479547695112) (lf 794719) (lf 794719))) (node (node (lf 13624254603) (lf 3244349) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 7379562399781945344016) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 8265096210403906191418) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 1153002877996924942) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3244397) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319405306755432466) (lf 1008893184392282140) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843434513) (lf 936823495659749384) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574827) (lf 6789194542823244169252) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 109955994902556) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 8855247890182446678046) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1004396186532397094) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134706483601589))) (node (node (node (lf 11074183301) (lf 3293461) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 13423370312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 7822239241346715402292) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474209) (lf 7674584199774221926408) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 95117487743109) (lf 3408201) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 711652306021744664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 113262583201856) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 6567779561946705330196) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639475) (lf 116559775957020) (lf 3825639475) (lf 3825639475)) (node (lf 114912858284177) (lf 1004410478438940684) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 9002812845468741419056) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954912905) (lf 10940039198) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845495992472) (lf 131951999451166) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288969) (lf 1044957720505810986) (lf 6510288969) (lf 6510288969)) (lf 7986815033))) (node (node (node (lf 11208417415) (lf 3490079) (lf 11208417415) (lf 11208417415)) (node (lf 12282290311) (lf 79167521783824) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 9002839845076273135624) (lf 942187) (lf 942187))) (node (node (lf 9731956875) (lf 3473749) (lf 9731956875) (lf 9731956875)) (node (lf 16040419471) (lf 864774695634141208) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323533) (lf 8265069198701746569292) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033582792) (lf 801730904363253796) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 46730922074117) (lf 1597475) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973740181) (lf 1080966172666970140) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 1071979316391034894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363561)) (node (node (lf 10671579283) (lf 548904) (lf 10671579283) (lf 10671579283)) (node (lf 4362559541) (lf 12214255656) (lf 4362559541) (lf 4362559541)) (node (lf 778323) (lf 1004410480989077554) (lf 778323) (lf 778323)) (lf 16846315707)))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 12214255651) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114292407) (lf 13690830888) (lf 17114292407) (lf 17114292407)) (node (lf 9224371956932425629850) (lf 1099005867393450088) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803497552822404) (lf 3244337) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339370061833) (lf 1143993478645350416) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485861384) (lf 8855446061760190873654) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 828750301762093068) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 8855392002071987912728) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 1004380791356112904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639371844329701452) (lf 1098979474886524984) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 954862087250813060) (lf 10939990040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957927) (lf 17046683676) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 122609506451536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577896691))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 12483657786) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3375425) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 7600959357463881646096) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 131953878499386) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 6789194530728616263694) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316510998665) (lf 3162479) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816485367955) (lf 100059182333980) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192781) (lf 1071979315988381704) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1153019372147982372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6715326495144419672198) (lf 116561319460892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 1004410480183771174) (lf 1777815) (lf 1777815)) (lf 134706416484532))) (node (node (node (lf 1105927) (lf 3473689) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 13826023502) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 9371765743541136310324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 7674593206973476683784) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 774698310208405636) (lf 3391821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450155) (lf 837753097467166744) (lf 1450155) (lf 1450155)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 9002803822876323872788) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 900818886352863260) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 1099000914021089292) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 7674728336952530599984) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428007049) (lf 98966985670696) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 112161729380392) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1004400585250062384) (lf 5973286937) (lf 5973286937)) (lf 1693418338862825528))) (node (node (node (lf 13745036271623) (lf 3227941) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 864770297587531792) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 102266795671606) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431687) (lf 3424599) (lf 113809185431687) (lf 113809185431687)) (node (lf 1958031) (lf 11543969816) (lf 1958031) (lf 1958031)) (node (lf 130306960629901) (lf 116561923440716) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 140748495519780) (lf 7315742763) (lf 7315742763))) (node (node (lf 83417800140907063963435012) (lf 878301992559493136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 12885426204) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 1004396185324437524) (lf 942163) (lf 942163)) (lf 141303419347177)) (node (node (lf 12550627467) (lf 1409187) (lf 12550627467) (lf 12550627467)) (node (lf 1423172670513905692) (lf 918836583665713192) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1007691) (lf 950373882933149752) (lf 1007691) (lf 1007691)) (lf 1720444884832141406)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 1144021519950659638) (lf 123708011454623) (lf 123708011454623)) (node (lf 1499295) (lf 13825065000) (lf 1499295) (lf 1499295)) (node (lf 6241820749) (lf 140753327874156) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3227955) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 6715425569931664982032) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 140748226920460) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3309923) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863632) (lf 131951596797976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750412365) (lf 1004393985495842824) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1044949473497514064) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 89620801110044) (lf 2080563219) (lf 2080563219)) (node (lf 12282388647) (lf 864777994169024542) (lf 12282388647) (lf 12282388647)) (node (lf 729111) (lf 134155385176180) (lf 729111) (lf 729111)) (lf 16577880243))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 12885426211) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 13691617356) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 828750301493657608) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 3506497) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 8855355968876922372112) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996939) (lf 7822320312737077985344) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 738678309751390228) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773257) (lf 3178869) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602945163411) (lf 112155286634524) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 1004384090159480844) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573198) (lf 6789194543922755797030) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10330428896601853558792) (lf 810737553727979550) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 109961766567966) (lf 4362543145) (lf 4362543145)) (node (lf 1826967) (lf 1071979318001647654) (lf 1826967) (lf 1826967)) (lf 974903))) (node (node (node (lf 4764852231) (lf 3391773) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284114751620) (lf 16107044899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 7822320306140008218676) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397715736690848) (lf 6789194527430081380360) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 918828891447050372) (lf 3359055) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450127) (lf 10200776728) (lf 1450127) (lf 1450127)) (node (lf 100344827939109294114947140) (lf 112163608428616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 9002839851673342902292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 7852204085) (lf 864791188308672540) (lf 7852204085) (lf 7852204085)) (node (lf 123709085556881) (lf 1004396184921784334) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 1153049059767681072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822186296669536392) (lf 112161125400616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959775259) (lf 1008905279020367912) (lf 3959775259) (lf 3959775259)) (node (lf 14564368537) (lf 1004410480854859824) (lf 14564368537) (lf 14564368537)) (lf 1693417238545760312))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061863) (lf 1143993478645252112) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 7600923349557583544374) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955787) (lf 3359067) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446953) (lf 98966247473176) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132620) (lf 116562057658446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 828755800662409258) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 9663963152) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1080973869248479260) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 1044957719029415956) (lf 1990867) (lf 1990867)) (lf 141303419347121)) (node (node (lf 10478164980977407000588) (lf 864790095440904244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953542839) (lf 900825483422728232) (lf 12953542839) (lf 12953542839)) (node (lf 1827037) (lf 1071979319209607224) (lf 1827037) (lf 1827037)) (lf 17249067255))))) (node (node (node (node (node (lf 90119) (lf 141304358904001) (lf 90119) (lf 90119)) (node (lf 1288081172555055118) (lf 13087703092) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12953510047) (lf 12885426216) (lf 12953510047) (lf 12953510047)) (node (lf 2056415) (lf 140752455237700) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432583) (lf 3195179) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 837748699420753936) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 6493893502061884063756) (lf 1990851) (lf 1990851))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369155862660448272) (lf 7822284261949826400280) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 100948774286038799349235726) (lf 131955623329876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 140749300826160) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 1144026463994478620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632900) (lf 122606956314666) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8892402629997261095088))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 864779649745617040) (lf 1008913531397734458) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1581121) (lf 15033172008) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 100065222246416) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 8265060181606887161914) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 1153035863212032012) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 3342697) (lf 79724190736521) (lf 79724190736521)) (node (lf 92484965266054652776169490) (lf 900806791724777500) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523123217) (lf 1004403881100640264) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218401956012) (lf 6494001601647080685604) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671562903) (lf 107214597963804) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813337) (lf 10603528222) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 1004403882979688484) (lf 974919) (lf 974919)) (lf 7852564565))) (node (node (node (lf 10000375941) (lf 3178773) (lf 10000375941) (lf 10000375941)) (node (lf 10773132748219717271556) (lf 918844288233209928) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663171) (lf 16107536496) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95117487743115) (lf 3293509) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 123154966773776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893197963) (lf 112163071557696) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 1071944682177413140) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 3342709) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061900174174208146) (lf 327708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858316945) (lf 1004400582834143244) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114734831) (lf 1153022670817132582) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 116558836432926) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 1004403883382341674) (lf 5973385289) (lf 5973385289)) (lf 17114783927))) (node (node (node (lf 11208302727) (lf 3408159) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192706764834) (lf 6715299469142098378768) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412634141899923931268) (lf 116560312827956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 7674647250169005228040) (lf 827427) (lf 827427))) (node (node (lf 43432789794827) (lf 3375445) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040419495) (lf 810731499300388888) (lf 16040419495) (lf 16040419495)) (node (lf 112713566560397) (lf 123158724870216) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 9003056024455457079316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852171285) (lf 1144014369366392860) (lf 7852171285) (lf 7852171285)) (node (lf 132506252353681) (lf 1004417075643023374) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363565) (lf 1153051259327840312) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595979) (lf 131952334995496) (lf 2080595979) (lf 2080595979)) (node (lf 12550758555) (lf 918834384642424872) (lf 12550758555) (lf 12550758555)) (node (lf 761931) (lf 1099000916437008432) (lf 761931) (lf 761931)) (lf 17114816755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291786944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579279) (lf 918841538581725238) (lf 10671579279) (lf 10671579279)) (node (lf 17114341535) (lf 927853678659469352) (lf 17114341535) (lf 17114341535)) (node (lf 2056395) (lf 140752455336016) (lf 2056395) (lf 2056395))) (node (node (lf 684626317392527492) (lf 3326251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833158153) (lf 1008885487810969616) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 8855392018564662329398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 738678309214519308) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 112160387203096) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 139653010145376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 936849888300892216) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 954862087250813074) (lf 927848735823216664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104703966975552176150) (lf 15033171996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 116010826072120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1990771))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 12482797626) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953526433) (lf 918833291573428276) (lf 12953526433) (lf 12953526433)) (node (lf 778319) (lf 720654014831771656) (lf 778319) (lf 778319))) (node (node (lf 10403045515) (lf 3277117) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 105562780467216) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 792721504877281294) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992841) (lf 3260781) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 10603446300) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 1004417075240370184) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 8560081973902582349860) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159251) (lf 109964249595932) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 98966650126366) (lf 4362543159) (lf 4362543159)) (node (lf 1827033) (lf 1004399485067329574) (lf 1827033) (lf 1827033)) (lf 134705544077493))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 1144024269602144328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336097181701) (lf 8264961099116549947444) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 8560027915313891016712) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112709673787525) (lf 3424585) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 83565568294936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 116561118134336) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 1409052) (lf 3557187621) (lf 3557187621)) (node (lf 132506252353743) (lf 1004417075508805644) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 7674674293757002055728) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715631349909) (lf 10603749406) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717040857240) (lf 139648580960286) (lf 101717040857240) (lf 101717040857240)) (node (lf 794713) (lf 1071979318270083114) (lf 794713) (lf 794713)) (lf 7852597305))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 15503646887) (lf 810727101253779472) (lf 15503646887) (lf 15503646887)) (node (lf 5302198343) (lf 131953475846196) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 1153022668803866632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431691) (lf 3539285) (lf 113809185431691) (lf 113809185431691)) (node (lf 1368207) (lf 900803493189976088) (lf 1368207) (lf 1368207)) (node (lf 130306960629957) (lf 8855365009061525962828) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033566408) (lf 828752502127525924) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 46732801155093) (lf 878285499884830736) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025331) (lf 12482723868) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855446076609906933904) (lf 140752454795278) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074417)) (node (node (lf 10671579275) (lf 1597480) (lf 10671579275) (lf 10671579275)) (node (lf 4362559517) (lf 1144014369366392872) (lf 4362559517) (lf 4362559517)) (node (lf 680011) (lf 1044957721042681906) (lf 680011) (lf 680011)) (lf 16846250171)))) (node (node (node (node (lf 1335429) (lf 141303352131776) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 12215148598) (lf 123705863954585) (lf 123705863954585)) (node (lf 1532063) (lf 1144026463994478632) (lf 1532063) (lf 1532063)) (node (lf 6510321749) (lf 140753059438696) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803498022609030) (lf 3260721) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728186064937) (lf 918828891647868944) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614661) (lf 123157516910646) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 882793497290637324) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607917) (lf 116558433779736) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 1004384089891045384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 140749837697080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 810734797835272222) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 127558315409512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846332147))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 12886310976) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 7674512142180183867400) (lf 1827023) (lf 1827023))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 8855337954478412857360) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 139650460008506) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3285391) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213615283) (lf 102258474024988) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 1099000913752653832) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324303) (lf 8560118002699601379364) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1253401) (lf 1335324) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 7822257243650597011486) (lf 4362543157) (lf 4362543157)) (node (lf 1728711) (lf 1004417077253636134) (lf 1728711) (lf 1728711)) (lf 1103514964915290292))) (node (node (node (lf 1006706695) (lf 3490073) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 14228676692) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 8264979113515059462196) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 8560036922513145774088) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918813498284261508) (lf 3440973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879669903) (lf 864774695634042904) (lf 11879669903) (lf 11879669903)) (node (lf 51132458639373) (lf 139650862661696) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047258185) (lf 1153018271562596372) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 12080021532) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 140752454778892) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 8560226095687728234544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6789122479188201341064) (lf 100066497314856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 1409064) (lf 3959840811) (lf 3959840811)) (node (lf 729113) (lf 950360688256548912) (lf 729113) (lf 729113)) (lf 1693418338862694456))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174565) (lf 900799095143366672) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 9371783759039157452854) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 8781587002582412951560) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3473751) (lf 10671497359) (lf 10671497359)) (node (lf 1071953479747289230) (lf 6715425574329711493144) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132676) (lf 131955086458956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 792724804620124198) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840614172431630340) (lf 900827137522073616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1144019866924613660) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 1004399483859370004) (lf 679955) (lf 679955)) (lf 132507057856721)) (node (node (lf 837756402512576650) (lf 1409091) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 173727132631092) (lf 927843783054671912) (lf 173727132631092) (lf 173727132631092)) (node (lf 614427) (lf 1004417078461595704) (lf 614427) (lf 614427)) (lf 1720444884832075870)))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 878307492936286266) (lf 106113677861009) (lf 106113677861009)) (node (lf 2089143) (lf 1144027563506122792) (lf 2089143) (lf 2089143)) (node (lf 6241820701) (lf 140753462091886) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885787659) (lf 3277107) (lf 2885787659) (lf 2885787659)) (node (lf 1342104577679573002) (lf 7527082309176361648144) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128106595147913) (lf 7379562422871689527354) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 7674638245168773726220) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1004396184519131144) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 140751448309840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563207) (lf 107212987154460) (lf 2080563207) (lf 2080563207)) (node (lf 12282388631) (lf 918821190502776862) (lf 12282388631) (lf 12282388631)) (node (lf 680007) (lf 17181179987) (lf 680007) (lf 680007)) (lf 16846315699))) (node (node (node (lf 9463472261) (lf 3375377) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1144026467081896012) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 882793497022201864) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3522881) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 112159850332176) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 8265042170506912530496) (lf 13893214411) (lf 13893214411)) (node (lf 7449927751) (lf 747685509006147604) (lf 7449927751) (lf 7449927751))) (node (node (lf 114909770817673) (lf 3195253) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 113254932480028) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 122606285062156) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 8560081975002093977638) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573011789929414664) (lf 864780749256523806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 8265060166213724373022) (lf 4362543129) (lf 4362543129)) (node (lf 2023623) (lf 1099000915765919782) (lf 2023623) (lf 2023623)) (lf 8523800631))) (node (node (node (lf 2617434119) (lf 3440925) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682161262724) (lf 16107044931) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 7674638242969750470664) (lf 843877) (lf 843877))) (node (node (lf 918828891648401540) (lf 3408207) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1958065) (lf 1143997876691763224) (lf 1958065) (lf 1958065)) (node (lf 100344237589254090412032012) (lf 8265069196502723313736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 7674728321559367811092) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 918834384642424860) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 1004399483456716814) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 1153055656971763762) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576584) (lf 113260637044776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8254873643) (lf 1080962874132037672) (lf 8254873643) (lf 8254873643)) (node (lf 15101272265) (lf 1004417077924724784) (lf 15101272265) (lf 15101272265)) (lf 2056315))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 711647908646338576) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 105565330604086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547))) (node (node (lf 13892706443) (lf 3391835) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 7084369463003828371480) (lf 62125695639569) (lf 62125695639569)) (node (lf 8707854107422429315212) (lf 8855446074954330406990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 140748898172970) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 13087408144) (lf 117108257235091) (lf 117108257235091)) (node (lf 828761849185206420) (lf 13422362652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 1062972117538930708) (lf 1728659) (lf 1728659)) (lf 141303419314385)) (node (node (lf 1302559) (lf 918833290969448500) (lf 1302559) (lf 1302559)) (node (lf 1581243) (lf 918839882200645672) (lf 1581243) (lf 1581243)) (node (lf 1810635) (lf 1099000916973879352) (lf 1810635) (lf 1810635)) (lf 17249067247))))))
set_option maxRecDepth 524288 in
private def p30795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac412d825f002a00b40248051009a38a47388e371fde1edc37a8e5b06a2399c1538fc69fdf39d472f8fed8ea21d6c7ba8e731fd71b1437447b79cea1a5c26c843f0d621c444968821118a11542c083510f6e399a7f4c26900b638ca7f3c7671cf53f9641088809fc73f8437a888f123f19bc415891e9fc31bd41504fdf8e423f7637e86ff0c293f6e43e8959112114063cc87b2899f095c1508e290dea0b1473a4257813e0a7a01dc4cf04ae39a42808e3706b600ea7ecc95b110d00ee16d803a9fab0554193489f9046227a7e5c23b1fa930be0fc809f07ea0a7c391cfcd115500ee72a82350a0238dc26782571cd21c8c73a82d51cb600ec016804900a238a473884db03f2027c34b84d9185e3f2c0628e67106e05541c583d710322264193403b807639e435884cf1faf08ec12e4fd5809209727e9c77d1cf51c8e72a803b1cf239ec3588235099e095c734823b0efa1c8c37886fb0e0239dc72d86c105ba38cc050805b0546221c40e887f04d60e2c12d83731ccd3f467e688369f93110c02886b308cd2d2e16e8e329263110c02886b308d100ee72a84cf04ae39a401d8930909b08d41334827904e213201dc501099e3f1411d86a704ba012401d88c39c5238dc0fc88c31ce100ee2678fc51ce2140471b86a70076399c11d825b04ba012471481f916961a6c7e48e5b013e3f2c2658fcf8e4a19ec3744fcd92b222127e4c7010e452d2e7148e710ef2230e73a84db09b22d2a01dc2350a0238dc26782571cd205543c9838b0656226440c88c31f8a39c421f869b0076161422987cf090239cc73d87810dd933be43f889b92b6226a280c04d099e095c734823b0a020df473c825d0d4e24c63e78e728a030134267823b04b113ee09c8e4089b714042ff84fa899f08ec16082bf056639d47148e5b1f9233bc73886b304be33bc73886b3058239d415f8e290566396c7e4809f0dea0d2c7e68e371f9e399c1b583731cf21a547348e37006607e404f86f5046e34b46948d2b1fa2206444282a507be0f742678713018a24c4482883c899f07e422184cb09b6133c233846b0bf6176c47e85931062188c4838645171d3f4601981f9088620dc42388ab018a0fec265846b0b020efc0bd4fcf806607e4221809f046e0f5c0aa82a5110a206441b8847018a05e4265858108d53f361a586f5046e0ddc1b8837d1cd2399c73c83d70f260a94442888910322084455889d07ee0ebc1944cef857e38a41598e5b013e0b0473a86f5046e1a5c26c8cef1f96399c1eb82a5110a206449487129f9700dc21f837106e638dc73c81f90b0a031422a883912922312677c2bf1c5200dc1608e7509b21a5c21f82b31cb63f2404f86f5046e08ec12f86750d6239e43898929125a20644108885118a0a9422a83d507ae16147338cef1c6d3f2604f86f5046e08ec00a802d00a209440268e711c6e10fc34b84d903f2031441b88391032208444288c5054a11541ea83d70b0a399c73c8fc78f320d1a12bc23b1f8a39c47e4802d009201347148e3704ae096c1a5836b06f2399c73c823902aa1e4c2c281f902f23f1c4234257809a38dc0248e29005a005421f823b0cea1a3435386ad0d62095c7398e751cf213642c284551186231440c882110fa245441c8fcb1cb6027c0fc80c49f970b6416b82d31cee38cc72a86f30d72016c11a866f04d61e4c1c483451ccd3f267e28e710476096412e834b06ee0dac1bc868d1c6e399c73c81550b0a08e43c987ab127a3f1e40c8899065a0f5c16a8e5a9f8b08ec02886b304b93f0e4a488749ed71a6401c824e9d071c1c05a82b099df056c1a34ce19caa0a045ea4cdb906e230c062817308a92a5e71482f91c66051c0868a968e53188c2ec86568e4f1c9c339872899b308dc02d8268958320fc55ec96110c92ade2d6886912a223d23dbc79906e61eda55ace4d06c638da559cab5157a2acc298851b15812ad666c8ab3156e147c55a4cd999b2336c2908ce099b314e42968cd895d30ef41d783bf15d12bfe1d983c115fd2af629e85330a4e33ba55dce8309163daa559cabb157a14945594fc180b21af41344e839cde1f3c7414fbf8f761f6c7dec42b1f77253c4a888b88c9f18d4328864f1006183c2874fb992a63ede49d88d09f6b18d42ef85630cad1bbe3bf86ed8dde19c43764fb38c6a15e42ec85c29c9f0a0413a8e4e9f6318dc7cb4ddb81560ad406a44a5894a12642e147e99bba376c2e1479b8b8618543cd868b0fd21f2a7d7c3eb0fdf1fbc3f6868a896f07bc01544b1896e16c42584fad88861634357846a9f57178c0ee4fa98bc6077a7d3c9091f4b257447448eb8c3e16240fe88eb12a2217a7d1c61b03fa19047d0c85d12ba24227cfc4bb09bd3e762638516900318e42e188010c2916962d585a50fe93e6e31b8475097e15042884f998c6a15247cbc4750a293e5623a86350a9214427c9c6350aaa189432a4f91897e13da7c7ce511cba0a147304f8d838a3e2e4328961109d3e2631981e90fca081c7c3c7f503c321b4488896883af07842da81d69f0b1bd43874f838d461b9a7c0c3010a7202fc0904f7f8c66078c7bb4f7d86420e327bdc5d7076a1f5a7bcc62d0b8a185c3214f77834208127bace771cea1d5472f4f738c5a14fc2e886469ee3186431685370c7f174431f40ad815202b430a4f6f82b60d127b6c04701ad) (ReplayFast.packedGroup 6 0x1a9c739825b89622f8436f8c5e806f0d1c73c825917a238a401b86ad04b6198433186670d221a6c7398e7100a23f1467082bb1cb6027c1518885111220644108837108e22741ec8e3706e2399c1eb83291cf60e2c3ba87ce87b338a404f86ad1cf200ec72f816303f200cc06080c5021204342658e7b1c8238cc1ec87750e411f3e3e78e548fa30bbc71947cf8d961ba21ecce291c6e00cc0fc82590d0a0f641fdc5810b0a11ac73843d9841a10cc0bd81b7044d096e01b86ad17a238a401d8e5f08520d1c73c82590476096c1ec8a9704be0aec1b88e5b1c6e08dc04f81f900660fec45588ad115e20644108823110a250441d82a3018a19b426587ab0b02161473887b7888611aa1ecc03717a238a401d8e5f08520d1c73c8259005a01440268e711c6e10fc0fc858507f622b441088c508a612043e78e731cf61dd4376425b806e1ab41d283470476399c1ec8a9704b601341c143d9847200dc01d8e5f0852096415d8bd51cb50a7603785c2806f00dc6708051088600ec72f8429068e39e473a87b7153e1a545e88e2904b20a7472d83d9099611ac2c087d106e2399c3c987ab127e250440e8821112622b41fd80bf06120bac7ba47d18b0238dc0fc803307f62d1c456882110920f040bd43d9806e338401d8e5f08520d1c73c8e750f6e2a7c34a8bd11c5209641ec8e6706e238dc0fc83fb115e208c4978cda87b300dc67080510892110c01d8e5f08520d1c73c8e750f6e2a7c34a8bd11c520e9412c8d2d1a520c7c3c9838302c63e14496892f1042208c4a088af0f560fdc1fd85810fa20f6c1ec81fb08d639ec2c48e4111ce23a42198831105a23f448485fb0c8212e427e864d19a53e161a38e791cea1a5401d8cdb1cbd00de738843f17a238a401b8e7509b20d1c73c86950076397c21487b7153e3e14228848109b61f3c7208e731cf61bac21986cb17fe09f472a4f85868e39e473a86950076397c4628821125a336e7f68714918724dc4a147b797a23f1454b804d11850a761a38e791cea1a545e8803b053a0b347e287b697a300ec72f842904b208ec0248a970572396c11b8a9f04be2f4471b83711cce2f561eb84cf0e471c8c1fb4bd18076397c2148049152e0b141a38e791cea2a7c34a82b91cb61bd411b80b91a5a34a45e885810b0a160c738844308d6132c38989291256206440e88851126133c15183dd07be029405085fb1c6623f4418883f023e0c2417a8f7497a300ec72f842900922a5c16283471cf239d454f86950572396c37a823704b22f4414b827d1ce639545ea870f125224b440c8821110a2124151800100160f040bb4bd58d961d443744bd1868e39e473a86950dea00ec72f8fed17a12f4e26580d697a31c3c1828bd112552a7e12c803b1cbe1a9c1298e73052e2f8254bc03b1cbe08ec12e86a71ce60a5c5eb47b79ce238a472f8e7509b613643db8bd5152e3dd413e82f31ca91ede37a82371ff50d1e1a387b7057238a415d8e7504b200ec72f8bd319c239c426d84d905d238cc0a3810d153d2f4e714803b1cbe0de41b98e691cce10a417482e31c66051c72a810d04fa0e2c542840515112f464ad88928f6f0d1c35882590076397c11d8fc504b609741be837906e6004c01680491c6e39a47338e2903f210a43db8e291ce200ec72f823b07aa0ac438082e91cea136c7f847b7847205541fa88ab115a2064410889910923f540ba83b117a20ffc5e943478d62096401d8e5f0476396c11b834704b609741be837906e6012471b8e691cce38a421483d7185d0d1e72d82370d62096401d8e5f04760d1c73a8fef0dea0b343db8049099e097c442888906fa0de41b98819104238dc7348e67112224a444e815508520c247ea832d060a04241c4838b0cc60a5c72a87111ce6132c36580d7003609ca3dbce5b0d6200ec11d83d7059a399c024837304bd0d1e72d86b104760d1c1ea83d71cce0dcc7e3801504bd0d1e1628e291cb608dc12c803b1cbe0d1c1be83791c6e39a42148c2e868f0b147148e5b046e1ac412c803b1cbe08ec12f804d1c6e30bc1a3842708522f64734841107950d1e1628e29009a38dc0fc802d013e08dc12c803b1cbe133c617888505f6206441b80c084b308ec1a58f8519b60f5412c834704be00547fe8e790f6e3f1c15d8e6707ae396a7fec34b04760d1c12f804d1ff90d1e7c28cdb04761ab435883471cf2396c1eb835d1ffe399a7fdc09f09b23fea12cc34b0476096c35682589fff39a41ea834b07260d0c1a0879902b639e47fec3671c6d3fee3888929103222141514ff99cee3fde17a8e329feb20ac4994ff392b221f27c2c2371cb60d2c11d83470d5a0aec12d43478f6e09641a38e7899b70d2c11d8cdb0d5a097c0268e3706ce0d4473c85011ccd336e1a58ce11ce210fc11d8e750f6e39e434a8ff304b20d1c72d8f8504be00b4024804d1c5238dc04f84d919b63f341524f858f6e39e412c83471cb639d434a803b1cbe1a9c739875b1f0a24a440c8885099d338611d80510d66097a12cce75069600ec72f823b1f8a096c12c8e710d4e01247398e2909b61d6c26c8c3b152e338417987869fe71edc73c8e75069600ec72f823b0de61bd473b8e5b068e3f1412c8e71009238a426d82ed1fe3136454b4347869608ec1a983671cce38dc026815b04be19d415383468f6f39d41a5803b0476)) (q (ReplayFast.packedGroup 6 0x34ac69787ab0b021614738805f1cea11e471481f902ea003400580c102120c7416782d91cee1be63a987ce88f3012c234846b0bc613c425a80ad03d711e4015405f86da38dc1b78e79006e3934119869d069600e41278877126e250c3c786750f561614738805f128e38a202fc36d1c6e0dbc73c80371c9a08cc34e834b0072093c43b893712861e3c037884b0cea1a0c1998875129224b42668e731cf610dc1e881b70f56161473885810d0e19f4456883910e22564442887d074a0c7c12081f907f205d400581eb018a132c392846b056e004472d827307be395413d805e899b19f433a86e9072b00dc726869d0ea21dbc3bc82679cee24fc73a406f848200dc72682331a5634bc72f826704ea0a3472a8e73072a1b2c139801d00da01bc1a0834906960db41b786750f3a38dc73c80390d3a093c43c86eb120a120425288c7055f39c421f858508a501be72f80371c9a099c13a8e55072a09041468e730d9609cc0358e3300da01bc00f801d046634ac69783d5099a0d141a5836d06de38dc73c80390d3a1be472d824f055e21c434589590d42221442c8e748df308cc050829f1112252443a824e899b19d43ce83370b860f3c2f186ea84cf099c26682e304cd19b60508898899b396c266887112b2221433680a10fa119b601b8e4d04660a8c37b82f11ced099e133895910e2133601b8e4d04660fec73c836f099a39d434c824904962ad4016803d02b620c473844cd84821e64423836f006e39341198d2b1a5e1aa40a8824704962ad434f86931ede39c473983990886013c2c684a508d1054635480371c9a00b401e8039006a39c471b8e29088616340a843fb84661a741b2824884cf395472f8241006e3934119888510920fec1a5836d06de38dc73c8039048e21d44a4892d118a133472d881b1cf6099c335ce770b071b0437b881c84cf10c47f387ff101d017e01b8e4d046600e41238877126e250c34e8d2d1a5219ac15186690cda1be413382690f56017c3de8583071a17ec451895d11fd19ae01b8e4d0d3a08cc003809f04d238a433586bd0f5639cc2c286a11ce2251e0258258903700dc726869d046639d437a881b1289133601b8e4d046600e41238875129224b434e84cd0e061c044a244cd806e39341198039048e21d44a48839128e13347144947806e39341198039048e21d44a4892d0d3a02ac15882bd05d6251673a8e771eea24fe379870e899b00dc7268e5f007207e42668929813a043406048c5806e39341198e5507aa2312424c88510fa00dc72682330712212413286690d82001c02d8e771c660a8c1768e5a87f7395412083fb068200dc72683d5046623164628903910a21f4150829f0cd2001c134485987aa00dc72682331fc223121fdc8851caa090401b8e4d0466008400a8029029e057c0ad8e370072216448183430cea1a0c3c7879f0f3239e434e8369049a21d443b8949126e24b4425894312520ac401b8e4d06d21a7449f8e7507f61c4a49fc0371c9a0da401c8d2b1a5e0af471481f902f216042c28e71007611aa494c0371c9a08cc4428e5b103a0a8c36080a11ff1240e1ea80371c9a08cc15088c490b300dc726887d1caa08cc334826900b6216471948c587c2396a44cc233053d21661748e5b0dee0bd473b4849806e39341198389072a395413a8266908f0dbc1cb815d068920ee2ed85c2906f1a8437448318b1a064a417c68b0e321ba2416c06f04e520ae0278fac904f0d2c11e80371c9a2ad41a783651cce39e41ca87991edd208e4158946904307d40f9802a903b08dc43e888504d2001c151481b854602847fb48198e2639d23c8c96112951a6e4448fe519b1199e37b8e7689df043418143d980b60f6413444e59036003a26bc7991cf10fd60ba83f5036e109c1e644cf846a09a402d84cd85d238ca1ecc6c1099d0d1e49f895b124109662c085851ce205ee221815189e611aa01dc4ef09ca185201bc3471cf200dc01d8015005a0124028804d1c5239c40a88e3682a7256444c41518b0a1a6c0fc8e6904b208ec6968d2902a20fe41ea815307b20554733836b07260d020a9c23b0f1e1e4c733836b07260d120a8c5850d3610fc4568821109223144a0817902f6114c22a87ab02a2054c2ea84d7099a1e442fd8903038a0cae4178858807739ec195803a899f0bac73b43d98f5605e4413894486570f6471b80371cd20d1c73c825904761ab412e825f05760dac72d8e67046e0f5c3c98155065a133c12dc89d1292222201dc3d91c6e00dc73483471cf2096401d8e5f1cea1a54195881d1ce61d6c12d8a5f188e2974530836b04a6399c3c981550f9e39dc3338899103224a449e871507f71eac26583fa8ccf096419683d70ccd1f3e37986b90f9d207619583471cf239d434a80371cd200ec11d86a704be1ba41b586b70d8a399c73b8f7504721e4c3798a5f0f9f1c3c337892912b22452195c3471cf239d434a83d91c6e00dc734825904761d443e78e730d4e1db412e825f1cee0dac3798e670e1e08e43c98155125224b440c882111322124196832b07ae0e2472d82b9086238a41e881f9006606dc0ba47cf9cea00dc734803b0daa1e1c12d836b1cce0d1c73c87930d2a00ec72f823905d60bc472d8e5507ae0a0435e89ed1fc5199e1758e5a84b71b5412c8ce104b50f6601b8e6904b208ec1bb8ce104be) (ReplayFast.packedGroup 6 0xdc726806f869e0572006c0371c9a08cc0068e6901be397c14482b710e2256443e82cf1caa01bc72d82e907b238ca037c2cf1caa0ad403782b710e225640068e69006e393406f8e5f0512160c0af8ff8859f0adc4388959110a00dc726823305c60bc417781771cb50ade0068e69006e393406f8e5f05120d640ae42b587aa003473480371c9a037c72f828904660f8472d835902ba21c44ac88850686003473480371c9a037c72f828906b2396c0ae887112b208cc17889031ca9037e15a82d51cb601bc06f80371c9a0b6c16e8e5502be38ca152c2df0cce00dc726823305ba0a9215ac0df001a39a401b8e4d07aa0f8472d8359072e057206fc00d1cd200dc726827705b6395206dc0db0026037a152c05f1c6501be0068e69006e39341af83611c6e01bc73c424d8d8e1e741d087fd0f9501be120806e82ef39dc71981758dee017a0aec0371c9a08cc0ae415f80b608cc0af82690cbe19a4124809d00bd057e119887d10fe25644ad8871110e0924330805e82bb09241fd82470d3239e40a88e7481b316c42d9864e818b24dc457406f82b60dd47e3405f81420a8a01dc6230b2500361c980371c9a00ec714803502be031473c869d001a0f541208233049a093c43a8877129224dc456894307f207e40ae8e370b020db47b7878f0f5500ee01d8e75006e39340af80c51cf21a7400683d500de08cc02f82b51cb6093406c803b1cea01bc02f82b51cb61bd40af824d006e393400683d50466000401c82a51c6e22141b6895911560fdc21383ca80bf057c01b8e4d00be00e471b836d049a30c202fc15f049a00dc726815f018a39e434e800d07aa01bc119824f10ea252449688ad07ee109c73d8e4100be04e418e40d98dea05dc127409d9f9a21c201dc00d013a0f8c01d40c584820dbc3cc8344813b0f94006403b82be01bc01b8e4d1a5634bc06c84cb007605d47388e290d3e00f404e80c5006e393401e869f087e057c119824d02ba093c2c0887908aa0ac648288c6818b00dc7268233018a20e44a48875049a093a04ec09f013a396c16b8e3282bb07e471b8e4106da073c0c740d9801a0f5403780d9056e0b0c72d8e2902ba0e52126c241006e39341a5836509ae0d120aec0371c9a00d41198889111e2524459887512660574739824d06960dbc158424d80de057c12083450f32133473c40d981b21c040af806f048200dc726823305a60b6416b8e551cee38cc360805b1fa61c9433a868d0d561a841a28e711ce60d2c01e827b049a09a4157cff310e1036606c802d1cb600341ea806f055e0b3c1cbc87112b222141cac0371c9a08cc16f83438cce0a82167c15d1ce61a847e742b19cf21a7412742af806e393411987790ed639cc73b815d0dee05de4388959110a0a8206cc0d90136396c00683d500de090401b8e4d04661c9c3bc876b1ce639dc34986f70d720a94444894910ea24640ae8005007219bc71b878f06da3dba0aec0371c9a1a4c119815c81b3396c03781771c5213ec06c4177806e393400683d500de08cc01a809f0e4e1de43b58e731cee1a4c37b82a51112252443a815d849e092c413815c82eb13a427a861482bf00dc0ad8e37001a0cfc19a814f002a00841ea806f156a057c73a817502ee39e412cc6a90f6505de01b8e4d007208cc34e824f10ea21dc4a48937115a212c1fa417583f239047148139058603520afc15b006e2ad471b8015004200341ea806f1c9a08cc34c8f6b10ea252449688ad07f207e47208e290272376c06b8e5b09960aba0aec27b1ca90036037817500de00dc726800d04820e4c1a187991cf20d040ad8e3706d208cc34e8039049e21dc49b884b02be053c0ae83cd03f206dc714825902ed099e5ed8bd907de2cca0bac4371cf505760068241006e3934119834306821e640a7815b1cf238dc34e803906d2093c43b8937109605d40db83cc801b0dbc73c836d1c6e01bc120800d02ba099c1c9834884cf00dc72682330d3a0d2c01c824f10ea25244968021002a390409c8ddb01aa035c72d82c3056109660148015004200dc72682330d3a00e41278875129224b46958d2f0b02161473882671cb609643558e751c821bd409c8bd30e25099e15a82671d0619cc382846b09e2185212cc5851ce216040148015006e393434e846b04b20ac62658e75055f1bd4389415d801a00dc726823306de39e434e834b06da38dc01c824f10f224144638877126e212c43a8949107224b403782411a5634bc71481f908f23954167827b1ce60e541578349002a00a40a7815d02f216042c28e7105621a9423484a50d8e1a2a158c6730562132c23542af806e39341b78e790d3a0db471b80391a5634bc1cb83990dda120425282ae88f30b6c03742cf86da38dc01b8e4d04660dbc73c869d069600e4127887112b221f403782cf08f21b0416c8e7688f300dc726823305ae3fa2167ce29110a21f401b8e4d0466396c04f82a30cd233645a542b18de200dc726869d018a027c72d87011031099e15a82b081831d4c49f405f806e393434e805e801b01bc1a5836d1c6e0dbc73c80371c9a08cc34e8039049e21d44a4892d1cf6003402fc7510ee61df4133400d80de0d2c1b68e3706de39e419980371c9a08cc34e8039049e21d44a4892d10ee24dc4a184cd1ce639ec21b83d1036e0ce43cf878f0d0e19d442588390482))) (q (q (ReplayFast.packedGroup 6 0x230638981bc90c723044314e759cea07127e7c1a7042602340ec4e838e923a0a4afc7db129625264b0863112be1fd2267c639099d22764a4889c9f8f0a943ed4fad909e25844af8f978fca0f927c7c61b0fca079416bc2d70b3a166c48c4f87817e3a6225bc213034e18ec18980f702960844043808b03da12da7c2c2131efb069c31d860301ee0842413c6350436209a738c07d1ce13dde2e787e505ad199631d84750a9a19927bac3b31ed71ef43ed4f358dbe01f422584949daf23744654e838c763a0a067c0cf00553a0e0828f968b1315cc2c44e7b82d2187c3d483429cf318d432c86551cef159c113424f8c66093a432c633085622d445c896112a221944a782051ceb16ac3ed4e73877a10aa738cbd3024639a646789511081399e23784929cbf237441f49438c42250a72dc86512c2252c3ed4a9787560bf4215425d870209741c1493f8f760ef431981990bae2a5c49f4825801e24144124e558c36078c3e7c6330f9d39060cc81c09c6718cc7194e37811a15940a54e338b560812712c5650f15376e03c81c49a5b18cc7bb425d809a0972367c4750d9d34ae2f1808d029a052c05380dd0096011c2578d298b8207620e7ced7039e3d4a66dc0fb1f292f463ed873517a2254a422c8c1108923764b088dc95330bf417d8a98838f210409141bd838e16740de4bd98ae617240b987a90c3e162a2d9c5790b652f5605f8521024105762bc815c97a71b7c2e9807d08de149c2494bd18ec224e649d8938913318b444c4b4b8cfe00aa55ac8b5085521662e58858953f3cfc14d8f8e952f258445a894b109e10ac3ed82990389297e2a58fb091332264418438f83360e3c14381c48b2715e42c94a5d8e9a3e624f6c7e5123318c448c49338bae24ca4a3c8cd0fad25160c481810055250e05f81fc928312fc30a42b58b9e3de43d482b4927f21944af82050bf21fd2499c1c101861f5a42ec85d12ba253240cc8190fa524667c38204920706ac478c5dd03b5093e102824f085523a60468fa891c718d44058826919b3e944a648c78116021c01548c58f521f5a450c96111410f662b986171ef21ea41ec48bf8fae1e463c888a0915f10b44a548ab88de22a64b088f10b5922963e087c50d15228e18f838c913311ac215488d8bf20f92443c7a30fad221631a85610bbe1952440c8c1117d21f64b388759276238a437c55f09f921b603d81c490b305ac0e0484981b6211e05f8e9c907b0f240eb48398f7a0ea47be48318b9e186c321482d8c5a1ef43f287f508aa190a413c5670cb5164e0c38592903f174c36c87da903b15f430a481b8aa6145240cc5a709251ffe312855b0ca91ff603d81be8fa3186c1f144d7916a22f44b0891110ca243c26b8204807715e401d47cf87c6066448982050f1f230443747798c4a157432b477386ca3cd23b7c869071a1dae4a888a48e53186c2e883e30e4b0704389c90b0e23254442941ef92c207ba382c5ad109e258447846f1916a22f44b0891110ca243c10285eb0c85092e125895e8da325244a046cf8e8a143a252c4a510c919ae2e8862d03d213a410246678afa1f9c3d0466581f2144232fc5790c4e164a327c5790b2516ce22b858e8b0706841cc44fb8af2163a27ac911121d13c615b885089d33e2c0e0409983320e6204bc0970022026226bc59d0c85133e3a38802899b0e9c1c642d78c620b5a252c961120d07be31881ee85af190c483896103df21944af82d681d707bc07582108687172c2b9834288f32304454446b921e244445e4455920e10b64b0895e87eb042c0fe43e58c621efc3fa43e38ba2190a1f0c47509690f667d3858a873318cc0f48204872f02fc03d8e24872b12541b0c8e906bf257446643558c3e15cc2e2858b1f4e3de21a1c58b03820b66474895d10a10b5e10285ab0fe90b4e0d581da859f244443642b792ba217215ac7d7054b243c4888954849f2194125c96111690916432896110b5090e31a872882ef00f4125415d8c4e115c2c84151877e175c0e2414f8da21b3c2e1412b847a1b4441640df8d321c42061c95500df244442b400d82560352002c00d000a396a006c06f006e393416a82e31cbe09d472a400580de00dc7268233000a252444482a51cbe09d472a82f105de05da002c06f001a399c01b8e4d046621d444089190186037c16d82dd05be39547198e7704ee016c37b86c11cd209ac2168389000a39e40a783cb1cea0d2c0a8824e800b08cc1aa8793000a093a0a7c0371c9a08cc0a740df8186227443a806f006e39341198e5f051209d47348e5505e20bbc73b8e3302ea223c459893301be25120a7c3cb06960dec7b58e3681bf003473380371c9a08cc0a78e7906aa1e4c127800301bd053e01b8e4d04660544413824e8187227440f806f001a399c01b8e4d0466198c12180c31c6e055406fc3d70659030e01b8e4d0d3a39e434c8e750d3e39c403782450cca1984119804f0b1a3eb426584f31c52027c151888d120a20f406180df1cbe0b6c16e8e551c6609dc02d8e69001e0dec0a7819281bf01bc01b8e4d04ea04343e88e5480df003473380371c9a08cc06f8e5505c60bc41778e5b1cee38cc0ba8889129221d403740df801a399c01b8e4d069e037c72d80371c9a05740af88711c66256417a866a800b001433740df85d639dc36084cf10fa2564438800d1cce) (ReplayFast.packedGroup 6 0x112c813509b88d21aac27e50998dbe3dd284bc545097e40ba7c8c5451f21206603e86df1031425636f8bd6a1271d2440d4e4f81c2393a848c4a50c811d8628581110ec1423e19d87a0a11b16c42e081dca11712fc28b5089834e077a843c5a90a0d421628e8f3490af215c2c550838e6a142c28485a9210317dc101507f88921e8c27d5059817e416283ec19b076a216283dc44909bd41e643a89670ff10e56225861d072a162283bc0e51f1141d64a3858aa0e7012c23350718c62066c3df88c912d21fea837c50520db21f43fd506b8e222562834c46f01ca41a44ac5001a002162a834c8cf0925419e0b18590910f221c327506580c6024282dc7bb20b5418e0489061803a062a82fc87510d541762d587d6a0b71cd43fd50598c420adc46a81fd0bee137a82bcbd90f52251a199c7c306661e8282ac5f50ff5414e2fc87f4a0a32af4216888d911a34b24adc5d912b5248648a8920a09f15cc25a84b108da11244148fa50b0d030e81e80c31ed541360208090a09700840c55049865625aa811c67d0f6106be0d7902292b321a44708958a08f40f40618f7a921f243c2c35037a06e0f92822c7e520871eec3fa4fd58f463f527b5c3b51ed5410623a8510a07f130c27c503d83360ed40e2503b88de141a47dc8fb124140e60228464a06f25a41678208a06b03ec289503381f6052a818c19903c6080a817c7490a2540b630d864303c6241c55e8202848b0914101502b88aa190a814c44b0b12137446c88eca03f185c3d4901ea04f16247d289090c810d8630e844b06c216222fdc5fb12d106b60d6802aa04b203c32e502386620582357c6af08cd1ee625f850e8f6b1ee433a87b4a04317dc283501f8c823e9c2c5501d835a058280acfc9070d20ce310816b10b2112c4194825904a23f2808c6a508cd401e3a98504a0030b640df4fc19f821f4a7f0c6d909293e8e0e287111f453f062d3848c9f47242c1944f77957a241c1944f3589761412738c04f08cd393e25f851090670b642c444e58e6a14120b3c6a508c500be0178167010613944194c2f8762404257fc041008a16420d9c1b312c301a42e1495d86263c0a4adc6230ca90e3e1d8838e92b318bc80a49518bba401a4a7c5271ce11ca631687288de318b437844d78c5a135a49dc237185d23ae2b988ea926f18b47d149358bc64002495c1e91eed249e2e38f34923b173c41646cf8a961b3a40dc637103505de34f8176906318b441840c18d1e030202fc23500bd246e1de8afe922f09fc7274911850e3f0212bc23704ad191e11b8fe0840f18cc1034265846a0992194c62d0c8d08e611c8328865b08e4196432784720c9a134c23504d109ae11a826a854708dc151429f846e0a7a150c2370541114621f845088a710fc229424984660922283c62f0a0d162e2b9858a8b0f15cc2c346458c5a19123fac6310fe9080e3198202841318cc10447f78c621fda3fdc6310ff51436317850c8a1718bc28545058c5e1412284c62f0a11091e11982468bf724442fd48c99222232247dc95b11f513964ad84e490e7256c439491592b624aa46cc93b11b1210e49d884291e7254447948f992a2253a47bc95d11ed23564ae88d49167258447c4473916611ca482c8b3124d20d64828834909724dc42548ff92b223fa480c959126919be48d866e91ff245433748fd923a19ba47dc9170cdd17ee48085fa91f323f42fd48f791fe17ea2d6c8f70b5923d647d85ac91e723d42d648c991f216b2414c8f30b5911ce4648472801f20a4007501b8f763f3e3f281e91231081631982048c8318b432045b38bb6189c2d947f98c621fe27bdc7bd1ef51de631a87789f3b178c7e74e838a963a0a471c22511c505d611b81749c9b18dc7ce425f8476097a231c44308c511a622184688f4315f43d041618afe0582139c23d04e5196e31a865a8cb318d432c46578c6a195a32ac6350ca9165e2bc85968b2315e42c845958af21652264c44709911196221846488cf110c23345118c6e144232ec6350cb911fe222847e8a2718dc289450f8c6e143a28ac6370a29145e31b8516900718e44014037806e39321a4c24106910d161208344868309041a04f6f84823dba108c63b042115562ef85548ccf1f043334f938bbe3e4a80cc1a503b13cd62998f34a02f11dc2e15015840617dc283501388ea153425a4191803a0642808c19b0c7f174431681c50e2618fa335c1990cd5403e01f808ea01b19f4374500b83360e422c7c6df0b1d402631b84750b85401e0ed81df02fe231a075c63b01d53ff6039890f889212ba468c19b0685155631a86250aaa195a429c2ff0ec11ffe31a87fe86bf11bc7cf848f06be23521b0c36109190f8e31683e3121e242c488895112aa214c73a47d18c5a1f4242bc8cd0fb9163e2bc807f0bae0f047fe85ab0b4e071442a885712762444468895509221f7422487a30b1d401649d85a711a2124a801c8cd0fb139d62eb83c100fe1b7c73a46438c5a190a800c565011a07642e084b49fff0ecc3de87d69ffb15e42eb83c10dbe3fec3ed85a912a6255449d891111a2215c24881bd0892058c2c84ffb8bae0f0403f86df1ff307147fbc0c30fb53fc610b81da9fdf0f140c389029fdb18cc0cc82049fd3148c73348658db621927f3c71103893f8e125842a9fab058c3274fd38b3a2192467c951119d)) (q (ReplayFast.packedGroup 6 0x470e18288911f9a0a8c05082f51ab147066c386090c0e0dac6c683eb237f0f5c5fd51bd806a091a8dcd1b91bf237641468da6a377178432c51b9a37237841488da4a3730a2414b8da8a36f0a341498e5ca36b128c7e44eaf9d5e0a8a8cdc05b0d7a3cc61838fdb04d13b668cd8ed906c63cc28cdc351069e3b3a3bcc5e104421de27bbc0e50a563ddc10351898bc2088c0ed50d9807e049c8c447418df61c820e4c065039246c2234c74108f6143a022c4a90d4a011423450a38a424362728c5cd06511be634786f89c93174c36c90a294a71cd427287bf20f127862ee808b030a07624c7c0450d4a12a423348af8f7622ba4bdc9e1138e25ec5248e4914a526164c28983131e262c4b78e4981ca253a5becb7d0db62cea5a2cb450db22cea723ce49051a0a0414c8e469c933924149827b1ca139268cd8e48a367005406b51b1808202528d7c38702b60d228d6c011003a063206ec025003203728d5c4ed0ad946a60fb8614a34f1ab47eb51a5908a244a8d1c0bf024946861d99198a33f150c32a519da122080a898d1310fb5466e1438f26a333173c36d8fc70c85465e056917d01a9400e36d9002a32b1ea480151938c46176432c46c78d8e1f2a8c8c5cf0c85463e0b1917ea31b1864320518b8096462605380d68e27174429d807b06521c4c81e48fb91f61b82028c04d00a21642896c1a10f7a173c89690f7a1ee190a499c8f90e2224ca443c5db0b6605743d18163110d461e435887510d218cc072846f11e617bc28351858bae0702871c5d721c524ce2eb89331ef53f562fa850492673f540e048878f7a24ca274c7bd0bae160c0f4886909d223e40b18886a3070a9c16450e5a1ca3dfa457c7d7115e1fea8c0c4c7005545fe2ed815ca2fb011c0258590a2f703b4079802aa2f3174432151778dc2241443d51758fca3bb28b9c60f09ed45c62da85c1096545be8738d2ca2db3dec15287d081eb11f407a851088e71aec239516b834220e67cb9127107145a67cb8bc8a2cf09841c851658aca053280ec1ed2039458e0d0914903d2229c167820288f32f6423c9148924b1b840418835124945860cd8728a2bf00fc06b515d8976142282bc5c920ad42b68568868a28b4524814d1450b0506c639a87f8835b06c40d644e58a6212ec23784e4a00f14c425d900720514536312914ca2b705ac2e581e309d12c2e2e485d3161545660cd81991645455e3de87bb16cd232646487daa2ab177c2b184b4a2a7232c24748ab8c5e22aa892c625224945462ef85630cb9453e4658492a0071724801858aa29b157432d514b8bbe158432e4947928e161a8a4c1a11071451e2648614a28b0b3c4535143914e0b3c69644e9834213a469651418f7a1eec64e513f82ae06d20c8c011032144f60cc84e91fd9446e02787b69ebf25947cb4f3b8bd2190a364c6c90d8e170a3b9cf3b06a61dca79dcf5f1e753bce4778ef29ddb446c32048ef86a63bb223cc47911dd1c963928f709e17066c0e04ef39de63c2a89dc5c922731ea430e9074a26f172430e87a90f7a41d289ac44b0b11324e3dd87bd192544ce3eb9131854a190264cc7bb0f7a3262717c0e51c5d3bce1a78ef29ddb0d94776512f8a9e196a896c5eb0bd224627afc34f1ebd44ae15382c6a2530a9c1f5512788f225aa499c19b126544962ad865aa2471ea458b51219ef6447e4578f969d5f3f644494e2f9d0a38bc08b8eaea1e743cc256511d82d21ca287cc16921f127b63dd819903c627b288dc949120d3e9e7d38bd8832b0f0403c81bc831f065400a818ea23305ac3945111876a05ac3948c44a003400462151019f16160a800caf5186e2d3c8809111043a44645d4911103c606643dd89ed07fa30d21fac19903c6172c0b5861f2002162c47388ef157a218c1fa8202a23330dc88bc409189144564048c48a227171c814511195ea08745d48c33221f41f4886cf8b1efd442e0b483bb0e51442602480d4816302c40155101969e440c8808c42a20f041428b5101a20230dc882c407175144066228f7912161c448808af4a2072d3c57a8e551889440683e8c32a1ff0fc461a50fd8a9e1d243c550fb8bfe195287cc3a70381376e1e08ddaa1ef414448350f58a8a144a879c0450f6d43c62238614a1df1ac43d850ed80fa048a875c6170c8143a63a2850ea1cf12947bc50e583c21fe2871c07b0db2030a870c8a70ed60b3c446c9651119437e3dd87d688e711cc00750dd80f22f5a47ec8fd0562114286dc3c10db61f72840c0e52102142286cc0e5023d435e0728202a1ab1b6c5eb4c2f80f230ba869c7bd07521f62868c8030e56430428550ab8db2174c3dd8631097611bc39a850511c221d485589670be21fea867c5d308de18bc0f180e50a16238447290ab0f1e168c10150cd83c60812865c47f0b8543260d08fcea18f039481d50c58b0e23343e950c39166234a855c8f9119e23cc3ed8493032e0e9485550c191ca1e3c10348c99192255285fc7bf11e6259285ecabd11ba421e8438202a1772f543aa84e09f071a8c7c190b98cfa1eca755c0bf1d5542de3c789569f433e8432150b592aa42ce27a86428f2f1e5c3d950b18352024a857c3a90fad42b647c87d6a15701cc0ef50a98356077a853c4750a1d42960d481d8a14723e44678fc0a14312ec459509f8096119284ec46f1e69409e30b85c50a5e) (ReplayFast.packedGroup 6 0x119c44a882b1c2a263c69b48959a2e12a46be4891846622544488fc31f9a05dc1238249000200c401c868d0cc21a4c34e869910260af4151858d9b9235d46e884f30b1a446a409caeb1c211fa605084d1069624343a88813112a3f0c12387e90491204e31c8635060a355c21388108fd31a746aa86931aa21a7c6a680310072344c5598d3c81431fa416a834b09a21fa454788711f9a204c5ff80a102be0b7c16e8d6c814302845fb4bff85be373a050c0a105461bd48e182c32381204e54788711f9a3fcc40986f702ea0a8c003891517ef0b7416d8d5a8fd31344094834b1a8a2fdc1648dc30fd221c47f98fcd17fe379417882f51b5e057c6af4bff8dee05d41518d5f000e0bbc48a8dae97ef3514268834b057a378c34c824917eb21c47f982e905c60bac6af8daf1bca2f9e02d89149743016c1324b9b909a0994360805b1bca0bb46af47e9846616e42dd85bd0b5e05dc12383fb0fd200e46f384f3105635da547c23302ee091c124803100721a4c34e8699151e2bac1618d4d1a2634f45598d5495d734cc6bf8e1b1c062ace2c6804490270c3c18586390c6a204c6e94a9180b609a2547ce1105863542546c6c50c6e18e437d87650e9d2a2e7f28268950f0f140ef49158d8209a2268c12909a2360c2198daa89a304a431c8635102236aa0ddc3c5045504a609482b9122a355c21986390c6a20446ab413f8d821d547984129922a1824303863b0252350c0dd8073027e058c1b881cd07d6351c26883d717362bac0cc85d1037e214415b8b3702bb078c30d81fc827f04a40dd8d43122a18d431d813f084e05741148109062a04bc6a28d3b01423abc18186690dee22546a98fe519b20bc46a0415d922a04a40dd85fd027e094431b86050c6a087c0ae8d4f150e0b3418b856d0ade128c27f4a87921a1dec6ab490d8c7218d44068d5682bb04fc31b890d061635141668a7f02ba2a142958537181d2a1631b863518321484609415d8a3218dc30286350bfa16bc38f815d09f201146a8875f184a14ac60d4a7f8c6e18d45468a8f151614a438f8a90921b146431b86050bfa024c02a806300ce34ec6a0890d1a8a0b0418b84fd1565243608a91d0827f18dc31a863b045608b40e9808d027e04f46a58d4f1a8a10a46018c010a462ff20ddc1291a86182430381bb07d646fc6a3464783ba08aa0ddcd130b7a16bc1b8836b1a7a07740dd8d4a89a3350c30486070c6a0fac53f8d468253245430486070c6a0afc5ff84d10252243432383eb1baa29fe1eb8bf8921b18ec31a8ba50c6e30640998a8f01ca357c05391c882530afc2688bff122a18dc31d8129121a191c0998ba71526039460e490d8c6e182430383eb1baa0f5c6e28bf7150e04ec0688ddf0a3a2fd2323cd210b7a16bc1b8836b150904a616282bf09a2378c5ff89150c6e18d42de863b0b5e357c09480a7020e0154031806b1b5e29fc4868be70712099443f8fd9183e191a486c6370c762e842958121107e210c46e890d0c8a0ca42f38c1697cf348431c85bd0c7616bc6ae83d507ae10946ea842f06e22a166ec81dd1aee06ee0dd8af094ff0afc6af80a70c7618dc094810700c629fc5f38c29225a2a12614c6350b7a18ec2d791c7150e307e1eb8dd5080a0dc41b581dd045d134648a863709a230a48e58a7f17ce307c54287bb1f12471c543813b01a204a45fa8d670a3a2fda8e3c6090c0e471a60fcbe7225a29fa60bc5990a0d2f9e31b8639183e2a5409d80d10252473460b4a7f8c6e18ec5d08a7f0276034409491cd173d2a1631b8a8517d204ec068812917ce473628e8d66a39718d46134c2989a247348e58c2923a71eec7c44c2983d218dc31c86351852307c29591d3120e2af410351d38c7218d461491cf8b9e0ca2875c5c521d5472e31a8d5d184d471e19783ea9abb2fec31b86090c0e17f42d783eb065e0dc41b9864f183a2fb4611852b0342171487584a5041113465ff891509a204cc6ae91c707fe37148e591cd8c762e9a8e5c6370c7218d40728c1f18323e3c59f51c7922a3fae31a863b0459371631b863b173603945fb4d5d858a18d431d8d5d0459134648a8bff09a2109c05082c504a635740888d330dea0a8c7e68891060a1d443aa875b1a6a3fac6984d5d884e028475783030cd21bd437b88951fca33648e044d18c6a18ec11682c504a6182430386390c6a18ec09d80d10456472c30486070b7a16bc0ee8371030e0fac88d8c07085237ec6f58df71be60f5c2688ca897ff245431b86350c760acc8e391cf1a3e37146ae811123a608b48e6813b01a2371c6e584291806300428e8bfea3a7087c5494dc58c6e16ec31a85bd0c7616bc09480a7020e01ac1168dad0792371c0ee83711b8a0e8c1c58beca3a3109c31c8635152a2a3c53683030c3622541ff8fe5150e247413251cf826618d431d822d0866374a8e6c6090c0e18e431d91cb86d60f141f58424a393018c0834a8b8c6e18d45478a8d0a3a2a2a8e3c6370c6a18ec114813b01a2372c6138c1d0a3a3052159c2b31b860afc6a142b385660ae46a251c58792076a8e1cd4505be354a8e0ce1905e236ea757ceaf060524561298d3f05720b1415f8d871b32362c8e08d91085224546cd91c30ea21d6c7f58d96a387362c6c884290dea470a48ac6f50eaa0c1444888931f9a245415083d71b1a0dcc6ce86950e1d)))) (q (q (q (ReplayFast.packedGroup 6 0x27631a8c271f1e2d1a04dc6171255020e2dd86390b7a18ec21282ef074500f631a863b061a08b201cc6390b7a16bc54a8af313e2231c0ee403180b22452005c6390c7610941718389173636ba003c2db0745000e3c9823880031344094834b01420be400080030062091c43888731fe63f34449800700160b446a98a8d00723542005c12909a202840008003069600c412388711fe63f344398893000e0af4005402d8c7218d440a400b8c7218d40168303060e109c3a8800b102a387a016c111023a0ba431c86351ada359c0058305084e35bc3b88814800f0be411982c9058e00b401e8083151a0bd400381111ad224446ad40078df62a3431b86390c6a0c1c3a8874f0d6e001c488875f1b6e13b46c2813b0ad9020e31b86390c6a18ec6de805904ca09a41c4866905420f54212842706060c14084811d0ea2026a01ec2ef0c7218ec01e8d6d022219b418183d507ae109c6f8839d084900f631b86390df61b343a787510ed20c1c088811d1acd00b66e78a8d1b9a24441788dac8007000405082f909a204a41a5800305920b1c0168dcf1a6a00f402b8d6d02be36f401f86370c7218d431d80831c261a4c124887110e63f34449866d07aa0f5c6f8839d084a109c18287510ebe026e8d58e0c8107019c04984ab1c1a045453f40578c6e18ec041402d8c6e18ec546802d1b9a34c402b80831ad1015e546815f05e236e2016c02d1a3e0bd468a815f05e23472016c693049221cc44986370c76015c04d802d0107029c04e402d8d2609244398893005a020c182409b8c6e18d42768769026e15b2016c693049221cc449802d060e020e3af8dcb1ace057c6db40578df618dc31c82f30d9a1d3c3a88769060a0c1c016c1090059000e00084d10696000c15e8d53151a3544349824910e23fcc01cc03905ce350201cc6bd04d2016c1768d3a8007000405082f909a204a41a582d1007221cc449834b00060424183803910e23fcc0058d35007b04cc6cd4003869618dc31a8003060a1d4401c88711fe6002c69a8e190eb61d747098e0d095615ba005c7510c6e18e438182e70e9e0bb435b86c5000e1d6c6b58a911b75001e6dc8a911ad1000e213834b0c7218ec1538039085221c402b8ff305d210941758d6d07122e82000c00105d20d2c26880a10fd2224400082bd0006001c0058305054e00f4213842900ad002e3aa800b1a6500f601e82af0071001e0848007060e1d5469940578c7218d431d82e3084a36cc6c283c5045d00f631c863b0d822f9c4268d6b07121d542128427060900e61198177048e09241fd80390d261a64409402d884e18d431d8429007a04546ac802d1ac500f631a863b1b2a37dc016c1d3045d001e0848137000e0c1a005c6370c6a1d443aa8757000e15bc2558e1080070af41a588910006001c1838111023a0ba46b340078eb21d547054003869600c4123887b1fea21e441a82b101560af444880030902001c0058109025a0c1c041875500ae35aa005c6370c6a15b43a88305060e044421386390c6a20441748d6e800f00c431b863b099603442758007060e020c3aa805500ae002a003c0310c6e18d431d8111000e08b41148427036e0c14042875500aa002e0838d6a800f36646c9869908a1000e31b86350c76000c26580d10ade1d441828427045a366437980de800718dc31a856b014615a2000c34b09a202843f4889105f204a4164800310e221e47f98fcd12020ac441a800100161a7c01e802d013605e4244800709da0292003cdcb0dee05d41518d67000e24541778db682f318dc31d8451099602940bc8109022204746b380a7020e015403589151b6d05e618380830eb2001c6e586f70545029631b86350ad205e4051c75102120c1a04dc0730c6e16e431a85af090212bc25984ed0eee15b4084813b025a020c02b8d58805b002c01e869f0e16224404d84810cc200b204dc0a508a205ec3ac80a309da034404d417b814a18dc31a8307021205e404d85270a7633fc38f8cec82f318dc31a84ed0ad5026e31b863b0135029631b86350c76132c0518307021215ac052809b9b9634bc37b81750546359c04d91c8814b18dc31a85370a4214cc66f40a38c6e18d431d87510eb215a46e58d2f0dee05d41518d670136027609391c8805b002c240845308a215cc30e84cb0c56027437b817505420a8c05280a3005a1d6427088d307be22ca016c62b060e00b427088d311ba22cc3f2873d0e761afc283409d9a3e37342558dcb0eb20c1c016c5371509002e0bc86f71b910006001834b009613cc355846709020274330800080070d2c123800304910006355804b09e6119c01686f702f60d2c31a863b10e221dc7e6884b0546026c000800b112a061c06b810906060c1c21387590456365c4c784a11a5d02761a584810cc200b437b803106ea0274123402d9b9a163401646618d261d5c35c917704910dd6240834b0062091c43c887b106a24141ba86930eae1ae4370437586ea37342c6c4a11b961d6408e830686eb120402582a30136001c041810901ad05e66e4817505463594003891505de36d2005c04b09e605ec2338581001600b668f84a91b99002e15082a30136002c0bc80d702120fbc18140038d3a1a4c34f86630cc21a341a5802d0002000c01880390b1a0a8c444889d121a35ec70283751bda0f5c196490d89e6) (ReplayFast.packedGroup 6 0x37cc2c280a500ae0ae417b40a58002001c06f80b703f226d2041c76d005901c61c4839d05de0b8c178825b0149000e0628009000204bc1a58179055e0e2431b85bd0b5e07740b18feb02fa061c038826d047a02dc1ce808305c60bc4052800305fa10a46b18dc71bd60f5c5108a290a061dfc6fb40038c6a357c6ea8dc302ea0f5c44489a91446289c44e800306a909b62dd85bd05620dc41d140718b7216f403840c5825e0abc2dc85bd0c7616bc06289bf13820c0c0ee8feb02fa02dc038c26d01e601c2181c63b138226fc30481cd035e0c12157c6390c761092062c34b000204bc0bc86390c76031421282af0b7618e431a85bd0b5e0e8c11e826d060607740be80b71356287c5228f8f14750c0e2de85bb074609b411e86090c7218d42fe85af039a06bc05b8a1f148a28ec49584430c2e164451c42af800216f42d78241073a0cc4157800b06e60dc40bd81dd04ca011418184539be609f46da43079ab609f46b140c58696000409781790c7216f431d85af084a0314120839d06620ac4005837306e2379c0ee8d77008a3774181c58514720c12062c63b0c7210942dd85bd0746020c17182f11abe370c0628de482f318e431d83031bb23784212828505360e246d78d2105de0b8c178839d039a357c6e18de51baa05e46bb43038c7218ec0a981cd084a0e240bb82ef05c60bc41ce825704b60a5c6f78dcd1afa05e46b4425b9af2358c6e38deb02f305540ba83d704b60c9a0bbc1771b660a046fc417784fa0a5c6dc412f8002182430382a707d6090419a8177060604bc183815302f204fc521830581423faa0bcc179000104be3038609054e0fac1828371060605dc8e383d50696114c166812f1b0e35c449d8d3e825f18d42de863b0b5e04fc11681dd025e0f7a229c305058a181c30482a707d60dc418186350b7a18ec2d78453027e08b409981dc88a7181c30482a707d60c141298177066e09043028a4308a61a2c384873f0dd1114e18180010d9606ee0dd8d8a860b0c0c18242718cfe09c401544519b4a34841498de087f700fc033808f04e6031c5a543df951a0dd417b86cb04e50bce17983078c6a18e44088de882ef18d431d8303060e08ac0bb437580ce018c17b43078606181c30482a707d60cd412091c70c6e18e431a85bd0c7616bc182837103b6077411680df025e0284099867f0d0a0b3413982f70e9e1d9c00443058c0e182415383eb066e09048e3800123720b2415886a10d9609cc00f882e8607182430382a707d6471c00086390c6a0dac1e888111bd20bce6d08dab03a60a2c69c40b78c12181431a85bd0c7616bc115822d014207740c1802b055203b406380b681431824302813301410ac61578dd91b4a09dc6d742af855e368c1448db2855f09f413a8da685471b2c033827284cb35e413e8d7284af384c14b8dfc849320446d0424783323fe2119c2991a3507ee6c28d8304f23462062c175111603141fb83d7073a37520ddcd8504fa36420bdcdff04fa36fa0bccd97052e36420a9c17902a634c20bcc299052a37e20afc15f1b5e348413c8da482bf057c13a827f1a35057e68e828b1b45054e14b82991a4d04fe31a863b045504a60208092814734e41478daa813b10cc6c8408586fa06ba003cd4b04fa3502000c001000e02741a5842707fe101405181290c7218d431d813f16920214590413f8002001c04e83ff01460d2c2138405025218e40fd8c2d0c6a18ec0428ba5123a2e62042c039010904a639182568147374c2198d86813b001c1858001069604a404e8da517ea46f204ec34b013a109c17482e305d610cc051409d9b060ba417182eb237a35646c2809d1b3504a6003830b084e000415d82e905c60bac09484331b1635646cc8d851b36043402d813e825337a4051ce1f1ade37045f38fdb09dd02165f18beb1f1e2cd201cc7bf2191002e2fe85af06e20dcc327400780720d2c003830d1fd6360c16e82d505b635646c3815f1b09001e04280070072000405c834b0c7218ec16382a7084a0b8c17582e90726029405184291b4a002c15791bc8147369c6b18db3237a02761578be6810b00e400080b90c6e18e431d8b9d1812300404282c7061a0c3c5448feb180a039439a8d5905c2366a042c2a70145001e00386090c0e44a405140818c7218d440840358b9a32f2003c0350c6a001c31d81bb0072000405c85bb0b7a0e8c16d82e3058d002670084291bd1001e2dd85bd1b1a00246c884291b16001c01ac6090c0e18e431d9129084900261a580010072360c8de8879106a21dc461887102a600d431b8635013a0dec6ce869d0f2604a41f7832d047200241c483d1036e074468c8081010a042408b81190902362c6ca830f0add04a63c986390c6a18ec5a18b211692173c3d58617125643dc11c409d9ae207e45a340398c12181c04e803906d644a201ccc07013a094411d8001017218243038129238e0fac1b88335007205e4187802d1b4105e601c81779b1610a46c840398c12181431a85bd0c7616bc115822d01be06dc0ee8109025e023405b802b007227644f289a11376276c30d85cd21ed04a6153809c81bf18d42de863b0b5e08ac116808703b902966f284291bf9027604e80a397e218d46018639181218ec5ce8f8f1671028609788c7055202da04ec63b17f602741f78b20813b18e404e83ef1691)) (q (ReplayFast.packedGroup 6 0x20ea119c069093611fa019c033070d08be3de83b50fb107c60f88210837706ec50341fb8cfe19dc375813f0dd106ee3d48a5682f7176431184fa82f3111c222855101f614420bbc443088a19fc33b85df0ac61ba425640c58ab203120bac4430d0e19dc2ee859109f6061c3d941538fe2185209fc565018902de72380b7122e3cac1458e56827b110c22285e3096504e68b88fa8826b38cc3fa412f862a10ea06fc3e70c2902963e380a4818b110c222808d0bc612ba05bce471cc23cbc13c8f3e814b06ac2e140a38f224522050c3bf2309027e23786210baa112c0b5858906c2239c46e900681371cac36a87848107188c2c84081876a13a202bc5e90bf21f3a02ac5d7223e3daa01ec3870d5200ce1bf87990f6100b6619912d188900263a1873f0d15000601980010011002e11a89108003015c00584270c6a18ec04d808100ae00b400584270002015409a831d007a360c6c28da10f02365c13d8bd680ab020400580010106015201ec6090c0e0dac01e40839b0a34640fd82870106365a040c2db00af015c0508055005a109c04f832f07a2109c04082f28007000c228409f8c12181c04f40a1805a1824303836b013f0b8c1f54057884e18e431a881100022f5c6e08de904ea09fc1408dab1a72015c70b402d884e18e431a863b084a00b41e2822b0065027602491a6813704e411640838d4e3f2a005c4270c7218d4408802d0066109c0058de9010634e46ab80010c0a17f42d78feb0282383c04d8dab06ee0de47e28d811c42193c70384f903f216142698b8081372f5c13c82db1b81020e31a863b03a604f4117400b805a355c00085fd0b5e2f5c0418dab06ee0de47e28d810c9e38840058e06810709d4145828d1b8234e470b839b054500b60198009805a002402ac00117ad0026213800100123fac09e8055010608ec1be837104ba1a9c7008d390536385a041c0a31c01015e353804480ab18d42de863b0b5e191a022c0431fad00f616a83ea80673684016c4270101002e0fc858516990006000800b1b410006000830b061e00b2005c001061600f2003d12d16c9000e0018d31051636a2001c28d0465000600180010862000c000842f1b4100060018001000e46e415886cb0016019c20282728017002c0198da5051e3482019c2950512346a005cdd91b4e0a2c69340078006001c04e8e00800f015c02a82c5057600040528253052e0a5413e809b013e00cc050809b00ae0154162800104ca001c000805701be029402a82c5052e026c15d829504fa027c1a580030066109c49d81f907ae020c005837302f60114229858507662d82050c2ef0d960f7c37487751a7100ce0bb8d511afa0bbc17881f9006635a412b89291fa205d204fcd1f1b5a0a8c6e6409b8002015c13e8295052e015415d80a506e20ecc00183ff084e0d2c31c86350c76026c04183d718ee2ec46398b5b0c36078c16b83f70fc222b444e82388107348c6f780831b61026e68f8dad1b9a020e17783de80af015416282bb00020d2c6ec8dc31a8a027c02b837106fa37546f3879307ae0a7c444889d076608e202bc055058a351400080a5000635dc0fc8dd90b7a16bc04d405580020294001834b0b7a16bc02a837306fa015c6ec8de31baa35dc04182b303f2026e1e083b315a637a421981da8107055437a83d70542222444e83b3064d015e02a83730b7a18241be81610002029412982510476015c04d80a1059a031404180b70d9609c436681530f0e032c8da40b788860df400080a504a6094411d86350b7a18ec2d782730d16019c3d681dd0f6e034411480b6818b110c00086390c6a031400d82730d96203470082971c2d0316138802b0dd2019c0a940a185c6015a04dc253014a01541be80570b5e17f42c8809b00ce408c139409b8002094c02b85af0b72054c36586e90dd612bc3bf8e01052a34e202bc05506e616f4304837d02c20004052825304a2099404d80a101be05dc15c805705ee1b14374876d01890286229813f0c0a18e431a863b0bfa001c27f84d903f22e0c5948b87225a2d7a04dc0df04ca05dc11d86390c6a16f431d85af088612a404d86eb0dda076c050874301260dd403182b9060e001c08681f914d629c453e912d14f1037e06f827d04fe349a06fcdb3052a347204dc6050bfa12a44c780970dda0344437405580020294129823b0006109c1a586070b7617f42d7809b0b02002c27d864f0f42110c0c3818100aa04bc06f813f9bf609f46dd412f8c0e181417182f1059a1c241fd868b0d96054a06fc17702f61a5406f8deb1b661e4c13f87ab1a4e230c254898f125e1bb426587510e29037e14a827d1b6234743c984a90f56025c37688c302121d4444b830880ab16bc2fe84fb088616ec30387a10c9e16040018427069637646f38de31baa1a543c987ab127a208c7f988b107ee0f5c6e182ab05520b8c34589451b5e1adc02a838b04d5026e0008003014a0ffc04d83b3013a00041d98e00813718e431a863b18ea325c6488c9d01362ed2062ce0104fa370205bcd9103760a540338d18814b101400140838c0e181439f87088007000c31a8639049101c61e284248007000c09786390c7610941e2813e800704fc00080c5077a0d2c000812f02f203140048083055e182400181cd035e16ec2de8dd91af201c415883a304760dcc005817b008a) (ReplayFast.packedGroup 6 0x10446294c0b8ace201432e4a858a622a12600c3f315b92fd65fa8c6707e62e325ffc5fd02992fd62e487b517ea1ea45ab81e30822314c3de83af03423dfc127886911f21dac3ed839105022f825fbc3131c6d2fd62e4841117ea2d5c6298f7f0f7a0ebc8564bf5884e0edc1e58f1497e710545ca4af7875e0edc1df8af697df1ef40054be7877a0bec2154bd183422f441c64be3877229fa5e8c3530fad20d636c8834976311bc51c4ba18c6607a43f287f512c613bc25d8ccc8b0f112c2c34a858c3a112c36c8a84973b316c1d48c7e97372fcc36d8ca2970f10a47aa45878b9218742c34b7d9bea375c08a8d6096bf0bec5a6c6df0d992d2e3dd868d0b3a29c2575caeb18d92d160d0868c96171f2480b4a3981ca12ec51c4af385fa1b6c1de86b6847318e40d587c7078a08e424d8faa88c71aac2314a858ba62a12560c8a11581231618c88c495df11d42a684b495d71ea46824ac1929615a2559c7bb20ed2a663dd863303d21f947c4904301c2258c7ca84b911ed2a562e490c495231e8c2444a8f86ba1f4a4d2c7bb085a19844d287f8951b177c2a48654950f03948608a289473082482f8a38929315444a44a858b0e23b47d28fb7129a3f0253fc6db091129c67de87d68e0f1c1c2644a5d8a423e7a522c5a311ed28e62908506945314cc25d90c6944f1b641384a238bb200ea0f5c44503d528862998124943f002c3b449f1890e23ca4f2c83f0245276625a804b095d270630e86d9226a0a6c7d285a7129a207a4dfc66d109d26ee0b18082936b17648be886e9367152423a85df21e60f823eec8f9119e1f7483f848c9357112c65749a9917210aa444c3bf0bae1eec44443f788ea0fda4d3c7490f0d2696070872b1f312686560812092933c640b38f1c90ab038452e4247848e401442a40d9900a1d142a7912f01b2195234ec6330d39251e2cf88f68d3b12ec07285210d3a080c2cf88f710cd03d62a880f4928b2014442493ba326090c497c567101d226e3de83af0fad0cb625d84ee80170efc47c87110ed609c47bd80a102a20e341c8879302aa0cb4677800a90ff21fc44d832c86af1ef42eb88b51172228447c8711071a3dec1ab81c0916712ec46e88b30b3e3cd2494c0490ee1245e33890b8922b0d8c79c49118cee19fc374467b8ce219ea303c67f0d0e1f2c30341538d0e1a142238152921f19dc33f86e6921b1bb478e49058ce2446a480c5c920e923160469164917f10b43fc48b18db6224a44ec07b1c89225e04b8e44912b1b7c449c7bb0fca257a448c377111b013412f488ba1c20e32444c7d712962af421690531fd921f603c8246895712ac3764381a35e0e0243dc6730cea1fc243cc6c9106d21de7e4817a90e71e543d988718ce21f2a437c5d900761abc041446789462bfc233484d847608fc163484b9ef642dc2c1483b80f21b6c06148358db6302a201c403101920be250901090471ab412f48138e021c823f4c6a321721ba233dc67b0e411f66405831708751dfe072850684b31dfc12c47d580c6023a3e7c7bd0f762fba1d0c19921ad0e7e1d0839f0b851e463cc87028eff19d434187208eef03ec0a447718d62097a361c1992036343a26cc38d07220cb436184d88ed321a4446475d876a1ef447c876b1ef60e343d1875b863e0e0a3acd10105651cfe3dd86ce8e7b154c3a490348e7714cc237869c87ef0fdc28a8103820600aa392c0e10747152c1d1472384a20b4238ac7190d15114e2a584528e1b066c39247098f7a42ba381c6b10f651bee36f849487f70ea41fd46f784760dfa37ac61922f111fe039816308fd1b3e0cc8fce87c3177c2a483e08d9b1a342ce8fbe8d6f07a47e986988d3f2a645eb469d89760394101905f0a0d1a4e0cc87bb0d2619b655e842d0cd91a660f4824e8d270efc2eb894b109e1f5c1b380a08d1b1eec215824f116a17e44a4466da08617e47f646699fc64112331c19901323e2c0a84661957a10b410385f92085191e2eb83bf0fb5091e2eb82468c7712ec23783948c571ef43dd8c808c13316c3d48cce8c0f11142bd85c28c0b2df436f8b448bfb031c066802a8b7b17740bf90188b770cd42c645af8ce619ec375458d834a05822b5c3130aa640ca0fdc5b11a5104f604681fb027912d625a84af0d4a1eda2b4c5c9118913fe32c86570ac2203a277c5730c3a23da276c9b3136a00aa275c9a7134a00aa274c7bb17a1136644f866e89a717243d491390fae058c4a681d91f4a170448744d183562a1a226c5310e1a113426e44898faa166c3ee447f8a621b6414f44538e92429a228c7350ff221f48ae43fb8f7a22fc8a443f781fe39321f3c1a9011207621efc5d30c3a112c3d4894687af03ec2a6904087471d247d843958f761f9439a906e8717177c2a4865686eb15441aa83618b62195a1aac0fb0e9a1452198c631085a22a42f890428613154432b85b10b6a14443088210860f187489a43058db61b6457743038502466a179c61b21ed0b8e3de91a085af066c87c42b38bae376a158c5d7208d0abe2eb90da8187175c06142a9834240da151c5cf203d0a7e2e383948537171c1b0422f8bae08ba13cc291236d09c62eb8f6a84db175c81e426b8c4a467a132c5d71615097631c86ce81071764041425b878e06ac8c442578e6a3f543fb42538a2a144c23e91808493088c8c942398af2))) (q (q (ReplayFast.packedGroup 6 0x1cac070838906962c6c5788b051326265c36d86df065e19bc58e8b0d113e15847cc83271e12140c58840ed8852248c33181911186178426880ed20360fbc2ce8b4711260bec36f8a7b011a2dfa076c8c3124619ac21386630fe606441e28f17101e1784169817d09a20be417d8411146228b461a8aab118e159c07680c70291230e33188c320360fbc0cc8adc9187248c33188c30332175c444893f0cda1e8c4278e4102c62d1c42c8a231845230e4618af0924710a433187f3084e20440c88f17078a0e6c77d8923127e0a044618b1b0b9e224a491cc2718022bc2461c93f16bd19ae2088bfa8cc719ac3318d328d6f0fbc5b24663924634e446189230cd607a433186b7049e2fb436d86df1936320c69ec805229534e61de83af17d9346e2e487da9187198c46185e10cd60fbc5a382fd05f62e4c6058a7a99db426c27c48c38cd6248c5748d39157a22d41f7842b0cc6109c1e888c3100a3c5a66dc3ef168d248e335841f1a65230e5a382fd172519ae46183bd075e2fb446183bd0cd630b2461c6631186078c4918cdb193a45040d08f7f049e21a447c876b072230b4213828105f63dd456585c91276342a127c1a1049d336e20c81e3032231d40d08f7f049e21a466d85e117f60bf417d8cb518162aaa66dcc750f7a0d2c0058b049247198c6768923082232da26ac4d503f9248e0c88415078a3c5c4028cb51b1e178400081ab0f8e170c26881b305a6060c4918bfb19b61b6c049849f1e2133b646181e30cc6109c6768415163e06642eb8fed227a21a40b587111a1605442ec8623127613fc565807b19d524f62ae824291ff23fc49e4ced9186078c3318b05196e06642eb824f227a05ac6579193100a248c65a4cdb996a336c65485550aba33b46528d1b1955336e66d830d1869336e65a8bfb0db63c143768fb50ac617fc7818cdb0a3e32aa491c2fd17f5230e69d8b948d3317fc7ca46638cc6343c34c83ef171d1a6620c8cb28cc7173c3318699193a45041d781a10de210ac46188311729230e0d083af120e242c45088f907221f6c1408c2c8d3335041f78d3d0b9e06441a5863316ca1ef40d08583114e33fc34c8869157a1e4c47c876b120e1f6c1c88f790652190c34882810d7a1eac3af85e5118623cc49184850dc1350669d8831120e2af47bf8d3f883231d269ec3af16c934ee20c8b6e868f1eac1a386e09a7307a46968099160534de72a8b028cc706442138663078a107c4088f171a6b0ef46164d3387de2e52698c3bd17f52fce1de8b468cd710545fd46638cc619ac72a8b1e8cd739541f784191609198e5f9866316de2b745c690e70131198e331816315ba2dbc1df866a93432684103466396de2b745a380990cc62af403f890716fe1bd48bf8b849a5f021c2fe814897df06645f74d29909e0542693c55f02913486312855b0cad0b4e1e282d299db18941ba4c1f801621a260dd17d01ad200e22e8aff22fa014402940d981b21d142a785ff0c02143c2df8802950f146c84e41918322306c6388a8718da44b46298b5718da31c47c7841118b130062e787bb033219b402b890719da2462543ca870322318460d84270c4a30046908afc980306445438c61084e306c6948c6718e20efc0cc866d109e21645ab4191832230041f68c1f225a0fcc5b78d2388222d92600cc1b1a452d7e2088b048323306c2138b5f0c4a34842138c1b16be34a43da85551802349c3498d0b19d62b2c3d4816f00f63b24721819120992d7e60083b718362a1c55f8cf90f761a4c1f68b0f19522d7c67a856911f210443b48c8896bf17845438c1b19f2109c31184ff19ba2d7c60a4d218bc246ec69086569a53090c8c98d218ab6203a600cc1b1a421de46004d278f6a0edc213912307da3c5458284110799300660086931a470fcc5ca4d21884e306c49d83b7150e33d467c87bb0ad225347d28bd91709347e497865699b3231c8524c1b99b2306c20c8c589a3b03440a64d1b8db2149448643618c4a150c1b087b89a33150c32b4d178ac6090a68ac5e10cad229e3de81a1114d344e3de81a106a6229e1c688a709ea0b3c6774cff9136252c4aa8abd09ea33be6968ced8bd6190a3cbc7b50c1e18043cb845f0d5213da66fc5cf2265336620c8c12997b0394651c5d30f7a06848c3820898ef167482e4a8798ee2a1c60b4c77950e304a614c3ed16dd30963de83af03420e443ed842b060608225face4505163bd25e8c2a705952a1e54385cf0c32190c4838abd17a2303c7bf8b5697a30fcc54386190b9e190c48388a1121623e45e883b70c7a109c5fa88111e2e2d945ca87bb0fae0e4e1a983931e192fd654386190b9e190c48388a1121623e45e8841516c92f461db85cf0f7a2f42543cbf5084e30946368b570486464c2ec862303c630a4407893b09fe153c5508c5f150e318a614cbf5184a31b4121851916ae188c2ec9193100a31bc6148c5f18ee10546294c77875e3dfc3ee8868985314640f18fb50a922a8463180bf060212ec0728121217a20fa612cc1f07e630923eec6d90ba623e43ee85a7103d30965fa86230bb2464c1218427184a2d940d08419101e24ec27f854f14f62dfc5d88b88984b2fd431185d9076e109c20a893b172a13fc53d8b7f16be2d1a60fc3f3171d306e1f78b5697eb2fd460ccc13182f2d5c1f78c5898270fb41f98b6e981f) (ReplayFast.packedGroup 6 0x3a66608c070f7a068431983b30dbe2324236846f199a039e07d9092811700040438c7f0076333c1ba8b0916ea06840f18f79120e2af44478202810f000401d8ccf06ea2c2407487790bc2331c30e808719aa039c6608a850c12134423f82d2810f17846038ccf0ef2331c30e8a3f1486159c605865719ae17fc3dd83711982112c36f8a950c12134416980730116021c0b1817d00560a7c077851b19990dc630e81ab011a23a426883a509a6316a074c37500022c240d5803b199e334c5ba8f7912123e945ec8c5b078a23a466084d500020dd4584803b199e334c5ba8f791216233c4848fa517b2316c1e281ab11d233040748cc711f20adc4838abd03c617241b88c070dbe38cc3e943718abe06ac5ec8c5b078a23a466081e30b920e4c1b886df180d0e4e2af86170b12057422480b909b61c7c61b4371878a058c2c282d303ae16c403984950922148c2d48ccd1c9e080a074c5c9204e14bc225816303ae301c03986fa81cf06ac66785c9011a178c47484d103b2301c1d2860902c61b6c42b403b86ea00045848a3d148218cc1b887790486331c28c85630ace15446608cd5199a2dd42e986d908de12ec310839318fe06843de803b0f461f4c4a5894d12a6237445488d51f6e2a1c28385750aee113424687330e5e039c074844e807731fc3de86d90ba6177401d817b030e11245ce8817891a3ee440f439386e2107c49d437186ea00045848cd316ea186c1b88cd5102e0e4c171cc7f05c6301a1c9cb750c36173c321890b11f23fbc62d8c0707722f8c1c98f1686e30004669837516122dd430d85cf0c86242c47c8907157a078c1b88c7f0342080c07083131c6e330449ac201180d0dc6000837516122dd430d85cf0c86242c47c8909056e17747f781ab18b6301c1dc837119821b7c3ed87bb083e335a491c3f119410dc604681d902c6057405c8370921b01cc0b181d6918707e474e489f8e3e0c64168488b811a158c2e485730bc218cc0d087bd209e227c36a888a913f02343eb87d3074a1b5447485c122a9223e0708bf6891f11bc28d848e81df03bc817488b952a252c22488a908da12ba35bc6db0f7a0ecc7e3466b8aca023449a83e70f022ffc69546078d561aa427d45bb840230221bac0010c0e334c2dd866b229a20142aa855d0c4a330466a86d906ea24342928ccc8cd7000466b87bb0002181c66985bb0aaa33040cc8ffb180d16ee00085bb0cd5011e023818c8cd700043038cd3198e2dd435b8ccf02d619ac66a862103c6175c0cc8859064e213c4288cc1157a0adc2b1820303fa038405c8149061a30da35bc0010c0e334c12185d90c46158c660858f180d19be472878f040519ae000860719a6331c5ba81990ace090c667816b0cd616ec42c466b8c42078c4278851157a0adc10181fd01c202e40a48319186d113e22788248cc7175c1da87bd1191181e72a800116e916ee1e08c068a070ed45f244ff897641ea26ac8170dda3c8c36c86df18090dc64628c36866b118427c432f83323e3410143278a62270211bc565095d08062e9909883ab1dd416441918332068458140ed817e112c47540c7971a2dfc2258b84800f32944d58ca8800303b469c800101da198c3dd87f3084e001c5f681a10072222c5fd831f018e17845a381e31efe24644358bd70fbe21d415383eb0c0646ec27f8657101e30342b3854f0ab62a4c60e8a291829031e33180ed17da1da401c819106962fbc5784007800203b433187bb000e10ac34686cd116a068436f86db085a198464d8c830ff215844d28c8b01ca140c4ae8aa6800f198c49f800101da1eec3f9842705f6001c2f081d5018e2a9c53d8a9b03421da4870888b0722078c153891911f20c7c14087df1eea0fac2e9860309fe2ae2063c001084e198c076893f05f6001c0ea85e10fe624ec0638d1f2375031e1ea82f90cc606443008603064e285c50d8c3316ca324415381e30ae617241f5833504023bf411b819703b6077c1b888c7018e0b1a100cc330c06180415383eb06da0802193c6030c021eec0d0876921c2222c1c888f9063e0a043ed83eb0b920a9c62142018542180c3008a17143630cc15383eb06d60b1c0638cd90bf9075600084270cc603b417d81d500721ada0eac7bb0fe631d455581a10ed243841c8893b11f20a0468d8cae800f1eec3f98b0314d206843b490e1072224ec47c82811a362c5a000c0ed0cc6001c1de866301da001c000802d88561a3445a88bd0b3a068421684f5192e3cec821400797da44b4613400181da109c33187f310223c5c1e8819105f60754100800103a20ddc5fa40018cc606443f9842703fe2044212802d000e078c1538eff07aa367c0008ecb03f23a7406382a1064e08dc2e785d314b2296c67383e70bf90c9e0cb81a10c0e076450b88c6854307cc2dd4237846e1eec3198205123221a43c787e30fc223e4479896b05421f5c3ed84410ff2223c34886b9123d001e0038b8e84032b1c8968aa683ab178c0ea8e45053209fc1458f231df63bd435386cb0dd503b607683bd19b619aa076c0ed0cc61eec3f98191084e10ac334868d16961b3445a88b7117a16740cc819d0d2210b433082b709ea410c3fc80e1040217a43f187e10e56190c19383c51e2e3c04408880f0f061df42f086571e1e3c4c1698d210bfe140c0b185131712135467843278d72)) (q (ReplayFast.packedGroup 6 0x45ec0a54245970a14745c4415d83c609140ae4d79811a087c18a85bd0fd217f406681a9010e35e26bdcbc30a3a2f026bcc21f11d20f1c1d2808d081645ec0a58e370a32158c5e582a59782173c5da8bcd174e1ef436d87db054a4632658c61b02ba0adc48486448fd3087c04685bd062a23140a18cb107921fa48bd4d7799c2097c35384b28d6f173c5c28b93168e1adc8c647e9811a178c22e89e1030a16543f491709aeb078c2e7861b233932c6046821f062a050c2de81d7030a45ea635cc6b22c632c26b9c5cf205921e60af8879016d20f610f808d107935c610d8fb49abb354c8d281209ab7356c6ae4c558f761ef462a4d6f8d4e097a6b6c1e90342080a446c37d111935ae6b582e9058d35ae026882305d20b326b4c59d0b52124a0dcc1b90925164e2ee859288ab473c22a90449acf175c1df87d686db058c1b64d659012464a6b1c3790ee1358603380949abf3cb479b82811e5135767758eef052e3bc26adcd5b051a0a247884d5b9e0a0a447804d59829e432a6abc7bf072135560d382151f51354e30c85370c89354631786192141353e72f8bd49a9b05640c5450b884e00ea284c50b0a12169c82a430981f20c2410d85ff0c0614442e082109a971a8437545478e92151a6a3c80b2299350e6a187f512ca25a447982cf1a8b17cc1014d438bf217c455b82029a83241c216904512161eec699c19b0015143610482070b5216ac2fb85f920da1432337c4bb0a42039431080bf03c6080c337886710d6235442190ba868b005400883450cfa09ca68fcedd06ca3b3a68ec16b2279346e30d891c914f229c1c14d138c36190a67fc1e9040d2e7646e8abd1739339e17d90ec8613086c1844cdb8f86423a183c5c7060d0f9e2f183e699b3149c8674933876a24ca647c51f21551d862968760990b15e48cb48198ba62062443c3b5110d312e29391869067172c419435f8a360d7a04fc51f013d2fd60f4842d157a1f9409a477f83422fd22f3c0e50a56312c19485eb0bce1664103905f0efd19be072866f0a1130268288c0898a314ec7284c4b8a5619145f18906917b2af421687f70ff217e471946f1916a22f4378842d09ea3cec2d24c25859a208c1634c09920e1912602c2a7061a0b3208bce89022e3ada1d5c3ab08552ffe3fc85a704ad2fde4278711157a242c5fb42e19f360b845604bef80f22fba5fbd1790bd63fb202bc5d103321efc87b80570bd624625fac7bf12312fbe1d881c497c7237455e80e50412081c2d49020974306641044a8b98960ad4642408b8a9a022a1a3c6e5151503a62258fe080b703a402d834695171b8c3454a29875e10aa45fc57b21e122b638f84fc914f43bc1bf47938a7e0ca23afc8bf120d1c2660386df00fa2f4c2498ccd08da28a237bc2410ded17960448faa8a8f03ec2a38485897e144a1fcc7a90e11016e1d785cf03421bc421587bd05fa016c32183290bd61d7c72d8d2c80b71ef40d0890712162af445088f90b0608241c887db07f2016c35e8a8b11590d1e2e78cff075e229c3c981a10de210ac3de86331742190c7bc83290bd61794696886911f21dac47987db0722121434886bb05020d1a5d0c90712162af445088f918490f662e78c5107b2323a4a0c2fb17ad20762ab87868e3712fc87a47178c6e2502230c4610b21114e25f84528a8b18dc25f854508d23e4438d87171039040e29d807b1f4503fe07f8102973b039484085a90a152d7e3a68ac095cf01f42494ac1897e1504853481d8d161fbc40e4a9589762a3e0729086950b03848174a29897e1514874425d897e097250bc47501cd27c630d8fa102b927063d48a849357098439582f6934b0c348c149979f4e3de24c9c6df07721f6a4afc73520f23cd24aec5c1096a013c257493b8db63dd20bec1a502fa0762464ca8f0fb5162e0b5858a911f0664447444d81721132447c3bb1cf5222e2eb83c10db63fdc42c4857876a24cc3b444e58a62139439a84bb08de238483785f111e5165e32785970bb63f22401c6ab0f6d1cce3998aed07722be2399c3bb07822f6a357c5910d5e193a37dc46f1ca2241c46e90848cd742cc45e45778f7613543ed85e9216913563dd895e89a70efc0cc85d30c661eec33689191296213c7f685f10fb605444f88868894b0edc1de83bf15cd0a860be82a0816702cc0a144918bc60614401447f861a44aa227c7bd15824522226c143029a038428c850687f73dfc1e6c4a510610e4e2e487a907f50dd617e86db0d990dc61e68f1686db1e8c511435583c605a489e42ad83e60bdc07988210bfa03be12882c681d30edc2e78d1319fd022e23a8354810f156468e403b8002301c1ba8001161203a42f0808b19aa03bc66086d9010e31fc3de81a10076333c2e485730c660ecc464846d08de33342a88355204903be0008c07011603a42b1837500022c243bc85e3011a33540438c7f0f7a068401d8ccf0b9215cc31983b30db6232423684af096a012c0a282dd029903a6000803b199e334c30b808b19aa021c171408b8002021c63f803b199e17242b980e90002021c63f83751612022c66985e11816335c2b386570c06180401d8ccf0ef2331c30e865d0f7a28fc521808d11161824077818302fa2bbc25a8ba10b8207ac65088e906da0ab41f540ef811a07640d2866a811700040438c7f0076333c2e485730116) (q (ReplayFast.packedGroup 6 0x5342b1814301c223140ad813d078e0f241d2812d0272022c04385e30f6a01347ce83e703f607640d28341046e014c6708d7704aa07548b8815d0daa057c3628aeb0912252c55e80b117960a941518c6b19290a966278d6d18ad0a8e15182a504fe0d447a142a59d021d5473f42a386a23d32058ced31c7209fc76a405380a602dc13982e50cf60b2a029c4a102be014c05882ca846f08dc5d2404d8816023410f8315029a158c0968bcb0116023410f8315029a158c0ad83c9025a2bac46281430f6a03841e380870bc608dc07982a3054a013424e8c9718d61b6c73e8f5b04fe3d22152c0b702be0b42026c04d1aed0a8e139890503a905660ac81f6846f2fac5ee916317f1056e09c821f011a0c547d481d7034a06a409e85fd028645ec0c18d6a825b087c0468315010e022c09c813d025a06a40d285fd046e23140d581a7032e056a11bc6170c32186c5c0415b8b9e0c540a685190c82242c47c815b176a2e9c49d8bcc82b7242c47c85cf062a050c0708d7317262d1c49d8b64825b087c04683150bc6076409680cd009a0b44046821f025a0c5406688c5010e057c04685e3043e0764096804f096616e42db88e9078e00440ea804d062a02dc043808b02c60334462814301c2053428c854d02b6005400983c9074a18f416387010992102c23f81f70c5218543ef849683ab04ac13986cb0965056e1d283c9078e056c05b815f8cf620da0adcb3516662d0489b8b3c825b087c47483c70792022c0468315010e178c096815f02b6075440188230e3a12c425985190b6e04ac43c823683ab056c0af821f011a0c5404385e301162bbc47483c7079207542b28e370f0e12c41768ce10591075618a8087048a360a0adc08d043e022c47485e303b20f24096815f0326102c18a80870ce20f1c00e82730c36058c1d282a30b7a11dc0ad80b719c212c428c82a50172050c07085cf0c82242c47c83d903aa24ec5da43d98c3635cc2d581a123320f6223bc565100e1e320adc08d043e0c54043808b11d204b40af85e315de19cc1e481d903260084264840b054618e40ac857f02c60f1c1d2863d08ee338425886290a3218540ad87df0172050c0708497974e186c31681e30c8a241c4848abd0406168c2d581a111ee2a2c25d8be888ef023410f8315010e022c474812d02be178c5778673079207640c980210992102c15186390b7a0f1c0ac857f0cea058c31e86290f6a185435a87eb08ee125c40045bd8ce20f1c1e485e303b2064c00e82730afe19d47b788230d521c7443c8ef317c10a8e0968671043e23a41e383c9011a178c0ec808b03260074139861b02be0c540438163074a173c15181e313e2190c05c890702862af4070820685470a8c05b8ce1096214642b285bd0db60752151c7cf17462e7c89d8b9683ab2f141518bac82bf087c47483c9078e02342f181d9025a19d43398671062a021c0458aef02c618f435386e50d42064c00e80210afe056413984c902be075424e89a508ed16f66bf8c551afe0a8c6494477829a02e426483a50c7a18a430a87f1081e11dc12285cf0fd111de20782a50d6e2d441518b6083ab178c0ec81590afe0f1c2e186c70afe18f4314880082bf18e40af874f101a37a470f8e1d0eaa30aa096c21f11d20f1c1e483a5011a178c0ec808b062a021c88d825f025a11dc25984af0daa1b2c28c85bd0d9218e40af81d50c2e186460845bd8afe064a0eac7cf1afd056e1d283c70b7904b610f88e90792097c18a812d059204f409c808d0bc60764045819302b2056c043911b004215fc57783a50c7a18a43da843103aa159438c84b50962132434585b90daa185433387df0f6a173c3b984d518e10756374872109661bfc37e85b90c2904b610f88e90792023418a85e303b2022c0c9815903aa0f1c00e827304be0af409685651c6e10c434047e993e235ea340c2f50f1104b605c821f011a0c5404385e303b2022c88d816311d20f1c1d286e9016e12c428c812d042216f611b82a599620a9211bc6b71669075612f821f011a0c5404388c505a2204c61241398116087c0468315010e178c33c8681002e009c3db8139079205740c981d882bb02342f185c102ba45c209cc08d0bc63ea409c85c102bb08dc374408b862a087c04685bd0fd2231471b80b901c207540458fa903ae35540cb8163030e20ac4de815d1345022e0ea8315043e1fa471b80e1011a16f404383c9078e102c41589bd13f627fc4d181a11aea44b428e8a0901162802415c689047619e412087b31de5075618a821f0fd238dc070808d0b7a345c0ea83c9078e2814509882b08162722415d16307fe28920eac23d0476278c05b823f03aa10ea3f4c08d062a16f410f8d170fd208ec11e86810cf2278c37480b68fd316f411d823d0d0219e4120821f011a0c5404385e30fd20e941e483c70dd2404c05b89df13aa275c4ee89e70a3e1ef430c88ef19bd1fa611d823d0d0219e41208fa903ae061c3749171016e20ac77989d48b7b04f4046821f062a16f43f485fd035223a41e383e702c6033405c8d17010e35e46be8937171e087c0468315010e345c2de87e9017203342fe83e702c6061c0d488e9078e35e46be89371b0b31b41f883ff196524de2e78d8503c624da6c2d17b1c6e360e35b8b649b031b546bfc5cf226135f6046821f062a16f43f480cd0a32) (ReplayFast.packedGroup 6 0x189461e8b4f01b63e1a4eec42d11ba1cd42968bfe8deb0fcc61845e7a23a2d3a12ec19904ba2af48668b4e84bb2a6c61c890713ba31147b986f50bce311c12e8c3c93bb2a6c61c81b703fe13745b08199036e30dc800880913ba256c5a78f93188e15245778c3c96c3109c1134b41937e076a509ce55169d26a65f38bd68d7f06ac0d38c331752160c20c8c3489bb137461c86bf169e15544ae80db13522a6c509840d187d284e05f91151d3926a64ae8a9b1352102c5d449a98aaa257406d854d0bc2284c1e381ab03be2f5c03989a91882152442349a9935230ec429c52110a526a6072873505fe14b44d44a138a9a15546198c3d188e211c0d0866f14251afe35f8b40908f311c54d884718792d065a78c37167b2ea459ac41706112cb620d83088dd30394180866f0b521ba2570c8d309c1257668b85550bc2158c8a88d2b011a10dc0ef895d03ad2a2e0d3894781ee08421cac395128e258a286c7350a12039428644dd89ba30e235fc001186d137657a84dd0aaa2a2c35f8fb501b61d4461b8c3d169e2a6c05f869e8d7f13743a88555151630dc5a78c3d0d7e192c570880f00760efc5d4815b0842310428f83d11e1d2b8661e80db1536211e29c8f868d7f155461e915101b6211c54d44dd89ba2d3a34fc31d0d3e3a4a26ecc471516155461b914b0ac2201412184dd0d7e0efc5d489d718851afe0008ae089bb2bd462485d7077e1eec1f789f313ee310c61a816b082630cc0cd907d109e1c4419588a1085a0cc445c895707221fd43fc86bf0856191c14087e311f6137461e48fb8f4e1e9447d4a8b951630e2575c2b317ad2a2e2058a8a93bb109c40589dc95172d3c57a8a8b175206642ef8555084e312461e88090cba27745758549188e2bbe3378c4095d7454454d4a8b97521cfc1ff8c34950f02fc06d8e96889b123c039844c8d03039434045f3989623cc2f990d6944b17cc4794a138a9231023b9c1e30ee6250a504c227084e40023fec5d50ff91bc623786f0920b24145a74a0581ca149c237819920d6076a500c4652072075a419c199106527fe05f8e8493f7154449b49f18baa01ec83449e7877e275a14ec29d1ab12796020906289e313c442c49e39e8a0a3479e435f88960d7a4efc1e922791196027846493bb452c44286232001275e0f185cb1a3927560cd8bee8547159415148bf804a00a40fb88be8a97152c853429f80fe05ac14f49c98cfa1baa4dec17313792336466858684bb097462049bd8c3e46524d4cb9d13c9268e16c81c292bf30d41f78b4e926f08841f3491583c644f2482caf518662ea44468c4291fb464c73b895a91df31242108ba891cb0fcc5a743ab8ac2256a053c2871df10036053800c86af0bec1d542478332175c1df86d90a7a01ec12381da80171ef41ab800a9193088401d48c59ad2076a1abc19b06ad23060c38a22912f066c49945098f1e25ac435887501ca1cd428445a58bbe152487d90a68733258c43387e50b4a0e62436c86d060d22361d6915a889b11bc25d844d1f3d1a060d087bf0d0121f60b5858890f308ac01d475f8ebe1f42436c8e711ba2a1a2c5c61f0b15214e05f815d107e428a41bc61f02d607f2415c621017e2972411cabd2199201e110850a9007120422585331d32427c78c47e9844617841e4818708a2075a097c3c9025d1f3e0b189428ee7057442d475383320efc34646ff8e2226a2358c6b111191bf62e1849f03bd0cbe0f180e5065d1bc60cc8a388dd312ec6a785068d8b1eec3fc46b78c4e115c27b46b59182190a350c6db10a506fe08581be89d314b4274469b82c6288a127c1e3049d137630e8900891b13743a9848c8d03312c101463980022a02052c639014915a63dd85688ccf1b6c1e0887c8c5300541a445bd9a3e0d9c48a45b9842e0f9a0f8c1a7042e07c22dbc32b03b5166e2d387fa8aff189468c45598b9e186c321890b11f2232229ac5350c891536405914a89af0ed440f44c590164492259cd2d03c6016a24ec22d00010dd61de8374892f18cc47088e511e61e3c6a244858a86121223cc5cf2056411223bc8b50de2135c216859b20a507060cd83b50381092e1258f9688cf2bfc35744518c462bfc437444f8a3a46346a88906887f10fc47e405f8d36017a1f3c5e10cb90f6638f84da86cb04ac139806d0b850d8e00d801301250d4e1a98ec11d7a09d475f435386a607e4747435383f23a4c13a8e9086a30d441b18365069e3b6a1a8c35306a20d9c79943539d9a0d4c76843418036004c047430987de30d2176d18b21b212ba152c3ad1e150a8e18d821f025a34aa12ac5630bbe195211bc2212375076e2ea886c8113178c0f5802b011212ba0eac10900f6225a0d2c567101619720afc2232375057646e8abd03c62a520adc551061103c60d4821301e2084209ec08d0bc6189c22b917f0ab21244257817f03d6032481f413983b642c40eb40b183ae119c121408b8a3e1142043c4c50a2d01361ff815b07920134096821f0862454463640538a3e257a026c15b0862102c10f915102b60f1c096808b011a0c54043804d190e2e0c5df8ca708f233ca026c21f009a056c0458139027a02c40b1812d078e014a058c08d0bc60f9c0ec81a50bf9014e8a883a500a6326489d8d0480a74544207805318e644dc656405387e22d8c596844f17150136046821f062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc246198087034a31147bc891311020d5c5eb4309834a31140fa8ba90612104c477845518690c260d28c4505462a6c0fa8ba90a7e14ec2958c4718723a0c62041f5861230cc0d28c45010e07d461a86171256107c62441f5861230cc1fe81f486132d3c04381a5188a3de44838abd1efd07d604381a5188a0a8c54d8f79122622044d48c36810f0a8c54d81a5188a0c745d481f5187a14dc6a98907010e31040ae8b4e810f151461a81a5188a0a8c54d831d175207d461e8d53120e021c624905118660c241fe822c861307d461e81a5188a0a8c54d831d1752116c6a98909056e310c4838087189241446198b4f1286058c55e84b30611116e18e845b1751021e18e8ba9010e116e0f18b4e810f0a8c54d831d1752069462281f5187a354c4838abd188617742498c3908ea15e40528c330e9a068435f900912120adc4fc89f50406038428b8087169e17fc452894308b6419a2a2c1a5188a0a8c54d831d175207d461e8d53120e237455e85370c32310c2498c390bba15e40f4892b0b062a546248c33188211d405241f59886124c61c917f169e061c61890ff063a2ea4621849318722d3c0f181a5188a186c8bf817f030a058c313845705462a6c4fc89f503ea1914658890701722af446e88490aae15046238c4101ca435c84181a11892105461941f585462a6c0d28c4513f227d428c853f0a5602246238c4103ea151218ecc43092630e42ee81a7169e1bd410a8401186a20f461e831d22fd20f60f281a5188a0a8c54d8d5312120adc4a183f102c6471461846f5986e310c5a7883d108e1bd2424d03f0111211e0d28c4505462a6c5a781a7092630e40c3917f1f5630f403989410a6e354c8d291a2907b30dc0d28c4505462a6c5a783a512822262249c2a3153606946228c5109262f5a18ec187063920be4728c368927069462282a31536242c46788f90a7617342ee807d0dbe125424984490b4e20644c987a318621a7e0c385948ab330d47cb8c4889670f1c7f786f5186d0c264818f7f18650a8e4df8c37054630cc1fe8308863b0fc46184309986a26fc61b82a318660694622831d17522d3c7c7911685472d3c0d28c45054630e42e68d13121623e41008bd685470c745d489bf186e0c240d28c450bc602342598c33054630c441e8b4f030e078c8b78c4285470c244df8c370bc602342598c33034a31144fa8b4f0d3e310c09e82a30f7a156486a8c468d3f06944cb8c4489670f1c854431d937e102c61b4309843e26fc61b41a5834a088425941a59536069461b831d187a2d3c06d80bf105e1a7c54d882f188e069461b8301169e085c5d4894f18661044184482f834a2d3c4178217186e0c245d48a9b186e25044a78b62905f2d3c0d28c3707e620ba18ecb4f034a30dc54d884717520c7461c8f93109231244028c470602253c619841517ae2bcc61a494f875e093a424cba9153630dc3f9880f12be198445a89a8863b211c5d481a5186e18942f088490caa0c744029095129d257e07080e5212e31024a7cc4915362f5c4a083bd0d990c762408c371536311c36c853d06020c743768f569093211c5d48a9b034a30dc2ad8c470a860c0462080e5129e2f5a423c1a5186e178410b88471a42077e596880e834b2a6c2f0822309ba06942e98c31105e0f2462386d90a7a212461e862502be195c4048543189231043dd873508de2d3c66c8ba9034e077c03989dd229d21265a7822309ba0694618848109961fa4621844b079228045438a9a896713742408779187a2d3c2598c37034a30c41e487e91402310c2258f1b109213743bc8c3d169e12cc61b8481034a30c43f48c43089620bc62385310db20f24500864b0dda3da2424cb4f096630dc0d2882f188e1de461e85e109ba057c32b880912bd20be618882f186e21244dfc4b3169d21265a78c31105e30dc2f08d21187a137454d853315de211c3c180bf01b6250474948478bc22122417c5e11a4230f426e84810792202c3f4865d188628042b38b4f01b6112c54d80bf1d4506961a581a5153620bc262880b187a464c62187b5169e036c3d48eaa905f06942f088491012312462381a50bc22d3c4df8c41105e195c31280db108d20be5a784dd188e1b6454d834b0902192c2a18c3d01b602fc4e08e9b18863e0c27d8a23009e20ba4dfcb4f0f76069454d84dd0db2178439a8cd91752100487f41a58bc226fc0d28c46937f1de461e85e109ba270462182431aca257e2a88c49191e310242bc4dd02073fec5eb4057883231240818c3715ea2ea442b8c4500ae2cf242bc103186e10646248a9b15ea2ea44af85d90c462cf40cc885682072a6c57a8ba9084e040c4df822709b926fe1df81990832076c4df8c48820730dc0cc8a9b077e175c6228c01020609746244b418e222baa4afcaf51752257c5048c37200213745a08c4721c62cf25a0c4dd1016131478f85331879282649f8bd692bf2bd45d48c43168210646248a0912bd2d062b385510aba158c6238c41187a30e404f8b4e92bf137457a81990e7e30d44af8c3700760efc5a08a9a92bf310c57a895f167b0ff4619495f876a456c5a744b38612109c2598c451192105c5d444b3821220c44838abd167a084c5d4895f09662d8e2088c32967b109c01d8b3c96c306848708d568a1b14b42864849969e2a6c32c8625109230f2577ca9b0cae) (ReplayFast.packedGroup 6 0x87425d899b23261f944c8857308961afa0dac08f0032007c04880d5004a035c06e871310160f5411782f5043a267c4b989c3089a06d44e342f58032007c0488443005200948c9818d05ea26bc2768971089601ec71f42f585ea2b141cb8a4885eb110c0b58ec51d1a112c05f8976845f27145238979043a227206ec71314aa03742178225011e0f5440581ff01aa06d413280190052063401281f703d218d4343857b088a007c117840902a619241cf88a703761aec7f688671f4a0bd44d789b10b0e13b217ac58b0d3d08be34386770f620064014818d003e02441ea844306920e844538869037623e435d822f157625dc52483f5135d08be00c8029004a007c11784eb0c5a28320dac025005207dc31a84470af6111400f85d90c46054c20481b5100103760f481ff0e26202c52a8019005213142a69193031a037417c831b12f626140cc8ecb02d626bc4d8873b12e1037606e801900521c4c4059193031a153426281ff14aa110c012801f05ea041c0488e2f12e225bc4bc8977158a112c0b58ec485eb0374389854d0032007c2b380950299037600c871310161534262802501ba035c2b38713062e006433f8677003e1bac04a878b05ea052a1d0c58313120e844ba46fb8df61b6440f46fb8df6292a423c80b237520f62058712905f188c4a2408f88860064222801f0bbe158404748298426069c474481f8dbe27a23b0c6d90df71b6c4ed461781ca3ae2246c52921d6242c467890911aa185c2e6846f0976112c24686fa8cc7066c33141db875a076a38aca5113a2086c8a640d588860064223802501a91c4e52183ef13710f662af80d107b105d631381748e1b15ec22285dd0149023e04784ae8d6f155c38f86b68deb086c49e46d78ace086c12144b38a5a174c36c846f09650356312855b09ee035427c46bfa18620aa06ac71f01a91aee4c383f113011a7e1f88a02874307a41d0469d83d207944cf466581ca27fa322c1990d3918fe3f28a628c5b28444ba844d141d17b60cd90bf1f2d179e3f2905a8b6f08ac00045ad8c4605d22acc5dd0d3d15162e68fe88a2f039441f8bd48a0f189432a44dd833227c2269c71d0e29133630d91990b561ca225ec18722fd12ce3b08e668927171c4d1830688e71e5443887b088e311bc22584bb091e3b5c283445b91b2137a226c1e50baa112c05f816b11d510060c388f0874f18bc28d846f0ae618742258829115216b446a88cb10ea113211ac2350d82247a03bc7bf00ee3e5a190c2110c22199218ec19b03b60cc442743098602253a151c7bd03420a8a005c8b9075e002a151c6930072287a13bc30113ba2ad212ec7bd075e0c0440f8fbb1451095e237852504ad0866082909683bf01ec36c853d103e254c4aa8fb700de23120d2c3bf060219a2081c2771ea1030e0f184d2810f0f047374057820630dc02b8c33010e2bd40618c490f76069461a86cf2209069602b8b628207030c624808715ea0c745048ba88187015c20f8c3280eb021c5a78af500ea39545d4407580ae30cc03a8413186901d65a7861b00ea11e4624407580ae10846194057810e2bd402b8c4500ea284c5d4405780ae021c57a819b09ba1ef4081405780ea2ea40438af503360e2402b80c3044a30dc5a789051efe1764311893310d1030e03a8ba9010e440a02bca9b00ea2ea40438af503360ed402b8c352036160c624886904ba1c440ed407580ea30c4417808715ea030c1518c448187021c57a807518620e9c0cd85e680ef449c0d24075969e01d403b8219186e086c62283ef186a116c0438af50fa20d2c6a04077969e021c57a8077188a1f44483842d01862cd461b407780ea0c245a78243232601dc2b381df186d0c7659a8b4e80ef0c2403a808715ea066c0ad84dd00ee24f48c9840f101631042e985ed0b4230f462484e5188d0c265a7808715ea066c621857300ee4442061c401081e156203bcb4f00ea056c26e8c4108de18bc1904075810e2bd40618c450ba218b454d819b13ee27cc3de83b50e2630e41848c43110e176c61e86191ee214dc3868907121235fc31f8cdf02c6235403b80750f4616542248b4f017e20ac0b284df0bde12f423988a88613021c57a80c3188a0ed40cd9119169d030e54d808715ea0ed41848c37169e0c7445c80c3188e0db6180842a8643021c57a83b50bae1ef40cd88f511520cac4a58859230a3dec1b68c4281872a6c1848c37010e2bd41da8b4f063a0fbc61a89650bae1ef40cd80c308e2124c19088f50b6e30e2249c6310c5e312406c8c4088e317c41f2845a86430c744b2808715ea175c3de819b0642213c45485730be2310c1f28623128a3122190c08715ea066c575431d810e2bd41da819b0e22076c42c8c391886177c311893281872a6c0438af50336030c5a0896481872a6c0438af521ba0d2c54d8309186e2d3c1908c390ac2177c236808715ea175c0cd89f713e6054406182b110a21b5434886bb1f4a12b41f78449186a0c7422dc41b18910c860438af5076a175c0cd89f713e6076c03d846f08e2214406182b118823e9436b8483063a312406cc80501b10c761f285e90fc21f8c43e88ff0f550c260438af505471ef40cd821d10ad07d62b38242834b066c19084cc810f07d45d482a3186e100461a83091866069462280871ef2241c2168f97081e3122151c2a31536)) (q (ReplayFast.packedGroup 6 0x1c041fa41a983521792145c28b051e0a54797428b9ea20a2c79b414387920e0a057c60d02b202b4057814281d324340744587844a24f2152c711054a058c0e0457b82f639c451145038a062ba4576450395d2140a19cc3390f4115de3d7864e80230044830457582e605a4583456f8026412a2b6c70310ed15163a685a48a5305bc5b94509877605bc3d48edc89cb4514597446189ca11842068b7482bf20240af44ed8d4a1a8c27d44e588c21fac272840d194113961f884e489d7005404944e588c2103462d44618fd6118460b44d9842e46ea266c8c703b112ce67084fa891b0b1c02b44618fd6304a228c2fb14f5113e1e281dc8887128c81c443d85a2015a1fcc0d517ad0b36166805687eb1dec39043e9861a015a1f1c823120d0e867e486b109f50e7e1de83af17310e5e47c87111ce90df6660844b199d0d76633844b18bd0d262de835b06b20d7476840df87d2037a060c68f0d72030449086e081d314c407443318b9e15da0e0c5d703810c9e2e5887c8637176422842f5808635820bcc17900310276162809c816b02d438342af8b521362152c19b0eb90a5e31884e481d3172407442918b920c9a144c51f0c750a163dd83308507174c4c94239830e08e213ec61d222509ee068889e84eb17241fc4257894a1cca0b8c623136904fe29b8d5c825b1fb466d41078c4e1182081c103020e2a7c14b82951cad041e0818e531e7a0a647a241038206041c13f82811cd5041e0818e5d050e3d42081c27d050a0a0c73040d5820603546af827d050a3cba081c10313c60a241488f3e82073ca479382971e55035613a827b020500a633a900c804b08842f08c0a803f187c05e817103f9006609f8029137200644188907157a3dfc0964019827e26e412b80290032007c52189990bae0efc09681e30886223489e89bb14ad007e0ff85b71475006652d8a55027e26e412b81ff004a007c4648107148623244bf88c90bc215ec222801901aa2984286830114c6253c0528a1a8033039400c802501ae0a945288521017e3a2c3298e88854b006401280d712fe1994528425787fe00a2117c1a111e607de4348f7e8377178411341b581060dec0bd418d91c2259412b41778f7a066c454415389f60df42c8413f93a2105c014c029146104b62088a1a81bb08948a840c583c6081a04fc52d0a11023e0b582a480eb202c2b383e6805326e403a8029011e027c4cc8a5702d6031204fca550052023c03a89990c36173c2948641121623e4221809f0bb603140b185950f460abc4f740c593de0f04266409f949a0f8c4f7407594aa00a4047861b0b9e14a43208907085a179c53180290c3629542e7808f0a52190448588f90af6111403a85e3014a037203aca550e2601d4014861b0b9e023c29486411216233c04f80c50c7a243c2b787610e262954012801f1e3a085408389d10c2e25fa062c6870cee05d43d8821f018a243c37d8f2113f206ec52689ef062a0f242a28f05052a3c4204fc08f14aa1c4c014813f013e27e45288a57025a054a04fc13f0052295403a808f0c7a15b404f8a5114ae054e2468a4c827f00a430d8a550b9e023c2948641121623e438680dd943624ec4f7409f8bc6110c22289110959023e03a8a608053296c03a8a61011e295c06e8a550e26023c04f89990bae18d41ea84430af600a4012817b0c461e8c0a98a630c7e07dc39a88af076a101c50d40dd8e26023c04f89990886103c4e88a5702f61e8c42584091435027e2d68a56811f00642c08029011e063403a871314aa26e44cc816b01ba05dc4878a4d0db2149404f8ee30aba294206eca55004a007c4bf852d01ba103c40489d1020e039475640dd94aa1a1433f874f14c61cd47748ec70ca63b92047c08f0c3e26e2047c713044615cc52a862f137207942068a630c7e1cd482d896312ca259c47b88cf10ea24e425d8a510aaa1de452684b312fd01d60478a5b01ba1c4c52a89b900ea26643e881b514a2147409f41b588860f644fc413f8c36242415b83f1121623e446a890703ca173c3a8862f087a12ec4b6813f1f3e138434b81b5089e22cc2d085750de61be438787d3125a1b4441b87aa827f241c0f2813f1aa206d6206863e827f168c0fc8729078227ba03ac97f137203743898a5500ea186c295899914c610244f78c2f143501d606e899914aa26e430d85cf0a56190448588cf0e2601d45268bd313dd01d61f88d1b0fca0794240813f0c36173c2958641120e006422380251436281c03a83c30d6e035c52889ef017e35441e08d48827f1eec30d85cf0a561904483842d0fca1fec39c873712123e9415b81e5027e295c2b987a50f4e20dc43e844f12da02f421f413f8b9e162c52b40dd937206d406e871314aa103441e813f0f7a1eec2028a1c827f186c2e7813f080a08bc4e98a4f143a160c2919090845f186c2e787e51f1e270c2918eec836b023c52d40dd811e296c52a897f107a14ac2e780dd0c3619044838be313a1037634e85cf1eee267a047c71300320094405808f04460f9c262856701ae2944389822314aa1c4c012801f0816041c4e889b90cca25fa047c7131016295400c802901ba023c11291510ace464c0c689990e2a06d420589c6836b2934221851b08963b7c0b589b8811f0374389880b14aa18bc04780d5036a26044c1898d131625bc0f28621081e) (ReplayFast.packedGroup 6 0x56410f83e307b61014822896511f20b1c64843e39f1e341212dc7cf04b50f6e026895c87031034685415982b22e3218bc71d0dca1e32155c0bf0c4212ec0ae8ae082b30ffc0ac42658a6600120acc40b162e0e041d0815f19ea18840ac831704ca0f8c5628caf1a162f1c64882ab01b206641da87bd10d233f43b5864507b60e321f1c15904ca202c0af8cf5044a159c8a88f1f1a16036467e851b19c9099618b815902be33d4685880907c62b146838bc704ca0664337854519f90f8e0ac822522a232bc6838c9119ca0aac3de90b709ad0e860f181e5176d0c5e18b8381874232ba18bc4091a1505660ac8b8c827f02fc09f43118e2227520acc40b162e0564682430582c6065214ec0e508de149c868415f87fe057a132c2651a0d057e657815f081a083c312829d0ef217841118ac51a42195c684854319f61eec83b840b17890a76107815f053a1314683429d841e057c10e829d060a202c2ad842720021c7c18b87890e562f1c3f287f712d20b3c04c8b16860b2c5439f8bc4853b083c10e840d16322f240cc831084cb2c5c67290e31921057e132820f0c4a10140af8d0b081641144b482cf055509962068264841f083c68242659a1610141c0820f07c60fec2aa829d074a0fe43f2830504ca13521fcc83500aa324214ec381080a102c14e83f887f708741fc842f05390fe6571803916010a7639f8bb30b160a721f1cb13191a015436d8c2087431cfc5e3438187020e841078c65189a31a457d8f970f7e25944b488f9059e02645d5821d0aaa135c62e438187020e861f88b8c870331a457d873f080e2eaa188d01b1a150a768b48bb2841f083c5c640df8b9e037a107c29d051e083a14ec29d081e083c14e84091062241c55e82aa853b083c14e8d0b080e346c64842c799ca080461142ab9922160c5e3429d9a163e3c5e3428f87de333a107cb8d041e32ba144c55f096d083e1078417178d08ce0698722841f10441fd8c9083930f64670827a83730d6c1b390de81df034c07740cf81a23012064c0c9019d05e67bf8bc682b339545e34137875a174409b40318fc209fc43f8030829f17441f283ad00da066c4b289690e2213d40e2811d065104de036842b0bd219aa06fc79308d60db205ac21b104e159c301865d0b6a251a059c7490b4902be886826c815b0fbc60f405b8342016c1f1883081530ebc5a2406d87ca0eb47f1401b844a345c2ec86230b0e006c034c1530741006e188862311c6161c2ec801b22fa019e02b804f85a20b1c30388128037089468b858710de006c31188e30dda165c6b28243080a013c09b81c9012a019c0348fb30c6e21cc33d837b05a20fe2027c405044a345c2c3886f0036188c47185970372090c2a88d650bb215e431a804f06f61eb43d783ff00da02b439387410e423f7c380828f0152056410782f6815b18d42bc82251a2e17646b282430aa2165c2c3886f080a006c31188e30372013c3d6837b00da1bb405683f880db053c205806d227d02b61128d170b0e21bc00d8d650c46238c0dc8405009e0ffc3d682c90b0e08941218551016a359431185790c6a0aac20587f10b79013e37685d90af218d448b887306ca02dc5f0401b8c4608946b282430aa2161c68b85790c6a288c2bd86730036013c1fe887b080e02bc30a84c9015a02ca027ca23046606042ec8225048615446b2862311c6161c68b857b0ce219cc3a786790cea13ec0278179232615e431a87cb06ca45ec17b80b501be10c41c042338bb2188c2c382251a2e15ec30386750ce613ec511804f0b2e090c2a88d650af218d42b782890fe1006e11282430aa2359431185871a2e15ec33886730bb219d427d8a23009e165c31a81c9012a08cc7d9801b003a1f2c26484070af20ff443d91a882a73f240a9414f853a053c3e54597844a090c31188e31aca345c2c387e9037215442cb83c718e231bc6308c5f18c6294c6294597844a345c2ec86230b0e1fa41d088e30b2e06e42f78bdf0622356a2f7c2251a2e161c0dc87e918c2089468b85871aca090c2a881b90fd231c463185d9191e317a2cbc6230bb23e0c276857a872b41bc2f790708513269402b41b9844a345c2ec86230b0e0d2c4718d65048614642a88289037209641ca43a180a20e843b88596872b089468b86230b0e176402b8c05134a0e840b842898b0e188c471822507aa090c2a88d651a2e0a2411288e31f6a17641218d650b0e14642a883f103710a5e2f384bb072906e665b8ca5196a32ac65487bb0ba61b640c68c8f08de0a5c46787dd03722c1212cc5d904b2181c2bd4289972a2e4c5bf8b6f170a0a245c441d98bc2085c0d381d88cff189438b4665945a26dc1f78a3e8c9f305c62d4575809235ba294c5750a522b5a324c52f1ca119060a5803f029118fe2e886b48c7717740e884668c6f1e543e5462d8cea27222edc0190bb618dc07c88be80b3016435e89248bb7111c2ed4617888a111c2878018866f0cdc1e7460d8a221e222f2c5d706a9176e2228193003114463a48019001113c60f1819909e220da196c62f06590cf634487c300560cf43d041938aa61442013c017004e064a2dec0af0c2916a636486ea8b470be408e8111022d15be2b78d4d228d168615380568b2b0f044eb4591830e075a2c5c2a512c90fd661586d918190a5601091b2851f0b44163843b0d52))) (q (q (ReplayFast.packedGroup 6 0x14426483ef15560efc31185d9112e066c005885f12ca235c21583e50bf217a42fa81f7089e32a20fbc5d7077e1eec10c888719560c7465241e183020634342418183c20efc0fb8335082e06040e0c411176906062138417044e07841df81f7066a0f6c31185d9112e22e42158057054e2e9c3dd85d90c46225c4b287f90e560be40cd89cd13a2163c5de827f0f4605ec511845d02c606040e0917b109e0bdc450916684ff066c7bd82b1129609fc4508d56889f02fc4a181630106288c22487a309be0474158431d88de0c720fbc1e1031a105c5e781f70597104464e41f78c46176444b81f683c30f6c0c68051084e2c7c20b822715ca0c4c0f083bd15e107860f187bb1332265402b8411054e2c0c3bf86a316c2078416543db8c2a0634252841708d61a5c2c583358bae078c44487a30d3644f20e3c0cf00ad063602886230bb22014338882f12b6159c0c681c7042e061c233823908320fbc26b83db17f5071e0288427100a108c47e418d88321852052c4970d4901462ec842700a2088410b80a5031a203c5648bcd07e631bc0c381c70472326c4a782fb185508e60d5844e838f020c224895b0a32176403984a3063633a413585d31a0211bc5f19152831b029420c8596814b014410b82210c46109c052880f031a071c18082390b261e8c19a894f193a0dd45f64335860245045e78bb5075e09dc5388bc30ba62a345de42398c46088410b8239038f2b2c5418aa70c6e41441d7894f0d46164c4a587571521063621380a5101e256c28c8051042e088431185d903561254180818d03c613342c98187078a1e8c04181dd089201cc251831b04d6071c286833519c5071e67581c71a0513360288217014a109c407818d07e61a5c1ba8be0831b06ac4ad85190c4617645e7858b0b26061c1e287a30106077422484a306362ef41358e49031a2f0a24acacb15060dd454941c781ca39240e343358db2174c724849510d23edc71989530fa5029602882170442029419a83010832135c1f5c94f0d390cd620c85bc84730c040d9894f0c0d06ce10b858a814b014411086230bb218d42bc87c7014a06cc20a86148367061c1e28083211a08e457f81b30125030e1d783b715390146028859700a213242138335101e01441f785d7077e188c65b87bb01862aac18081df194a2a345fd8cab0db613a2061c21b04aa2ee40618ca4866b01442cb805109920fbc19a805107d631d441d8bfa87d70cd42138109083a089a19ac0510992014419a805107de2ee4056836f883e31d219ac21b0b79096663a8f7f17710146213841900a2105c1134051884e203c4ad86230bb2141c12a8551028204ec028815300ae188c2ec804e80a3188c12c80570c46176431a8579054e2f44028856d0d5e1a0c3f6856e859706843b78f7e855b1f0426741f58846203a0f9c22103e9078639587df063e098415683ea831313b437341078312041a07ac1e10bcd03262ae86230af212fc33f80f503e6032419a8820801b0c3c006417f8426069c07589510bba061c2c984cd06de4072028d17d00a20b2a044c4c322fe115c2ab817f01111a9625d86fe899b069c10980eb099919de33b86870d491c0e22b84da8e033954534403180622f2a137c26f09a51bfe28d903a8df700e46594185830a041a018c4d707aa2b945da8031179d1bce0b189148dc30bec613413787e231c2018c7d112161c44483842d114217443df83ad033604dc3708d5707ca1d7c1c681c502ca00c2375c21315151b861d691608da314640a346c98ace24da35fc5ef0cad11c62e3851b08e103c62f086be803303c400c43fb8c4a0fea35fc5670d6b3df432b40198442069c075815b00321ad235ec7490d3d1aee31790a08d6b231c015818303b10f6e63a8aab194a32a47bf82fb00fa14cc1ed886a88ff0fbc5fd40f381e645ec2fe825108fd033e38f80ce8d530bcc69b46a58a22111c88380188d471efc87246738a72171c03e86dd0896468c7348494890b1efc1c48301174e0e7c54b8277116a22ec5e1842d10861fe43958485178214e47c091a301c201f47cc8bbc890b121456080e10ce62ef234cc69915191a7e2a187b8811f023c1d686fe8d3b0fbc63a469787e631c2347c3f118dd1a2619689628d0b0fbc65b422f8f7e18c4117467b963e22345e7408f8b96023a33ac417179d19ce29e8ce68ce320143ff466b8e8a297a32ec6dd092903b62e380ec8ca71614271429b88de146c14d42d98c3e216416c83268557148415546459dee3c141438e3a86c700fc1b180d68c6f0fcc5504615884e0fcc327460787e6314a2f7c603042116f61f78aaa8b6b0fbc659459787de32d2283c55d0a0d162e1f98bae8b0f0fcc636455f8822325a26bc3ef177113261f78b0488d70fcc57e43fb8ab622b21c0c7870ca61e12107cd0702f2083c1638159051e0e0420b8bc711922b14180894f19210fe620c83e387de32ba056c1e30f7a066c1f980ad1a590f6e42191a2852f1f94318829682f32c5c163838119220fbc0bc83ef082e32ba0bcc7bd033605e41f98c1e874307fc11380008703104414742c782b2333a147ccaf051e05660ac8b8c80eb087c03a425b85323dd20afc3b309a905661ff8158825f087c0974159881632bc5e3815f19ea0e041638ac51f1e0e840ac8d0517ea00e442d825b19210b1e6578bc70702) (ReplayFast.packedGroup 6 0x16da0c8c4c9163e106c572414b884e2bdc1b840e38c3e188467a408f877a2192030d03908ca0762004c009084e023c07188c902f2279c03084c881c7038c03085bc81c7018407182fb08fd038e03081f7011e052c1f78a2f145634c40714061882201820a5c00900c20fbc2088cae80c307dc04781e30f760024213814b119205e40c8857313ce246458187e30fc20ebc030894e829707dc0478009029632445538a151432067469c80e2833b0dbc55340e383c61a345a586cd085606740cf87a50f4e22d445b842d117a198415b90430d72038c00f87e31049052e00481f7011e078c1d7877f129e17c43f187e1029601863518b610d821da447c87bb0b921f5c3ed822f0f4e0a04220806082972b1417d8c2280c3018411a888304d1023e0d984d7036607040d984d7011e0fcc0d98baf0542084411081f7075e00245e385c913a2273402b80f3061a2e9c11b82fd179a159c697814a846f1fcc2138fbf1e0e1b7c4078e37177908460d98a83063a07dc02b81b3075e00245e385c9139e272c04785e11f7e10ac11b86d5116a2f0421686c50e5607842428bcc83c3078469041b3883a105c0d9800903ee023c20b84270fe60f8c142821107de28bc5158c75195209fc11bc0bf0c3e17243dd8a711f7e10ac3d288b5116e10b415b88d507ca1b142fc85f50df2194c4a14211801207dc0478417084e1fcc11b83e30b920a1410b81a70bc218c45558abf03ca1f9482284d512c613bc19684b9158604147ca82111572180c36c86570a9e2b22142c2170bc21112047c1f707e600240bc82d115ca272c4e783ef177207040b583bf0c3e0d0c1f785c90f76023c83e819b1a66213c195828505b22594450895707ca1b146ab87db0fc61d5c35c828105950b461f5841d082e2ba40ad800902f217240fb87bb07de132463a8cab20fa066c427832b050a0b644ab846d08de11243ed82d119490fae20e8ae9001205e430f85c903ee1eec1f9841707de13242de8c75145e28ac0b58343011e41f40cd8d3305f60c04427832b050a0b644b2895720861b1413887e30d720b2a1b7c2fb17d90b2e24188fa83ef109c16583eb119207da165c3eb05960fe422e83ef111a0dbc342445d859613221f5c2cb09ae108c1f541f7859607dc2de43eb8d0a0b2e0fb83eb059610644038aca87d7104416581ff07f2106433d8c9c85a31b542ef856309590b2e20c8674846f03c4375880f0c0608da0fbc2cb05f607dc20c847e83ef07dc165c2d10596117420f83ea88bb1a14165c41905a2253c16542d188ba1064168446b840233a222ec44f179d0d0e1a185ab1201113e20b8684888b1894690880f09b10fe600483f90012342a1fbc5ef09b109de1d78276871713fc041400b8336002a1b9c9e506350cd6290877284a7185c1294327861212da078c21301e10576290815c8613111433b42af8446211a0fac3730f2107c630f832683ab08946a3418d82b22dca0c2c5dd030906062d382ae82ef160440141318bc61bf2092c48103a9030e3188d428183175c0bb40518a4e1372004c0c10012109c06180510076135a061c0092326090c21380510ace07d2028c0c100a216f2060c41100a2002421380c1075e030c31c803b073d030e1df83af074a090c2ec8427024a069c0f89089080204c40614125a326090c533841b125d03060049193084e105c09280c103e60602060c0510c4618dc5538a830b261ef44a78f7f03421e8c43488f90ed612240608390824b105c0049193084e060402880092326090c2b38805150629a419a8aca80a3002409280511fde063430a42478db60fd20d9c3af0d3901460c6805103660fbc2cb84d7061231d20d9c4270012464c02881f4824b063409283bf099104960c684270012464c028880f0486146431185d9048e06cc1f7859719520c0405f8125194a0e2c65586e905a3108c26b412580f61f744208124848f0634213800923260144407855503660b4421083ef0b2e135c1238ca485a30b441f78ca521c631d2168c0510b2d06ce264818d884e00248c98051030310644074051821200248c982430c46176469085610ef61e0c02880ab82a6015c31185d905a20b240558c1a80a318540049193048620142a78561082e10442c581e307e61a5c62f8c6318a6174c340400980a206040f980090b7a0024028818103e606342088aa6831b01440c081f3001206cc3118593031a085c54187a3075e1da45b0894f11f21224060c281152500260608009077a11fa004c0c1001206040d986230b261e8c0c683ef04fe2d2a060c4111a7200240c081b3030e020c31185930f4606340288b4b00ae0bec2088bed16960bec17c81e308921d44351876920a21dfc39588f911a617a42fa889b0912174c36a80c107021c7c60a80bf09c500260c0821709ae060410b8009063b0bec5d3400980a2060410b89cd0b5a06cc31185930f5e1eb40c687a3030e020c18e8009054211243dd8a710856174c45b8bbd11aa12442b0845707ee2f044158bc2863b0ef45d341b3830201440f986370c2a0fcc60781b307e6253c17d8be0836706cc0c0418d831a0c7434243db81ca268218ec181031a085c5e7805103e62b2c2088c9d129e07de17d8c2c83c30c3c38f8380830306040f081f709920efc19a84d683ef06041f781f7083a31d213fc2fb17f507de0c0821b03c2)) (q (ReplayFast.packedGroup 6 0x2a92190c0f90641135e483890b085a23e47cb8c2d040233aa098c6ed00521b1c09844cd91863b2a1cfc26105950b5e55583f1154109b61cf85d1081600243e8890b0e22133413682d718fd09b6136800918b51336205841304da0024491864e89930024603446780123302223c009198d09c61e8838284db0e7c3e8890b11f2107420582870f7a0ed48b682710f4600241e8826d180d0e7e205838f80122c22143c00918fd09b63e8890b0e22241c45085d122c20e7c1c7425b87820ed45f6413f84da01cc13886d5088e0a1c081864508723d0208fc0bf0a6e173c09f825b023d111e12d826c873f058c3ad42638bba119a044c4470111068e0d1826285970ed41cf40698c4601a2146c1270519061627982ca830311040c04089830a02221d0c2ff0ce50166143805882ef132c0bb4125836e049219ec42707410c26343833c85130c241444143830e050a21bc4371e09130e28c8326896f14642918a37064d128e20e8a33193e330c31583270fca128a23bc55301ce03ec2b5864108fa025209ac8b508ee2af421685eb0bd204d2254ccd700122e52252cadd0e7e2cba251c5191dd9125e0d38400892b1b6c02a40358b8a00d2131c7bd0766098c1c8449383fe21e2018c7bd00610fe66608aaf07f22c22248c44b0a363c62242c95b02b1116e47685f708b5118e24282a700fa2b620b3c16708c61e321afc5c706bd12160db8079054d120e3f28b6e863b1604004816b06390eee2eb816907762452233c1cd08cd11fe35d88d3105511e603d8a20862f0c3c18b860c88cb18cc0d087bd156e160a22ecb8900123332228ccd500122e4a227cbbb088b0024597441b82f22e321fccccd00a22eea1fbc26b0b621af21f9c1990ff9014623785270c5e175c0cc80e5140a01444ac87cd0be50fbe0d090d687d72ab40048a768163178431181870aee02c21f1c6310bd90ef65ca8b2f0e7e2dba04fc09f1efd0ea603f8492874f2d5c2848adc81eb03d404c439f8f7a402a1b8c42706e10e56566803915a90e262968be28197130c06583fa86bf18741af411b822a046c711411982323a1a053ce3d014e3c421b8c00907422b320c6c17903190dbe28a85130b6217fc32b434b869614bc28e8cba869732fc28d8cca857f0afc884406580ca25821a1c0430ee10cae557807d19810c762948af880d31764034426984d22c82186c45116e90c0e31384ec85a31a7c2d8826a84ff085c13f42c18952136a0e8c1d12361011635682c100890b2e3559072854f29b4567807b16750a5e2e383a6851b00fc3ea427f834e0fda137c73d01f61d2440d85ff0b6239e2134ca6d159e2cfc5028b3a84b32ca4593844b1655093e2ce84d483df12ec0f7423780121884663421180762eea0fbc4bb0e6a147c0fb41c18bc207020fbc63111ee237c4b1859b0a0907be31988f710ce237c54740b18106176431180b08383069c7f840e981d20c1a0cfc31901a2349a0cec191151201fc556419180f601e45fe414b8a3e0a5a079c54908ea1a641768ea6819f202c44240c58a4a17543df873508de0e52056cf97112e2592047c7bb20ad00de3448f9680630ea482b400987de002401b81b7084e00c4056842104561054047883112161c445dc803b03322fec1598700815b023c0188037082202b434283ef18022ee2056c41d0061023e0188009082216d2018c3ef006234fc01880370f7a066c0628037015a00242da800908362f2a018c08f18ea033c0048037036e03cc1a584171caa00c2079c009084e204401b81b70296105c11540cf811e002464b408f8f7a00dc0cd808f018b442c4188d331215023e01b80ad00122f2c20b8cb2806f0fbc067841f006e03cc30d808f077a031423c8bfa818b34d4047c08f0012109c408803707de033c02b86650d0a2fec5158a2f146203141ba8596818b03cc418890b11f2173c86f87a3033a241c0f181ef0fbe0ccc3f088bd038200242138191078a3c5c1168109157a1d441898f53018a0cc418186f91e8e09bc7b340cf806e03cc4188907157a070412c408f8382135c01bc057006e10440798831120e2af42e780cf03c63dfc64d808f17d9033e0798831122622040e0839f08562f3417e8ba6806f00dc187841101e6033c20c81e31062241c55e82050b563dfc48588f90b9e002421388111a721f6c36a8bed193a1b7c45e8c830e563892067c1c10012067a01bc41103ee033c07988311226220448588f90b9e07040c8839f08562ed45d38bc104023dd412d8bbd051a285c2b2808d1786147401b41f781e620c4489888103822e9c5f38a82833b185420880f31062241c55e819d1efe181a0cfc427093906760e0858a81e706740cf81f70322002402b85b50542084407983890abd03ce0048c2706ea343418c83bd14b2296c64b86a316c20a9c07989aa8423002461383bd0422093c2af419f846e067a047c2fd011d08de00484190b6907de0048bcb038306440e081f7046e105c418890b11f2186c23c87bb0b7a015c5fd841d042603dc18683bd233231d42cb82011c6e329211bc4170c3611e45fd8831122622045f342118dc22b1a0fbc009082e16d20e0c423089d06ce36a830f0e8e1c7c40e419f8012343a0cec0090b0d036e06d86271909037e1d780de832313240c88417033a10442e786a915c906760048b1a83230644004842703fe) (ReplayFast.packedGroup 6 0xe9403a840d0249028e20680a3081604fa0b4c3ff02d104fe1ff811f1966343c5e5816907921cfc58d40a38816028c1e18b47079202b4027831515ba2e3c5b28b2f0bae160c4348bf711f21dac1cf813e8147028c1e7841d014602b418880a308120f3a0dccb8f16ca173c0dc8b9522d62cba0dccb59112a2d52051c40b078e2d940568b47009e01343de8b5716fe2cbc0518282815b0ffc5b7404f815a013c0dc83c317d906e602781b907fe0b5c5fd40ad837209ac02783a5056e103416b83c9064205642ec862302e602b4616432195e2066c6168fad10b10b5e1f88be0856f013c14dc3ff17f509ae02783ff0372047c61341b9809e2d1a0bac619170905ce1e48af082d3047c136413796e22dac5ad912d1649049630f8c59196e32d43d481730f76400a027c1b902ea0ffc206804f07860b5c1d283c3078e10c4203812502d204dc0dfc73f01b505a61d283c3078e10c420381bf024b2c1462c8bb900f2175c0b481e3111e0cbc7208159195621442ec826b056e250c654404f881a06e40ba83ff009e0f24083824908620f2419083270686175c39f829b176a0874092854d19050d0e5818f9712ca25a447c82cf04023dfc5868ae5043a452a193c3270bae1cfc14d840b17690c9e3f283a5163a1b6c26a842f0b92464c0ac4321993a2c7c0cd82b3109e2af42c1840b179d0a6e14d8f9684932c1463a8079015e102c5dc410795962a9c5348aab00aa1cfc36d86df15062b2455c821d0a99013e20681b902ea0ffc1d283cf044610c41248159009e04dc3f283f10b92135436d86df18de153462f404f98b200c463a401384a2004c2ec8623020e013a00bc023002e08ec11f884d01ae1c7c16441b987fe06e41e483c3081a093e2058b6f03f7093c5918b3114d62b347cb915903f5093e127873f00722b4a127ca7d16ce2b7c0d08758837305d41ff81b90816093c1e3841f06222dba127c80b049d06e61ff81750372102c12783c708120b8c188c4a517290b8e56a8a7316e22db459287bb0ccd093e20583cf049205645ab8b6f16ca0e4c59741b982ea20240dc83c7172a29ec5c98add0f76199c20e8b2e837305d440483ff074a2dbc5ca8b5717262d9424186db049e20e20bac30b07fe05d40dc82e3078609b2171c3ff02ea06e4206826d079232cc6878ac7192e2c6c15acf970bae0a6e188896483732e3c0bac3ff074a047c14d83c3078e10245b78b9514f62d5c56e87bb00f21b3c15a8b2f02b205d40dc8619170a08645c4852b239e242c3888397037a463c5bf41b980f2173c31f9191121623e40dc4175901a2e4c17f853f0db63d6473184ab02e90a6e1ff829a80ef2e545b28b5700ee2b7214dc40d023e2e545b2912d0513102c597426d99660fc4636408f95ba2c7c0478afc83f7412415941938b9e190c2f585e916ca1dfc5ca417582ea10e421a8f5c82eb10dc791404f9836013a08fc193004e05d42028bb50c36247408f4175880a064c30d892b02e9064e0138bb9080a31d4896819282eb20c44838abd0b0605d20ebc6df173506fe1f88afc836700742754193881a32da0bac40d1939047e2068bce81f3242c3888909056e241c55e81e302d6066481881bf106d03ae358834303ad036e1f88bae813701f432e4035897a00d2013c417004e102c0048ca0811321b404d829a804f009c07c40358bc6155c31384570b66022427c87970d6e036a013c035004e09b40c3917f0b9e0b8c2058009032620c4484890b1226235447c8845083a0a24223828709923ffc08f87a301c2156433584491056333201ac5cf004e0b8c0f283d5081600240c988311212242c48982b711aa23e44228c37083a0a3c1438289006a111c4a18c071ffe047c2c280e1105619ac6664035980e06cc7ba40278816138c01a80270842102c0048831121633040fd8c7e804f009c2058288804f09b40c385dd078a009c3d185590cbe4052013c40b004e20c448588cf11f200245578cc10a762064603403581d6064c2058009006a186c321890b119e0f5414780090816331c6608927180d03ae2058009006a03ac171861b0c86242c4678027081600246608aaf0a761c22075c40b001200d4171841d0432102c00480270c36190c483842d09ba05d448588f901d60024205861b0c86242c4678d1b18fa2f4c5f24289801231fc68d8cd68327009c0c941fb91f224d20c9c40b02ff002455741758012330c68d8c7881d716ec640402785c6102c1368009004e03ac7ce818709e6159419340eb81d603e61ea840b09bd03ae13681a70426009c4f085dd0816061c0758f850d5d03ae004862702ea28fc0bf402784da0b8c07c85651f3a009c13680f910520e940d38213064202347ce85e305c61594075840b0c360024268817d0306064c25a81eb0cf228dc5058a350f6e1ef428e8d810961064e13682e30816002451f828881f3102c07c8009147d03e621184e9083a173c13681a7042603ac17183d50816186c00486eb0c56180c308861303da176c46380f902c61cf425184b7032645d48138cd081f309b4205841d0dd61844004862b0b9e084c171861b03f603e40c980090c7a0d2c2e7918d09ae0a1a0c9ccb9198a3324291917481f303e40c94027804e0c9a279c3f113f913a6136828905c7102c0048cd5083a102c30d800905c5138e1ea84df87e2193a26ecab11f2e)))) (q (q (q (ReplayFast.packedGroup 6 0xc5401b803108760894206816900260c5401b843b044a087c5ca8b2f171e300456e40318062013c4048c6f175e31c40588afd0e7e0ffc62c40b18026006c112804d0bc21de462f8c61191e1b64298835d1292318a018c04f0026006c0ac87b5006e02c401883f10262063c2848b0507fa2c0a098c3f10062004c026877902620ff46548ca5138232d2098cc831936270464440b18026006c0ac80370f6a02c40c783a68163004c00d81590f5200dc3da804d0c0a1bb40588b46809f20342048403009e04c408f8b56809f100c027813184da2e3a027c11f009d049676c835906b60d347664107834234b41d9876e81df39941a78e4a810f01e404340eb8bd21dfa06ec3c118ee0aca058c3b91ec902b6569839515bd015649884f7058a33b2009c40500aa10346168bed168e004c01b80ad044608745788ba704b6175c3b48355054a2f82056c055168e00a461340958aae1c0a02ac405002602b404a83ff081a02c406e8055043a2ed411181990492406c64e405581620374056840d07fe004c10e8223012a015412482b5179d01560f1805481bb02b420683ff0026088c08340b1815a10341ff8013043a088c01cc039160502b62058405012a004c1148029061610341ff8c97006e2f2c1d9826d1932068405690cd10d223e43b580ea815b047c64b83b308663d4a04ac405081a004c04a8223043a02b41ff81fb16b502b6206809500260874111803714f602b43df80b110160ffc24187f512ca1c441ca80790762275473785cb012e056431180ce8163004c2068095044608740fd83ff05c502b61ff81fb16e102560098095081608a204ac013042a2cbc009840d042a0ffc058404187722d42009c405002602540208af107fe00dc185843b1012102c6168bfb0e7e2e9a020c037012a1f64009840d07fe0c2c205804119362c0c05682ff07823c02056caa315521cfc5404041812a00dc185840b07fe02b4206801300720ec408380791e0238f4020809706823ac42aa915f021a3a5201ccb05163e00e457240db95fe1f52020ce3d0faa0a340208e9503f23b0a056c013081a0ffc1274095812a309c0148b47012b0ffc04a8c97023e2d9204ac01307fe103404a80ad006e32cc1368b1b054a3d7c68740ad95b62dac53c82b51721025608f824e80530ffc08f4013880a004c01480948027102c0148bb507fe00a406e80ad006e1f641d98bb9081a0c2c06d8bcf179a004c3f286db02b2172426a40dd87fe02b408f802908162f2a056c289005300a42068bed07fe06845fd901b1859028e613811f168d00a601b80dd0fb218d41ff830b081a00a464d86db193a45045538c7505fe36247e78f05032e04c2014c0ad03c600dc06e830b081a1f641ff81a10f7a0ecc07781590052028c1309143072103be1d985c901de0494780803905fe3442092cacb11622b22077caab196a0bfc78040ad96ca037401b830b081a455c3ec81a1076602b4077802901460984814839081df05642e48b9511622e4a06ec3ff01ba047c01b840d19320c2c64b811f03420ecc8668f0110d223e43b5826d01d70e341c8831f05023dd424485c90f46050c0ac40dd83fe0ffc20680b1826e2e3c0c98907157a2fd42c18b668147188c2ee801301aa03ac25940138bba061c058801322fe04e2014c6230486177401486ed0956128427685910f6613ea03acfff216e34b202ac19905663e2c102404f96de13945b24037874a013c051803700aa2d1c03a801b02b2275c04ac40b174d01d65a3817305ad015614d8037809e028c00d8159024a01d409f85c90786089400d8315074a06fc0b58037101607542b3854d02ce275c206914100aa320c6448bb50922056c64540558ae6066c02a83a908162ef202accdd178201fc0ad81c319e222ac4274037837e05ac1e183c9044a0c541d280dd006e015404a8c9b19060a446444095833609ac1d48ceb092a33a202ac55d01a205240a6806303a2025412880ef05ca0d4a01bc1e50c3e08942ef85631f6a15542ff914107ae00dc64d8c9d1912052c645403784d6079402a86db1a2234043f2803680ab066c0b585c90ae601543ed8d03129625344aa862f11523e94037846d03e23ff40e1426b99f2125467b40dd82d60894207880901ba45344eb8bb517822ef40cd83a8837f0f24112801b062a0e940b7880b03aa159c2a68167161e2c342488477162105be2e4840d163a22c458f413f80ea0f0c1e48125009e028c047c01b02b2089418a8add011e07542a6840d22ae2d945c28b7f03360a5c23b8b88811f2b742068b65172612545ca4075824a013c051831500ea023c09f83cf08120fc4638841d037d023e00d8159079e10241d2808e827f006c0c78159044a2b7409f880b03aa159c2a687b502ce2d5c3d4816f018e3b8209fc01b02b21ed409f86ed0c0a2d5c3d4816f1dcd04fe21880dc80eb049402780a3003605641e3804d00ea1de409f8075078e0e94206868f2282172436d89bd112631c209fcb570b9218143d48b6521a62dfc4668b84824b013c051801b02b20ffc0928b6f07860f2411283ff074a04fc0ea854d160a05ac63a819b194a0ea4654413f960a31d43de819b111632d2092c04f0146006c0ac831507fe0e94056813f079e102400d8159160a05ac3da818f044a049462c880b03aa159c2a687a9000e059c770413f87fe) (ReplayFast.packedGroup 6 0x2ed40b5814a82af1894157844e810f01fc072808700122e54077c66101ab22d4053cbe7168d021e29380e5010e18941578ca300fe335c63f91d308223282043c05101ca149c240810919462c0c202837107f101fe206807f0ab620143128423023501fe2ad880512b618944a281b9126206b203cc33d0889004e40584848023029c0ac8261014e001c1e980110026115c0c787b506922d5c3da818f001205e430481b28027029c0d6800700f2004c04382a714ca01fc1f54079814e06b404b80110ab6001c1e982570012067413285d90486117c1138079180d021e05381ad08c6004e05381ad012e00442ad800707a6095c00985d90486117c1138b4700f3349431a80d3019600a409f85a91cd6392c0af82788027063c3da823316ad004600383d3014e06b42ad8011012e004c4ad818f0f6a09941a4800914de2b440438b3280270044069807902be05642ad800707a6029c056878705ce03542d0801280f305642ad862509ee182c05381ad0c6a1e0405680790316063c0ab85d9060616a203cc00707a6020c13285a1183100460ac855b0c4a13dc305800707a6095c05381ad0c6a177c7c980650f021b9405681c9010616cc0088501201e1684327801318322abc10f807901dd072600383d3031e1ed41a485a10c9d029e312855b0c6a33840ac80cb0392136c27b8f91057e15d4494860b0f0e05ec05385df00c9029e00383d304ae025c13280091832105c113826905e2029a132c2570f6a025c304819d1cd909860af843c80cb12c4256900f0b7e019212dc91b0a0506ee6638533198106ce1e982571dba0d2418e8b52828f3ec40d98252823719540dd865a823306642eb8a251fd902e62a7874905d20e8c1b780b9028e0ba41d187490e3602e406c854f06de144c2ff811904b640e40048b8516fe031c08d822103a629ec2998f6105aa2e1a12dc2630237046c12441198a9e1d24174821510162dd43a4854f05d20dbc05c83a30232051e0ad8217012d04663a4854f05d20854405844f01b21d24174871b0a9e144c25c8215101608dc31981e319ae1684650904520361f945228962817303643a482e90a9e0dbc10a880b0232086c110824f02362c2406c874905d21c6c2a7836f042a202c08c821b04420c4c0a383a3049e046c5ba83c10172113a08dc009088a2b74004893f172902e605c85d709e205e437981708233153c3a482e9042a202c38d83a3023604620cec19d043d04666608c07198e0464557411b8a9e1d24174871b074600245a38a7b16fe2e1408cc07d04c9045e004844f172a2d1c1868b4d16fd043e08b8005021e046c71841178232045a128c7ad1181093e603824980122d1a123c007044d085628a85130b6243ea08ec007180d046e2d1811a822b0c7c138410f822a043c71341198226085208bc117023a0462119ce4b1c6a0da47364229851608a41498f2c84530a64145422580122b72044c4bb04fa1c2c044422382c200aa10fc38f15ad08562d1811702163a7a102cb8f0012334a100c2eb059907ee5ae8b7715ae44845b440578012009c669405580aa015a00bc01700ad07e6119805683c30c5c02b40cb8196015a0cfc19f00ad075e0f0805683a30fec02b41c98392015a0a1c14300ad06fe35b805683730f6402b41ad84f6015a09bc13700ad065e128805683270ae402b41738586015a0b7c2bd00ad034e069805682d30aec02b41678e32015a0b2c31900ad057e187805682b31c7c02b414d8e3a015a066c0cd00ad052e31887bf03361c143fe40d181a2015a0a4c00708a103fe39f81e30332175c3dd8631076a1dfc828876921c224542f887e30fc2252c0b288f30fae1f6c3488180809b013407f40c9809a03220a1c04d09a504fe02681ac827301341a34137809a17f2098c04d0fdd04be026879a823f01347d740e9809a1a2a015c04d0055000e00183648053001c0148a3e8163213402b40ad8592015a051c0730da1023e300917280ef001c62d804f80122d5a026c04d000e290a026c009137101062608fdd09ed00e63a5869e806f126c25385c2805300244db401384ce004c59c83ed166d004e0048bdb07e22fc2003c057080a001c0098c97081a343c2058bcb07fe1bea009c40b080a0ffc08f8b2f005200dc5b28013009e2b72009c01307fe047c5b78b65009a10345bf8b95208a259447c8201168d00a60148039000e3612014c029007310142058013000e10341ff80a300722dbc03b804d0371001e0038013006e08943ec403987660102003c40b000d00c629886dd053d001e202808f0062103400383ff0026006c0ac8039015a2fec5d3873f15e102b6056859517722ed424a8bcc815b2c0c58283b302dd00e65e78b1f0b2a30b2003c0130062006c0ac8037044a103402687790dda28041ff8039000e1bb43bc85e107ea303460a8c2b191e14c42258c1d0aa23da2003ca010b92001c822896312ca3e9447c88cf015a326c64180e9191102b649d846a800f075c63a800707663d8a01cc6ed1a2232746168ceb19f2091c1d9844b1ec500c62028013081a2034018812f011e0ffc08f803919661b0c5e5408f880a0ffc056840d00262d1c058808f16dd02c6009801b02b22d1c2e4804d0c0a2e545b2848302bd02b65c7840d00620ffc009863d101a04bc20283bd0159013e2e782a510d2242c67740318026)) (q (ReplayFast.packedGroup 6 0x452c2b08011001200145c28b8d00462e24290802f0b722b742e58009041a3aec20e841716ca2dbc24183ad03363e5c036896502223f9a017c0091712109c22780e51d760b747ac82fb168d008e00580b28023002c0088033016a1112008c0330022002c3648224802306dc19e87bb0cda252c32386d5077e06644279185002201cc3a982f9084e002c0ff81b711fa24fc31880090ace1e2c39586c512ca25a4167811917423fb4236844100ba121c0f39155135a00bc5bd401988e204341af4011833219b4694400b800a18d400585e1006e00442bc862304a2230400981f3030e15dc3d182430106085c01180190082012c02a81ab04722c2c4c785110286057c1c0405980122fca02ac00b006e00440098243042e00643f984270849012e0c382510c4617840a9826310de0dfc11c86288083002c00880370026090c10b87f30032109c03840238012008c11d823f0dee267460d848d074a0be45a540198016004401b80130486085c46087a303e60024213844f1a46002421383af00822d2a008c037001617840048427136e0044150804b0ace23241108657089e180c00c404b8022109c0258417089d012e0088009084e10445b283af03421a34020c30d168d00462138009171a172400580110c622dbc241904512c625944b388d5119e21d40208a7b00aa012c22781e909de0cb48e984b9150a2e2202ac009171a187421380050a32153c2b08b89019e031c25d903b091e042c52e404b8016069c10b8009084e01045b7904512c6120c5c685e100221afc0048a7b16de109c5a3815f061a04141748b890a420cb41ee8f4a808317842b388c904421ad4227403780122d5c21383b70f76002c008800900822e341ef856916fe252c55e842d208a2dbc20b844f1192410c53d85f9006e081c3928b888083109c1db800b0fe600240f98a7b00822e242a787490486085c22780470cc2038452f8116808f002406a40418012002c0f98a7b002230a401bc5210012109c20b844f17c60352005c009001608945ab8693088a0fb420b8b6e8027176431180050ace1dec2b087830155002e005800915ba00245a38427001224fc22286d714f60c341df85d70f7639cc53888b90f461c441828a22801700240058add168e24fc20e84448017106c3f98009084e2b748a08b6515d2066c0058b6f208a44844b287a30e221dac050838d02c60452005c7f300122b745b282a3088a45043a883d5002629ec00580a680270024009815b1711004e084863100261da420b84448027066c2e4857311f21c443b588f31ace191c0508151059611bc3d3816d00b100460048005170900363a48214800b010401b8011001a00144be8a7b155e004c541804713da2a9c1fe8aaa808318944718011001a00dc020873f038e3282023c3b50bca03fa020c62511c6004400681b70082063436b844e808300dc00685d70c4a238c31880110ae62dd45dd816b1ae2056c067845d08de107463f83b503360304331884f11ce070c24581f0806f001403f86251596238c254401180fe109c2548009001a00dc0088444806f00342eb80370012109c0db86251ae21bd40ad80cf083611742378573082e10745b783e316c900de004800514f500ce0048a7a802324fc5a3400d80220034004800500661de453d4033802208940064011800a18940ea82af14d100360028b090ef22aba002c00d0432156c008807f001a004c14285550212025c00240118022003403f8013050a156c0198219000b11740678527000a021c03d8224806701fc0068013050a004408480968023177c006807f00260a14084855b0c6a0564008815f002e00cc0df85b3012a13043d68138806701fc0068013050a00440ac815f03f2032c0848017027e3e4c02a86250ab618d401b86e30dca1db4023820b082e10741e8825b018601942df8499093e04ac0f5808f0082034c17b813903260ce401987a302c6012c5a382fb03f501961428f93083a030c1e885df0212189431a80650b86139c1268473095e0e0c8d6900e80cb18d4105841d018604ba023c2c1021d00de0ac815f070208040ac815f07021d0c03f800d00260a1400881f90196042400b813f0bbe0154312855b0c6a10741e880c300ca1164288804706ca00dc081824e808f16fc239879d015e0e0c0f68046812b15e404a845700c9034e75a8e5d02263d3a061c3d104b62df2057c4ad09ce04ba043c191043d0156106800c809705e430f828711a20e3a00fc429003e0f0410f401f8852301a009c21d0989003600984530212007c05c800d02b202b431284bf03a2034c2ad80550af205647c886b30bc218d435e87490b8216a40eb400d897e18942ad90970e920b443be8f9109fa012c006401f87ee202c3a4822706c1004e312801f17862e2422e82af080a004c5888c8b00f602ba00fc0870026113c04380e50026042403f80cf095215548e98227003e00d46508075882231fa01ac00901dd007e0d087bd019e039408484cb0c6a474c82890e10552082445a894b10b6239c2fc85e90fc21f8c3c7896b0ff21ce40a58b75147e28f401a8ccf0b9209d400f80c3180e01d41d981070f4e10fc0c081550b11052e00480a6819f119c5bf40138c4a156c15780cf002610145de8b7f161a443c641408780fe156c2378087179e174c0ab8ae5089e004c2028b2f0ae6) (ReplayFast.packedGroup 6 0x57c006854f0006269a006c0030a9e00140af874901720b340068a5f08ea177c50b82ec801b02e43a4815f0476003407482f6801b0014001815f01720b343a4854f04760124026802101f6035a001c54f001a17fc23480030eea1d942d28d4a801b001c2a780030eea19542d8800d01ce046a001c0030029005e29980c0802b057c87e4003802e1df400187670082184401e86ad003a00542a7847b05de145200ac00708f6153c05886d30f9204ec08180150796065c026401d807a153c00b877d00061ab40b48041098e184430780b10ece050c00e854f07c2033c00280d900d204ec36f8103002a01340cb809b007d00560038891002a097c6b1836b035e1634138401d808a065c021801d04e602141994045800e043c08f833b067e0d14021c02b00d6094a020c0070efa000c0588767002e153c234850f0a2617040a681430086184c3cf8131021e05540cb813b00820ddc0b0804c8087153c234877d000602c43b385130286143c2df801707c2033c06c8005007a026c034813b0dbe00fc020836b06f21e82020c2ef020500fe003813b00ee043c3da8609077204b41e58f64807b1df40aa8003802e1df404e800302760bbc05b4003813a153c00b83e10ece1df406c85150a260dbc23e847b0bfe183c30884c7000608f405b89ea8007001c0a185bf0b8202740b7814d02ce06143be80cf000a000c0668137044200f401f857b036a04e4087403f807e0ce418483ce807f1ed41bd804102c100f6003813b0dbe03bc145801f1cc1000e0a185b1013a05bc0a6877d000a00cc60d8f6d000600fc050803d0a0201fa01fc043023e023c3d1803f024a02dc09d403f800e001401f8b7515ba002c03d82b116cd010e0038005022600fc5ba800b095100fe003800902f2111c1c7844d1941000e00385c10b621df40ee80030f6a043c09683ca800716c42df80a7000604ea00bc54f000a010c01f80450efa1d9c03190d9052a005c1294063824e04cc1b7404581a6010e2a78005010e059c0a6804312b626cc02280970a9e17841f3865503a607342ff807f014211a402040458086011487e404382d6010c3b3814d010e153c0028063012626cc048906508fa1452049c0050c461764049815306e5024e2ec862301b6297a031c16b00861df405887670a9e001403182430c46074c0e581cd04c6288c0d4854b03ea1844263822280c705ac021877d01621d9c0a680870a9e00144d9809300c6051a043c17301c61df43b3854f02d2285c3bb80fb0442021a0b9c0e302d71df40aac0b90919038e003815b0d9209ba069c17321f903263f580c8816b0bfc09d408982ba145a03ec88102a9012e00380cf19aa117405a846f01a5009600384231776001c211880500fa23f40128033232600140ac80cf03c60634055805518f610543e3829d08c20f14025407d800e03640ac8423019e02240b2845d00660014071816b19ea01f4429416b800e00cc002818b088d05960038bba811320140ac80cf0d9205e40038005031a331c00388050d9202240b58b088113146c0b28088831b001c06c845c831702fc0ae844b11a6297201dc007007506062c7813a81d316bc31686cb0d4e03a20bfc2fd027505b60038b0882b3001c5ba4157800e328203ec07d0275055654b813a81ab2bcc09d4067800e1764311919311fa089c06a815300cd05463888195027505060038230812b001c04a41178dba14f457340c182d60302033c5d90c46256c8c981170282019a0a5c19b03b504fe31191930026345209dc007049d015e003805716e904e6020811e825f001c08740cf800e033a001c57d0cfa000c05b403988f600e2061c24b06ad0006003800900022e4409c812f01860bf46864001800e12a4000812f0273001c0ff849c805b001c0b28009092600ec01680591ea62d2c0e783c506ce013a016cd39005904be09c8059025d04e6003849300122d1c36a816500120a6436f828116fe1594046878b05e23962097c00906622e3a000c149000204ae1ba82488003000400381ff045a0024084805b16ce0524004841116e22bcc5a4412587360e7405041198a5a0f6a056c15f015902be3f382ac806700cc00380ae82231d1c08841178caa04ec32c410f8c9e3064087411580123352089c33b066d03be11480ee8223057c3c4410f92462dd2086c7e51941042e0f183ee81df39ac13c8e4a81d730242f580ea81ab15744ad40d38db2174c40b40cb98b62dd420c89228157148405540c3980600245a140c1817e188407683070896116a05ac45d0a4a033a03ac00700e902ce003844e815f05fc53a40ab8c4202fc19a815d02c6234c1c540a78bc208e2026c04d04a50286092837f00ed026e004800b1729025663f83b51611023e1c2835100ed021e17a82f680ff0e1c1a4807680f31b7c750404f809e2d4a038c7bf0361019630c85348047002c1d5802280bb14f404d40558a4e32f200dc01b1191014600388c8808309043cc80e8806f14840f7402f8c4211fa00cc019002204240058079001b153c082800c803300bc0088109084e00641138371004600440048005006e2de40288b28806f008c008800b001200145bf85211e3e002444e86f10886096478d4019805e002420b803715ba00440118009084e00141df80cf170a2dbc03d80190cd100de0048b8c805f00245c440238016))) (q (q (ReplayFast.packedGroup 6 0x4023850b0065007601e814901a6056400e809d00e201f44b54047807a034c00e809d02920564023827716c9011e00e809d029200f401ac0d30a1a00da00ec0350066007400081590846011a00ec035006600040ac801d02b6011a00ec035006605240008159003a0fa40bf8f06808f142c0594035829200040ac8301006a2e3c01e80d3008e1074059805915ba1784026857f01c22e1429c841102b20c040008b6f17ea20fc60c812300e6134202cc41d016605641808752809b056401e80d302920c0401a8b8f008e10740598411000217842bf8b85035618c40ac8b6f090607a45fa839911ce30641e2840105a62e340b184ef060e12e47ca80ce808f034c0ac8b65008e02cc20b8b6f018604ea023c15901522d9201ec149084602cc69d80d502b100d60a48159006a037c5b24035883e052401a80cf18a2242c46785cd0a7e18f40ac830102120004069801d1e3e3c1c2b882df05ba0b6c16a8f251d66422c77d8eff0e621cb4236811700bd00d60a4853f02b20c0400080350a820b847814037883a02ca01ac149170a01940ac8301122622040ac842b00b20562000c00116ca00dc0698047005200d401e80b320a2241c0268b8f00d603ac7bc8b8d00b6033c50b813d0489016e3248523170a151c04e404d80022d9401e80b3034200d401b80d302b200440118003000a033c04e8bb1170900f60008b65006e034c02381590426085c0198b8f082e2dbc1f68f97009e25a427a8f791aa631445c68b85097a033a01ac14902b200045b28047006a02cc10982170066037c5c7403580022d9401b80d3008e056489680a9171e0c041108032800301340678047006e034c0008033006a02cc10b8b8f0a7611542098b6e806b0004019803701a6056401e809d01ca00d201ec159006e034c00081ff00d6000c05c4001806e034c0ac80470442084c5c7803d000202ca026c047006e034c0ac841d016601340198221171e00f4000c135000239cc09d404d82b200dc20e80b301a6042403580230171011621180b2806f00dc0ac8045171e108c059806b0212016a022c04702b2088410b8033016606841d7804502920db412e88b5019e2af41c4820910aa0272022c047042e02cc0148003000a106404e8b85008a2dba023c04716ca056402e8b6f15ba066c1d6806d171e01340a085d101ee0fa421180d30f7e120c3fa882d12ca25a430c871109ea2e140e2832901a2028a036c04716ca017403687bd15ba175c0ac8b6f03360eb421180b3013245144ef884b10d2013c0b187a30ed6228c05b406d96de2b740238b650336056406987bf09063f3c1f2806d0166259410d87110066052c18080cf00462e4a02ec05d00f3105c059405d808e2d940ac8add08320a8c06940478822011c20e804c808f2dbc0ac80470292017410d80d50165017602e8423048d01760ac8b6f01a6011c0a48add00ba1cfc059405d84360694019404782b2107c069800b0032107403f4045900a1b2401980e519fe21ac43a86a5019e22142b08601099e02bc3e2814303c100b60048b6f171e011402d8b65083e0114019803d01a6000401640458012011c55e8bf50b06034c01bc41f16c900be001809d01a62acc008401f878204ea00ac46f0149004e2aa824313b1001e7c9804102b202440b280070a8a0112003c109066a02ac0b183d5051e04bc004803303fe001c03580c10a6e43ac2e2890701f22af40b685830bc60b4c024400787aa0a3c09d857303ca002400380030ac2027415580370e161f9400a88050221001e05f81e50012001c29c82ff01120114009874d1f3203844d040139532034a006c03307aa02c40488009019e00340b28013051e062c0228003000e005e1d0813a802700cc1ea80b1025e033c004800d02ca004c05f80ab02e20c6c0228003000e1b6408e80970dda38aa009c1e50012058c4a180ed10be0b1c388818707e60282006c0330012035c06783d5016202fc09781e50846003401780a1002e01ec163801302c6250c42f88610e22210c0de801f08f1004e0b8831b0042004c714402f87aa003404280cf006602c405f800901b600bc0e081d90dde18ec221813b06c6026c03c402f8846034c3f280cf07aa04bc05881e50012058c0c3828f013615cc2e38307005e23b40228fb70006001c02e813a810b00cc06780b1017e192c311864d02ee0a3a006c42301a61f9406783d5025e02c404281e5001200cc0718623051e026c2b98017005e085c13f85e1008a040407e800d22be04a426640e38066002406780b103ca1364050801700f60b1c07181631286054442f40e3806602fc0b8831b1c5902e60958148815b00847c940678c460954033402b8302033a001c0b90005005e0ac8041002e05b2006c1d902fa060c0154003801a000c05640db842e3452003c00702290366003810c8197001c06540d7800e06ea027c007009d034e00384a8819b001c08d401f800e007a060c007040902de00382708163001c22340a1800e0e3a04ec00708b9026e003837c812f001c1954093800e0842048c007046d023e003830c810f001c1424085800e199203fc00711f901ae003822c80d3001c5204063800e28f2026c007045501260038c7e808b001c6664043800e334a020c007198d00fe0038c5a807b001c4084021800e203a00ec007102900560038cd6801b) (ReplayFast.packedGroup 5 0xcc007842301660054028816d01261934328802a802b108c05980070066000400480cb002a006c03340158002002400780cf002e010421180b3000e00cc00a805102d9005600482c7036e00544194017883e005c224800f084602cc0008009000e00cc3bc816d033218940128029009202543de82d9041e012c2ec80810192055a00bc00f084602cc0008009000e00cc3bc816d033200940a480cf083e012404a8a2712aa01bc83e91851376083a007c423000e00cc0598051001d005620f8094801f000400480b302da003c16385950275003e000800902da02cc20c81570bbe188c040800d883e0122003c00d084602cc0008009083e01240f1806900c6001c0a4801516be0274085886910d6106447c876b1272055c00b80bd017602d409d852d03421ef436d83b30d42041c0d1876314fe0e4439783250646003c34a8234802f02d408c4007801a108c0008009100a106400340158002002402080bf012200342ef84230166107c02481a103c604243378539013a1d342a484751f32429c07082ed0972080c752886710d6235442184e10eaa0482009c017058d003600980010012042420c800d02ad004e00080090846107c02480b3019e015404e874d004a052436c853d0ba6189401c85430f7216c4236841902ae11942b98e090312083a003c00702ad0046008800101a6002c01980090092027c059852d0026055c06c81e51f2e259c43a8015010e034c0008751001205b406280ad019d005639a80090122010479a859f03ed004e00080d3001600cc0048049013e01e2008c00b006a00ca005c0d30e6a0004004800b0442086c0b680b301ea1a8c03a815680170004004800b00921074049400b80020024005816d000200243bc80410bc2034c3df8a530116014c06780e108da158c04680130289002e06987350002002c20b86a30165002e004815701b207947cb80c512c6033c2aa8d1700820cb416340018002034c008804480030044059801d0002056400a8b8f000a008c0059193003201840638f1a802b05640178b65002a2b7400880b3005a00cc0a78417090500b600a8add0ba200bc00e801101662d94000841701ee2dbc0cf8175105900560ac801d002202cc0178b65000200a420b8b6f1f2e0fb44b4804f09ea3de45c68497074a04ec33484550986023a008c02f16ca00b40698011225a2e3a008c02f16ca00b406987bf02b2068400e8003000a0044011809d170a039451c80cf0b320052016c02f16ca0074000802d171e000c69e809d019e015401d8032805b056400e863d083200b2017c411083a02cc00e815916de00b420f802e803b00745b2803702b2)) (q (ReplayFast.packedGroup 4 0x4e7cb81e50bf500460008009001a010c003800b0292001402080bf0006027406980b303c6057419a88530156216c46988e702c601cc163883710562f642b985c902da112404d80770bc2158405384af009211b4117400f83ca105c0ab400b800200240068043000e034c3dd87510042002c0198011013a003c082869904fe033c0b6801f03bd003e0008009001a010c0038011013a002c3a88021001e18942a180cc801f000405981e30012002c019800d0086001c008809d0ea2008406987bb008214e405f800f019e174c36c80132326091c00a8449010605ec0b187a3128621743e94015800200240068043000e1d4401080130016004404e8033008214e405f800f019e1b6406987bb002a058c0c39059007e2534141813a802b05c43768ea880270004004800d0086001c3a880210016004404e8033008214e405f800f0026033a007c5df01e5002e003875100420004004800d0086034c3dd800b013a056c2a889fb0166256c0b682c70332222c09d400d800e034c0008009004e173c05982f300920004004800701a6009c059861b125610440ab40078002002400680010012001c02183cd000e000400480571efe02ca003c0010012001c019800f019e108c01280b30292005c020805102da00541638031027500560008009000e) (q (ReplayFast.packedGroup 3 0x1242b9801280230004004800701a61eec006804300160524007801102da02cc367815700c60eec07f8074802308840788092801f0004004800d0086002c0a48033002200540078217027e105c097400f802a00cc0008009001a010c0058149000a0104001809d017e02440b6800f0032112452e88d711b623e4388886303fa058c51187a3002d00660008009001a010c0058149000a01040198015001e05b4041817b02c61e8c4a1885f11f21c4400bc0dd0275003e00080090066003c0084015806600440008009001a010c003800b029200140208003013a024406982c70ae612ec3188009083a105c024815701b2) (ReplayFast.packedGroup 1 0x780010012003402180070016052400280410006027425d809101a618c400886d7082e1074163815701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30795 : (runProg 6 (evenMask 217) (s30795,get4 s30795 0) p30795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u95 Z3250 95),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z735,Z4442,Z735,Z735⟩,⟨(R u95 Z1601 95),(R Z5375 u84 84),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2316 109),(R Z6568 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z996,Z4772,Z996,Z996⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z6881,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z344,Z3739,Z344,Z344⟩,⟨Z1221,Z4996,Z1221,Z1221⟩,⟨Z1995,(R (R Z5848 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R Z7333 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,(R Z4052 u78 78),Z495,Z495⟩,⟨(R Z1355 u94 94),(R Z5166 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2155,(R Z6232 u64 64),Z2155,Z2155⟩,Z2884⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z821,Z4528,Z821,Z821⟩,⟨(R u95 Z1617 95),(R Z5403 u84 84),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 Z2338 45),(R Z6712 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4836 u62 62) u126 126),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1875,(R (R Z5715 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z7017,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1255,(R (R Z5057 u78 78) u84 84),Z1255,Z1255⟩,⟨Z2053,Z5984,Z2053,Z2053⟩,⟨(R Z2781 u126 126),(R Z7390 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4128 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1399 95),(R Z5201 u84 84),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2217 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3394,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4583 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5492 u22 22) u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6773 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z268 u22 22),Z3620,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1134,Z4885,Z1134,Z1134⟩,⟨(R u109 Z1924 109),(R (R Z5759 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z7176 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z399,Z3845,Z399,Z399⟩,⟨Z1301,(R (R Z5082 u78 78) u84 84),Z1301,Z1301⟩,⟨Z2076,Z6048,Z2076,Z2076⟩,⟨Z2819,(R Z7511 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),Z4216,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5290 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2239 107),(R Z6400 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R (R Z4716 u62 62) u126 126),Z936,Z936⟩,⟨Z1775,(R (R Z5630 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6824,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨(R u87 Z1184 87),(R Z4922 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨Z2651,Z7276,Z2651,Z2651⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1322,(R Z5132 u78 78),Z1322,Z1322⟩,⟨Z2092,Z6130,Z2092,Z2092⟩,⟨(R Z2865 u64 64),Z7748,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z617,(R Z4292 u84 84),Z617,Z617⟩,⟨(R u95 Z1503 95),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2275 107),Z6476,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3300,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z749 u16 16) u31 31),Z4466,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1605 95),(R Z5381 u84 84),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2321 109),Z6653,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3521,Z176,Z176⟩,⟨Z1000,(R Z4789 u84 84),Z1000,Z1000⟩,⟨Z1850,(R (R Z5685 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6895,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5019 u62 62) u126 126),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2020,Z5859,Z2020,Z2020⟩,⟨Z2731,(R Z7347 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z505,Z4076,Z505,Z505⟩,⟨Z1360,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1360,Z1360⟩,⟨Z2177,(R Z6246 u16 16),Z2177,Z2177⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z825 u78 78),Z4540,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1636 30),(R Z5411 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6725,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1071 87),Z4848,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R (R Z5730 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2553 113),(R Z7030 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,Z3810,Z381,Z381⟩,⟨Z1276,(R Z5065 u78 78),Z1276,Z1276⟩,⟨Z2057,Z6005,Z2057,Z2057⟩,⟨(R Z2786 u126 126),Z7401,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4148 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1417 60),(R (R (R Z5220 u22 22) u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2223 43),Z6332,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z905 u22 22),Z4600,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1731,(R (R (R Z5508 u22 22) u62 62) u126 126),Z1731,Z1731⟩,⟨Z2474,Z6781,Z2474,Z2474⟩⟩,⟨⟨Z277,Z3651,Z277,Z277⟩,⟨(R Z1143 u94 94),(R (R Z4899 u62 62) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z5767,Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R Z7186 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,⟨Z1306,(R (R Z5087 u78 78) u84 84),Z1306,Z1306⟩,⟨Z2080,Z6061,Z2080,Z2080⟩,⟨(R u87 Z2823 87),Z7559,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z593,Z4234,Z593,Z593⟩,⟨Z1451,Z5302,Z1451,Z1451⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6424,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u23 23),(R (R Z4749 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1781,Z5642,Z1781,Z1781⟩,⟨(R u49 Z2495 49),Z6842,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z318,Z3708,Z318,Z318⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z4940 u84 84),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1979,(R (R Z5812 u62 62) u126 126),Z1979,Z1979⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7291 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨Z1327,(R Z5138 u78 78),Z1327,Z1327⟩,⟨Z2096,Z6152,Z2096,Z2096⟩,⟨Z2869,Z7818,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),(R Z4300 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u95 Z1507 95),(R Z5356 u84 84),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2300 45),(R Z6492 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3313 u124 124) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z4492,Z772,Z772⟩,⟨(R u95 (R u87 Z1609 87) 95),(R Z5391 u84 84),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3545,Z189,Z189⟩,⟨Z1004,(R Z4795 u84 84),Z1004,Z1004⟩,⟨Z1861,(R (R Z5696 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z6918 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u87 Z1235 87),(R (R Z5040 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2044,(R (R Z5871 u62 62) u126 126),Z2044,Z2044⟩,⟨(R Z2757 u22 22),(R Z7357 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨(R Z1385 u31 31),(R Z5186 u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2203,(R Z6256 u16 16),Z2203,Z2203⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z829 u78 78),(R (R Z4548 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1658 95),(R (R (R Z5441 u22 22) u62 62) u126 126),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6736,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,Z4867,Z1093,Z1093⟩,⟨Z1886,Z5743,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z7058 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,Z3816,Z386,Z386⟩,⟨Z1283,(R Z5072 u78 78),Z1283,Z1283⟩,⟨Z2061,Z6012,Z2061,Z2061⟩,⟨Z2792,Z7434,Z2792,Z2792⟩⟩,⟨⟨(R u107 Z556 107),(R Z4160 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,Z5247,Z1421,Z1421⟩,⟨(R u107 Z2228 107),Z6360,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R Z4644 u62 62) u126 126),Z926,Z926⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨Z2480,Z6794,Z2480,Z2480⟩⟩,⟨⟨Z289,Z3656,Z289,Z289⟩,⟨(R Z1147 u94 94),(R Z4908 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨(R u113 Z2617 113),Z7200,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1313 30),(R Z5115 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2084,Z6084,Z2084,Z2084⟩,⟨Z2840,Z7647,Z2840,Z2840⟩⟩,⟨⟨Z605,(R (R Z4248 u62 62) u126 126),Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5316 u22 22) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2249 43),Z6444,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨(R u87 Z981 87),(R Z4756 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1792 43),(R (R Z5652 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3716,Z331,Z331⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1987,(R (R Z5821 u62 62) u126 126),Z1987,Z1987⟩,⟨Z2681,(R Z7302 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z477,(R Z3980 u78 78),Z477,Z477⟩,⟨Z1341,(R Z5147 u78 78),Z1341,Z1341⟩,⟨Z2101,(R Z6172 u16 16),Z2101,Z2101⟩,Z2874⟩,⟨⟨(R u109 Z660 109),(R Z4312 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1525 30),(R Z5363 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2307 45),Z6524,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4507 u62 62) u126 126),Z811,Z811⟩,⟨(R u95 (R u87 Z1613 87) 95),(R Z5398 u84 84),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3553,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1008,(R Z4809 u22 22),Z1008,Z1008⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z6926 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨Z1243,Z5046,Z1243,Z1243⟩,⟨Z2049,(R Z5968 u16 16),Z2049,Z2049⟩,⟨Z2764,(R Z7377 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4116 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1390,(R Z5196 u84 84),Z1390,Z1390⟩,⟨(R u43 Z2212 43),(R Z6280 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,(R (R (R Z5479 u22 22) u62 62) u126 126),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6762,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨Z1127,(R (R Z4874 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1890,Z5753,Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z7158,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z393,Z3829,Z393,Z393⟩,⟨Z1290,(R (R Z5078 u78 78) u84 84),Z1290,Z1290⟩,⟨Z2065,(R Z6028 u64 64),Z2065,Z2065⟩,⟨Z2804,Z7451,Z2804,Z2804⟩⟩,⟨⟨Z573,(R (R (R Z4184 u62 62) u78 78) u126 126),Z573,Z573⟩,⟨(R u60 Z1428 60),(R (R Z5266 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2235 107),Z6384,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u84 84),(R (R Z4702 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1769,(R (R Z5606 u62 62) u126 126),Z1769,Z1769⟩,⟨Z2484,(R Z6805 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z296,Z3675,Z296,Z296⟩,⟨(R u87 Z1178 87),(R Z4912 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R u60 Z2645 60),Z7238,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1318 30),(R Z5126 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2088,(R Z6108 u16 16),Z2088,Z2088⟩,⟨Z2850,(R Z7677 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z613,(R Z4268 u84 84),Z613,Z613⟩,⟨(R u30 Z1472 30),(R Z5341 u84 84),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2269 107),Z6456,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z992,(R Z4763 u78 78),Z992,Z992⟩,⟨(R u107 Z1819 107),Z5663,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),Z6872,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z335,Z3722,Z335,Z335⟩,⟨Z1201,Z4981,Z1201,Z1201⟩,⟨Z1991,(R (R Z5837 u62 62) u126 126),Z1991,Z1991⟩,⟨(R u49 Z2700 49),(R Z7310 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,⟨Z1348,(R Z5157 u78 78),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6196,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2879⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z5368 u84 84),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u45 Z2311 45),Z6552,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z746 u16 16),Z4448,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1602 95),(R Z5377 u84 84),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2317 109),Z6640,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3506,Z164,Z164⟩,⟨Z997,(R (R Z4782 u62 62) u126 126),Z997,Z997⟩,⟨Z1840,(R (R Z5678 u62 62) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2515 113),(R Z6883 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3741,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5000 u62 62) u126 126),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2006,(R (R Z5852 u62 62) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7337 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,⟨(R Z1356 u94 94),(R Z5167 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2174,(R Z6236 u16 16),Z2174,Z2174⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z822,Z4532,Z822,Z822⟩,⟨(R u95 (R u87 Z1618 87) 95),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2356 109),Z6713,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3574,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4838,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1876,Z5721,Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R Z7021 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3797,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1266,(R Z5061 u78 78),Z1266,Z1266⟩,⟨Z2054,Z5988,Z2054,Z2054⟩,⟨(R Z2782 u126 126),(R (R Z7391 u16 16) u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4138 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1410,(R Z5202 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2218 43),Z6296,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z4584 u62 62) u126 126),Z898,Z898⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5497 u22 22) u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6777 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z3632,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1137,(R (R Z4887 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5760,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2591 49),(R Z7178 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z400,Z3847,Z400,Z400⟩,⟨Z1302,(R (R Z5083 u78 78) u84 84),Z1302,Z1302⟩,⟨Z2077,Z6052,Z2077,Z2077⟩,⟨(R u87 Z2820 87),Z7520,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z589,Z4220,Z589,Z589⟩,⟨Z1440,(R (R Z5296 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u107 Z2241 107),Z6404,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z944,(R (R Z4732 u62 62) u126 126),Z944,Z944⟩,⟨Z1778,(R (R Z5636 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z6828 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z302,Z3684,Z302,Z302⟩,⟨(R u95 (R u87 Z1185 87) 95),Z4931,(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1968,(R (R Z5800 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2660,Z7278,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u30 Z1324 30),(R Z5133 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2093,Z6132,Z2093,Z2093⟩,⟨(R Z2866 u64 64),Z7749,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4294 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u95 Z1504 95),(R Z5352 u84 84),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u107 Z2277 107),Z6480,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u95 Z753 95),Z4474,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z5384 u84 84),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3522,Z178,Z178⟩,⟨Z1001,(R Z4791 u84 84),Z1001,Z1001⟩,⟨Z1853,(R (R Z5691 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2521 113),(R Z6900 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u87 Z1229 87),Z5023,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2021,(R (R Z5862 u62 62) u126 126),Z2021,Z2021⟩,⟨Z2734,(R Z7351 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),Z4088,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,(R Z5178 u78 78),Z1362,Z1362⟩,⟨Z2178,(R Z6248 u16 16),Z2178,Z2178⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z826 u78 78),(R (R Z4545 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z5413 u62 62) u84 84) u126 126),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2382,Z6726,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3598,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1072 87),(R (R Z4857 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1882,(R (R Z5736 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z7036 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z3811,Z382,Z382⟩,⟨Z1278,(R Z5067 u78 78),Z1278,Z1278⟩,⟨Z2058,Z6006,Z2058,Z2058⟩,⟨Z2787,Z7406,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R Z4152 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,Z5241,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R Z6348 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u22 22),Z4608,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1742,Z5590,Z1742,Z1742⟩,⟨Z2475,Z6783,Z2475,Z2475⟩⟩,⟨⟨Z283,Z3652,Z283,Z283⟩,⟨Z1144,(R (R Z4903 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨Z1307,(R (R Z5094 u22 22) u78 78),Z1307,Z1307⟩,⟨Z2081,Z6064,Z2081,Z2081⟩,⟨(R u87 Z2832 87),Z7572,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z596,(R (R Z4245 u62 62) u126 126),Z596,Z596⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5305 u62 62) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2246 43),Z6428,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z962 u23 23),(R Z4751 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1782,Z5643,Z1782,Z1782⟩,⟨(R u49 Z2496 49),Z6843,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3710,Z328,Z328⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z4941 u84 84),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1982,(R (R Z5816 u62 62) u126 126),Z1982,Z1982⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7295 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨Z1335,(R Z5143 u78 78),Z1335,Z1335⟩,⟨Z2097,Z6156,Z2097,Z2097⟩,⟨Z2870,(R Z7832 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1517 u94 94),(R Z5358 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z6496,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,Z4494,Z808,Z808⟩,⟨(R u95 Z1610 95),(R Z5392 u84 84),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2327 109),Z6680,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3546,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1005,(R (R (R Z4797 u62 62) u84 84) u126 126),Z1005,Z1005⟩,⟨Z1862,Z5697,Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z6920 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨(R u87 Z1237 87),Z5042,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2046,Z5956,Z2046,Z2046⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7358 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4113 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u95 Z1387 95),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2204,(R Z6268 u16 16),Z2204,Z2204⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4554,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1661 95),(R (R (R Z5452 u22 22) u62 62) u126 126),(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z4868,Z1122,Z1122⟩,⟨Z1887,(R (R Z5745 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z390,Z3817,Z390,Z390⟩,⟨Z1284,(R (R Z5075 u78 78) u84 84),Z1284,Z1284⟩,⟨Z2062,Z6016,Z2062,Z2062⟩,⟨Z2793,Z7442,Z2793,Z2793⟩⟩,⟨⟨(R u107 Z558 107),(R Z4166 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1422 60),Z5252,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2229 107),Z6364,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨Z87,Z3434,Z87,Z87⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨Z1755,(R (R Z5596 u62 62) u126 126),Z1755,Z1755⟩,⟨Z2481,Z6796,Z2481,Z2481⟩⟩,⟨⟨Z292,Z3671,Z292,Z292⟩,⟨(R u87 Z1175 87),(R Z4909 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1956,(R (R Z5781 u62 62) u126 126),Z1956,Z1956⟩,⟨Z2626,Z7213,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1314 30),(R Z5117 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2085,Z6092,Z2085,Z2085⟩,⟨Z2841,(R Z7651 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z608,Z4252,Z608,Z608⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5317 u22 22) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6448 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R Z986 u84 84),(R Z4757 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1807,Z5658,Z1807,Z1807⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3718,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R Z4951 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1988,Z5823,Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z7305 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z3984,Z478,Z478⟩,⟨Z1342,(R Z5151 u78 78),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6180,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2875⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1531 30),(R Z5364 u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2308 45),Z6544,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,(R (R Z4508 u62 62) u126 126),Z812,Z812⟩,⟨(R u95 Z1614 95),(R Z5399 u84 84),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3555,Z194,Z194⟩,⟨Z1009,(R (R (R Z4811 u22 22) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1867,(R (R Z5703 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R Z6927 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3771,Z369,Z369⟩,⟨Z1247,(R (R Z5049 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2050,Z5972,Z2050,Z2050⟩,⟨Z2772,(R (R Z7382 u16 16) u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),Z4120,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u95 Z1391 95),(R Z5197 u84 84),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2213 43),(R Z6284 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1677 u94 94),(R Z5484 u22 22),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z249,Z3617,Z249,Z249⟩,⟨Z1128,Z4876,Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z5754,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),(R Z7162 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z394,Z3830,Z394,Z394⟩,⟨Z1293,(R (R Z5079 u78 78) u84 84),Z1293,Z1293⟩,⟨Z2067,Z6032,Z2067,Z2067⟩,⟨(R Z2809 u23 23),(R Z7488 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z579,(R Z4192 u84 84),Z579,Z579⟩,⟨(R u60 Z1429 60),(R (R Z5275 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2236 107),Z6388,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),(R (R Z4704 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1771,(R (R Z5615 u62 62) u126 126),Z1771,Z1771⟩,⟨Z2485,Z6812,Z2485,Z2485⟩⟩,⟨⟨(R Z297 u78 78),Z3679,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z4916 u78 78),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1963,Z5792,Z1963,Z1963⟩,⟨(R u60 Z2646 60),Z7246,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1319 30),(R Z5127 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2089,Z6116,Z2089,Z2089⟩,⟨Z2853,Z7680,Z2853,Z2853⟩⟩,⟨⟨Z614,(R Z4280 u84 84),Z614,Z614⟩,⟨(R u30 Z1473 30),(R Z5342 u84 84),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2270 107),Z6466,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨Z159,Z3496,Z159,Z159⟩,⟨Z993,(R (R (R Z4766 u62 62) u78 78) u126 126),Z993,Z993⟩,⟨(R u107 Z1827 107),Z5664,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),(R Z6873 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3724,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,Z4985,Z1218,Z1218⟩,⟨Z1992,Z5839,Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,⟨Z1349,(R Z5159 u78 78),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6208,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2880⟩,⟨⟨(R u30 Z691 30),Z4422,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u45 Z2312 45),Z6556,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3237 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3298,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4450,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R Z5378 u84 84),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 Z2319 109),Z6648,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z165,Z3517,Z165,Z165⟩,⟨Z998,(R Z4787 u84 84),Z998,Z998⟩,⟨Z1843,Z5681,Z1843,Z1843⟩,⟨(R u113 Z2516 113),(R Z6885 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3756,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5010 u62 62) u126 126),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2017,(R (R Z5855 u62 62) u126 126),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7338 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z500,(R Z4060 u84 84),Z500,Z500⟩,⟨(R Z1358 u94 94),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2175,(R Z6240 u16 16),Z2175,Z2175⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z823,Z4534,Z823,Z823⟩,⟨(R u95 Z1621 95),(R Z5408 u84 84),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2357 109),(R Z6715 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1067 u22 22),Z4839,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1877,(R (R Z5723 u62 62) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3799,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1267,(R Z5062 u78 78),Z1267,Z1267⟩,⟨Z2055,Z5990,Z2055,Z2055⟩,⟨Z2783,(R (R Z7396 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z542 107),(R Z4142 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,(R Z5203 u84 84),Z1413,Z1413⟩,⟨(R u43 Z2221 43),Z6304,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4588,Z899,Z899⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6778 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z272 u22 22),Z3635,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1140,(R (R Z4892 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z5761,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R Z7181 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z401,Z3848,Z401,Z401⟩,⟨Z1304,(R (R Z5084 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2078,Z6056,Z2078,Z2078⟩,⟨Z2821,Z7526,Z2821,Z2821⟩⟩,⟨⟨(R Z590 u16 16),Z4224,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,Z5299,Z1442,Z1442⟩,⟨(R u43 Z2243 43),Z6408,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z957 u23 23),(R Z4733 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1779,Z5638,Z1779,Z1779⟩,⟨(R u49 Z2493 49),Z6829,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z309,Z3688,Z309,Z309⟩,⟨(R u87 Z1186 87),(R (R Z4935 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1975,(R (R Z5805 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2666,Z7280,Z2666,Z2666⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨(R u30 Z1325 30),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2094,Z6144,Z2094,Z2094⟩,⟨Z2867,Z7761,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z628 45),(R Z4296 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u95 Z1505 95),(R Z5353 u84 84),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2298 45),Z6484,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3311 u124 124) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u95 Z758 95),Z4480,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 (R u87 Z1607 87) 95),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2324 109),Z6664,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3524,Z185,Z185⟩,⟨Z1002,(R Z4792 u84 84),Z1002,Z1002⟩,⟨Z1858,Z5693,Z1858,Z1858⟩,⟨Z2522,(R Z6901 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u87 Z1230 87),(R (R Z5027 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2022,(R (R Z5864 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2746,(R (R Z7352 u16 16) u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z507 u78 78),Z4092,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1383 u31 31),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2201,(R Z6252 u16 16),Z2201,Z2201⟩,Z2892⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨(R Z827 u78 78),(R (R Z4546 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 Z1656 95),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6730 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3601,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),Z4859,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,Z5738,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z7052 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3813,Z383,Z383⟩,⟨Z1279,(R Z5068 u78 78),Z1279,Z1279⟩,⟨Z2059,Z6007,Z2059,Z2059⟩,⟨Z2789,Z7424,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z551 107),(R Z4153 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,Z5243,Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6352,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,(R (R Z4616 u62 62) u126 126),Z907,Z907⟩,⟨Z1743,Z5592,Z1743,Z1743⟩,⟨Z2477,Z6787,Z2477,Z2477⟩⟩,⟨⟨Z285,Z3653,Z285,Z285⟩,⟨(R Z1145 u94 94),(R Z4904 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1950,(R (R Z5772 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z7191,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨(R u30 Z1308 30),(R (R Z5096 u22 22) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2082,Z6076,Z2082,Z2082⟩,⟨(R u87 Z2833 87),Z7641,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z602,(R (R Z4246 u62 62) u126 126),Z602,Z602⟩,⟨(R Z1462 u124 124),(R (R Z5308 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2247 43),Z6432,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z979 87),(R (R Z4752 u78 78) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1784,(R (R Z5645 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2499 49),Z6846,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3712,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1190 87),(R Z4942 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1985,Z5818,Z1985,Z1985⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7296 u16 16),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z474,(R (R Z3966 u62 62) u126 126),Z474,Z474⟩,⟨Z1336,(R Z5144 u78 78),Z1336,Z1336⟩,⟨Z2099,Z6160,Z2099,Z2099⟩,Z2871⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4307 u62 62) u84 84) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1520 30),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2302 45),Z6508,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R (R Z4505 u62 62) u126 126),Z809,Z809⟩,⟨(R u95 Z1611 95),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2328 109),Z6684,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3547,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1006,(R Z4798 u84 84),Z1006,Z1006⟩,⟨Z1863,Z5698,Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z6922 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨Z1241,Z5043,Z1241,Z1241⟩,⟨Z2047,Z5960,Z2047,Z2047⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7360 u16 16),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4114 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1388,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1388,Z1388⟩,⟨Z2205,(R Z6272 u16 16),Z2205,Z2205⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4558,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6754,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,Z4869,Z1124,Z1124⟩,⟨Z1888,(R (R Z5748 u62 62) u126 126),Z1888,Z1888⟩,⟨Z2574,Z7108,Z2574,Z2574⟩⟩,⟨⟨Z391,Z3818,Z391,Z391⟩,⟨Z1286,(R (R Z5076 u78 78) u84 84),Z1286,Z1286⟩,⟨Z2063,Z6020,Z2063,Z2063⟩,⟨Z2795,(R Z7443 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z559,(R Z4168 u78 78),Z559,Z559⟩,⟨(R u60 Z1423 60),(R (R Z5256 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2230 107),Z6376,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨⟨Z88,Z3436,Z88,Z88⟩,⟨Z928,(R (R Z4668 u62 62) u126 126),Z928,Z928⟩,⟨Z1756,Z5597,Z1756,Z1756⟩,⟨Z2482,Z6800,Z2482,Z2482⟩⟩,⟨⟨(R Z294 u78 78),Z3672,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z4910 u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1959,(R (R Z5784 u62 62) u126 126),Z1959,Z1959⟩,⟨Z2628,Z7236,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,(R Z5118 u78 78),Z1316,Z1316⟩,⟨Z2086,Z6096,Z2086,Z2086⟩,⟨Z2844,Z7667,Z2844,Z2844⟩⟩,⟨⟨Z611,(R Z4262 u84 84),Z611,Z611⟩,⟨Z1466,(R (R Z5319 u22 22) u84 84),Z1466,Z1466⟩,⟨(R u43 Z2251 43),Z6452,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z146,Z3491,Z146,Z146⟩,⟨Z990,(R Z4758 u78 78),Z990,Z990⟩,⟨(R u107 Z1815 107),(R (R Z5661 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),Z6870,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z333,Z3719,Z333,Z333⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R Z4964 u22 22) u62 62) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1989,(R (R Z5826 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,⟨Z1343,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6184,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2877⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5365 u84 84),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u45 Z2309 45),Z6546,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,Z4512,Z813,Z813⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u45 Z2334 45),(R Z6700 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3557,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z4826,Z1042,Z1042⟩,⟨Z1869,(R (R Z5707 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3773,Z372,Z372⟩,⟨(R Z1253 u84 84),(R (R Z5052 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2051,Z5976,Z2051,Z2051⟩,⟨Z2773,(R Z7383 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z525 43),(R Z4122 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u95 Z1397 95),(R Z5198 u84 84),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2214 43),(R Z6288 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4581 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1678,(R (R (R Z5486 u22 22) u62 62) u126 126),Z1678,Z1678⟩,⟨Z2435,(R Z6769 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z258,Z3618,Z258,Z258⟩,⟨Z1131,Z4879,Z1131,Z1131⟩,⟨(R u45 Z1899 45),Z5755,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R Z7173 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z396,Z3842,Z396,Z396⟩,⟨Z1296,(R (R Z5080 u78 78) u84 84),Z1296,Z1296⟩,⟨Z2068,Z6036,Z2068,Z2068⟩,⟨(R Z2811 u23 23),Z7502,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z586 u16 16),Z4202,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5283 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2237 107),Z6392,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),(R (R Z4713 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1772,Z5619,Z1772,Z1772⟩,⟨Z2486,Z6819,Z2486,Z2486⟩⟩,⟨⟨(R Z298 u78 78),Z3680,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1964,(R (R Z5794 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2647,Z7255,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1320 30),(R Z5128 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2090,Z6120,Z2090,Z2090⟩,⟨Z2856,(R Z7681 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z615,(R Z4282 u84 84),Z615,Z615⟩,⟨(R u30 Z1474 30),(R Z5347 u84 84),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2272 107),Z6468,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z994,(R Z4767 u78 78),Z994,Z994⟩,⟨(R u107 Z1828 107),Z5665,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z341,Z3733,Z341,Z341⟩,⟨Z1219,(R (R Z4989 u62 62) u126 126),Z1219,Z1219⟩,⟨Z1993,(R (R Z5841 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z7322 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z488,(R (R Z4041 u62 62) u126 126),Z488,Z488⟩,⟨Z1353,(R Z5161 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6216,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2881⟩,⟨⟨(R Z693 u16 16),Z4430,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u95 Z1599 95),(R Z5373 u84 84),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u95 Z3244 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3299,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4464 u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1604 95),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2320 109),(R Z6652 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z172,Z3519,Z172,Z172⟩,⟨Z999,(R Z4788 u84 84),Z999,Z999⟩,⟨Z1847,Z5682,Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6889,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z348,Z3758,Z348,Z348⟩,⟨(R (R Z1224 u22 22) u23 23),Z5015,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2018,(R (R Z5858 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,⟨(R Z1359 u94 94),(R Z5171 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2176,(R Z6244 u16 16),Z2176,Z2176⟩,Z2889⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z824 u78 78),Z4536,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1625,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z6719,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1070 87),(R (R Z4847 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1878,Z5727,Z1878,Z1878⟩,⟨(R u113 Z2552 113),(R Z7026 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3800,Z380,Z380⟩,⟨Z1275,(R Z5064 u78 78),Z1275,Z1275⟩,⟨Z2056,Z5992,Z2056,Z2056⟩,⟨(R Z2784 u126 126),Z7399,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4144 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1416,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2222 43),Z6312,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z2960 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z904 u22 22),Z4592,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5504 u22 22) u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z276,Z3639,Z276,Z276⟩,⟨(R Z1142 u94 94),(R (R Z4896 u62 62) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1931 109),(R (R Z5766 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z7185 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z3849,Z402,Z402⟩,⟨Z1305,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1305,Z1305⟩,⟨Z2079,Z6060,Z2079,Z2079⟩,⟨(R u87 Z2822 87),(R Z7530 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4232,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R (R Z5301 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2244 43),Z6412,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z958 u23 23),Z4739,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1780,(R (R Z5641 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2494 49),Z6833,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z315,Z3707,Z315,Z315⟩,⟨(R u87 Z1187 87),(R Z4939 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1976,(R (R Z5809 u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2675 u124 124),Z7285,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨(R u30 Z1326 30),(R Z5137 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨Z2868,(R Z7765 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z633 45),(R Z4298 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u95 Z1506 95),(R Z5355 u84 84),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2299 45),Z6488,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3312 u124 124) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 Z764 95),Z4484,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1608 95),(R Z5390 u84 84),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2325 109),(R Z6672 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3525,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1003,(R Z4794 u84 84),Z1003,Z1003⟩,⟨Z1859,Z5694,Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R Z6917 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u87 Z1231 87),(R (R Z5034 u62 62) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2043,(R (R Z5868 u62 62) u126 126),Z2043,Z2043⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7356 u16 16),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R Z508 u78 78),Z4096,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1384,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1384,Z1384⟩,⟨Z2202,(R Z6254 u16 16),Z2202,Z2202⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z828,(R (R Z4547 u62 62) u126 126),Z828,Z828⟩,⟨(R u95 Z1657 95),(R Z5435 u22 22),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3602,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R (R Z4866 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(R (R Z5741 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z7056 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z384,Z3814,Z384,Z384⟩,⟨Z1281,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1281,Z1281⟩,⟨Z2060,Z6008,Z2060,Z2060⟩,⟨Z2790,Z7429,Z2790,Z2790⟩⟩,⟨⟨(R u107 Z554 107),(R Z4156 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1420 60),(R (R Z5245 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2227 107),Z6356,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u22 22),Z4620,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1744,Z5593,Z1744,Z1744⟩,⟨Z2479,Z6788,Z2479,Z2479⟩⟩,⟨⟨Z286,Z3654,Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z4905 u78 78) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1953,(R (R Z5777 u62 62) u126 126),Z1953,Z1953⟩,⟨(R u113 Z2616 113),Z7192,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R u30 Z1312 30),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2834,Z7646,Z2834,Z2834⟩⟩,⟨⟨Z603,(R (R Z4247 u62 62) u126 126),Z603,Z603⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5312 u62 62) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6440,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z980 87),(R Z4755 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1789 43),(R (R Z5648 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),(R Z6847 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z330,Z3715,Z330,Z330⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z4943 u84 84),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1986,Z5819,Z1986,Z1986⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7297 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z475,Z3976,Z475,Z475⟩,⟨Z1337,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1337,Z1337⟩,⟨Z2100,(R Z6168 u64 64),Z2100,Z2100⟩,Z2873⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1522 30),(R Z5362 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u124 124) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R (R Z4506 u62 62) u126 126),Z810,Z810⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z5396 u84 84),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u45 Z2330 45),(R Z6688 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3548,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1007,(R Z4805 u22 22),Z1007,Z1007⟩,⟨Z1864,(R (R Z5700 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R Z6925 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨Z1242,(R (R Z5045 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2048,Z5964,Z2048,Z2048⟩,⟨Z2763,(R (R Z7361 u16 16) u64 64),Z2763,Z2763⟩⟩,⟨⟨Z512,(R (R Z4115 u62 62) u126 126),Z512,Z512⟩,⟨Z1389,(R Z5195 u84 84),Z1389,Z1389⟩,⟨Z2206,(R Z6276 u16 16),Z2206,Z2206⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4562,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6758,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z244,Z3615,Z244,Z244⟩,⟨Z1125,Z4872,Z1125,Z1125⟩,⟨Z1889,(R (R Z5752 u62 62) u126 126),Z1889,Z1889⟩,⟨Z2575,Z7112,Z2575,Z2575⟩⟩,⟨⟨Z392,Z3823,Z392,Z392⟩,⟨Z1287,(R (R Z5077 u78 78) u84 84),Z1287,Z1287⟩,⟨Z2064,Z6024,Z2064,Z2064⟩,⟨Z2801,Z7448,Z2801,Z2801⟩⟩,⟨⟨Z565,(R (R (R Z4182 u62 62) u78 78) u126 126),Z565,Z565⟩,⟨(R u60 Z1426 60),Z5262,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2232 107),Z6380,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R (R Z4688 u62 62) u126 126),Z929,Z929⟩,⟨Z1768,Z5603,Z1768,Z1768⟩,⟨Z2483,Z6801,Z2483,Z2483⟩⟩,⟨⟨(R Z295 u78 78),Z3674,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1177 87),(R Z4911 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1961,(R (R Z5788 u62 62) u126 126),Z1961,Z1961⟩,⟨(R u60 Z2642 60),(R Z7237 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1317,Z1317⟩,⟨Z2087,(R Z6100 u64 64),Z2087,Z2087⟩,⟨Z2847,Z7673,Z2847,Z2847⟩⟩,⟨⟨Z612,(R Z4266 u84 84),Z612,Z612⟩,⟨(R u30 Z1471 30),(R (R (R (R Z5325 u22 22) u62 62) u84 84) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6454,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨Z152,Z3493,Z152,Z152⟩,⟨Z991,(R Z4759 u78 78),Z991,Z991⟩,⟨(R u107 Z1818 107),Z5662,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),Z6871,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3721,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1197 87),Z4979,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1990,(R (R Z5833 u62 62) u126 126),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z7308 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z483,Z4016,Z483,Z483⟩,⟨Z1347,(R Z5156 u78 78),Z1347,Z1347⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6188,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2878⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4363 u22 22) u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5366 u84 84),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u45 Z2310 45),Z6548,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z820,Z4516,Z820,Z820⟩,⟨(R u95 (R u87 Z1616 87) 95),(R Z5402 u84 84),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u45 Z2336 45),(R Z6708 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3559,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4830,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1873,Z5708,Z1873,Z1873⟩,⟨(R u49 Z2532 49),Z6976,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R (R Z5056 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2052,Z5980,Z2052,Z2052⟩,⟨Z2776,(R (R Z7387 u16 16) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z530 43),(R Z4124 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u95 Z1398 95),(R Z5200 u84 84),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u43 Z2216 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4582 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5487 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6772 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3619,Z262,Z262⟩,⟨Z1133,(R (R Z4881 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z5756,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2587 49),(R Z7174 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z397,Z3843,Z397,Z397⟩,⟨Z1299,(R (R Z5081 u78 78) u84 84),Z1299,Z1299⟩,⟨Z2069,(R Z6040 u16 16),Z2069,Z2069⟩,⟨(R u87 Z2817 87),Z7507,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4214,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1432 60),Z5287,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2238 107),Z6396,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),(R (R Z4715 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1774,(R (R Z5623 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6823,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3682,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u95 (R u87 Z1183 87) 95),(R Z4920 u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨(R u60 Z2648 60),Z7272,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1321,(R Z5130 u78 78),Z1321,Z1321⟩,⟨Z2091,Z6124,Z2091,Z2091⟩,⟨Z2859,(R Z7732 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z616,(R Z4286 u84 84),Z616,Z616⟩,⟨(R u30 Z1475 30),(R Z5348 u84 84),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2273 107),Z6472,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3105⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z995,(R Z4768 u84 84),Z995,Z995⟩,⟨Z1833,(R (R Z5670 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6879,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3735,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1220,Z4992,Z1220,Z1220⟩,⟨Z1994,Z5843,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4044 u62 62) u126 126),Z489,Z489⟩,⟨(R Z1354 u94 94),(R (R (R Z5163 u62 62) u78 78) u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6220,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2883⟩,⟨⟨Z724,Z4438,Z724,Z724⟩,⟨(R u95 (R u87 Z1600 87) 95),(R Z5374 u84 84),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u95 Z3246 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30795 ok30795)
