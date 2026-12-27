import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37285 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 8707664933691781955620) (lf 155653)) (node (lf 129204361715851) (lf 900812289282998300) (lf 129204361715851) (lf 129204361715851)) (node (lf 614467) (lf 9371900851529957670964) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1152998479547695112) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3440927) (lf 1071950177184907306) (lf 10403045515)) (node (lf 4362477615) (lf 927851479636181020) (lf 4362477615) (lf 4362477615)) (node (lf 44535388921925) (lf 918844281589432392) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 6936642381429482881036) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 3359067) (lf 1062953972912341040) (lf 46732801187861)) (node (lf 134702322458773) (lf 86867861520414) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 950362884998135822) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 1153024868095590412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 112163272884252) (lf 7231979464182001549372) (lf 352291)) (node (lf 68723839311901) (lf 9150395804158429397038) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711885013) (lf 130856044576816) (lf 16711885013) (lf 16711885013)) (node (lf 9298262528114529304756) (lf 6936741465019331723284) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 8707718976887310499876) (lf 4630585349)) (node (lf 4094042149) (lf 95663954444316) (lf 4094042149) (lf 4094042149)) (node (lf 7822338331541218279556) (lf 900819987475267638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 747672308692598792) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3506485) (lf 8560136020396645777450) (lf 1171471)) (node (lf 62126769446953) (lf 1117005965339246620) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510062301325) (lf 1080977167783559246) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091627) (lf 6272640659568023879692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1499287) (lf 3457383) (lf 140753058463792) (lf 1499287)) (node (lf 93696104730989123407855654) (lf 9371873817837565493278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 122606552743972) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 666610813397794830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811084653856798556166) (lf 878301994572759086) (lf 8781713131959281877052) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 900815589428756526) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 127558314950712) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 9002812830075578630164) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006706695) (lf 141304358969585) (lf 91263223595046) (lf 1006706695)) (node (lf 26941189349391) (lf 1144013269854748700) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120437257) (lf 927851479636181050) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 1062924286098276360) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 9003056036550084984874) (lf 7600842271574514024582)) (node (lf 33538930286643) (lf 1144050653250650140) (lf 33538930286643) (lf 33538930286643)) (node (lf 43435743043599) (lf 1144050653250650208) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856897103) (lf 9002776796880513089548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3959660571) (lf 3375481) (lf 1153024870645727282) (lf 3959660571)) (node (lf 66524279136297) (lf 7379508369780556333096) (lf 66524279136297) (lf 66524279136297)) (node (lf 9002984002601856041108) (lf 140751649669156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 882783596853985294) (lf 16846315699) (lf 16846315699))) (node (node (lf 26940786663461) (lf 1080976073842098252) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691372703) (lf 819754092120686644) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 140750105501756) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 6272640672762163413028) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4899282953) (lf 3326211) (lf 8781496947082539794470) (lf 4899282953)) (node (lf 91277957943850287122137102) (lf 116553870163996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560226109437932765320) (lf 7600977398250670227520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 8781587002582412951560) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219405) (lf 3457357) (lf 114354578456624) (lf 5436219405)) (node (lf 33538661720085) (lf 9150395795362336374814) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 9002812825677532119052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 999903581552459926) (lf 3359103) (lf 140750105313336) (lf 999903581552459926)) (node (lf 94905178124557991190806554) (lf 7527172394363048755240) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 1071979318270083114) (lf 2023635) (lf 2023635)) (node (lf 139104664576181) (lf 1153024868229808142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31339370061833) (lf 86865311154204) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356228145) (lf 900818887963639860) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 9002776810074652622884) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 139104127525053) (lf 855774093315080228) (lf 1138821)) (node (lf 15704875146) (lf 1080956277062172700) (lf 15704875146) (lf 15704875146)) (node (lf 1613893) (lf 1144013269855109172) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1152999579059339272) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3162407) (lf 6936777505910978658346) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 1117002666804314140) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947140) (lf 1080973869248675912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1153002877862707212) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 3318163) (lf 936856480001851440) (lf 14295408787)) (node (lf 1098977826827436180) (lf 7527136360068471586846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7583965257) (lf 1062972117136277518) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 8707745985290935238668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88255274414891845003001860) (lf 131954482479132) (lf 9002866895261339729980) (lf 88255274414891845003001860)) (node (lf 8389107741) (lf 9150404811357684154414) (lf 8389107741) (lf 8389107741)) (node (lf 2040025) (lf 116010422566962) (lf 2040025) (lf 2040025)) (node (lf 8523817079) (lf 801722100888240148) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 7315365937) (lf 1144009971319816220) (lf 7315365937) (lf 7315365937)) (node (lf 1630279) (lf 954863183003811894) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 765686706665242632) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3424567) (lf 1153024870108856362) (lf 43433863667727)) (node (lf 32439284441139) (lf 1080980466318344220) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 1080980466318442580) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 8781397853597086302220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282224791) (lf 3342697) (lf 140753461166128) (lf 12282224791)) (node (lf 105015642841255) (lf 1134993975838244894) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 122606552809508) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 6936723447322287325198) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 127005338443943) (lf 107214061436974) (lf 1153052359107919932) (lf 127005338443943)) (node (lf 69823350956063) (lf 927837187193028654) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 134155384815672) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 1098959680723943444) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208302727) (lf 141304224751809) (lf 1044926379994775590) (lf 11208302727)) (node (lf 61026184060967) (lf 918834384642424860) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135164195684672269221896) (lf 112156629106746) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 846751500763332616) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5435940877) (lf 3195205) (lf 1153055656434892842) (lf 5435940877)) (node (lf 33538661834789) (lf 8855193846986918133790) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465358) (lf 116007603994632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 846753699786522636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 86871821664394) (lf 3473785) (lf 8781695112063214223410) (lf 86871821664394)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 974937) (lf 116009617260582) (lf 974937) (lf 974937)) (node (lf 68727597867093) (lf 140747018207246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31339370061863) (lf 116561319559252) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117023) (lf 864790088797077556) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369885) (lf 1062953972912513086) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 7674593222366639472676) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110512261111943) (lf 3293449) (lf 8707908129171172032550) (lf 110512261111943)) (node (lf 105015105904783) (lf 138546787074076) (lf 105015105904783) (lf 105015105904783)) (node (lf 1663051) (lf 9298086860234290741312) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 6124958620587021942796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 663601) (lf 3440975) (lf 134148203675696) (lf 663601)) (node (lf 93091568025198314593337364) (lf 7084369466302363254814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 122604942196748) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407143362735) (lf 882782497342423052) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 253981) (lf 3473791) (lf 140750239547448) (lf 253981)) (node (lf 68723839311931) (lf 918826689403387944) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023623) (lf 14965735472) (lf 2023623) (lf 2023623)) (node (lf 139104933028021) (lf 1153052356020912142) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 89464347826477860678582280) (lf 927828389891653660) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4362575921) (lf 7600977391653600460852) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 1099008065611399276) (lf 1990885) (lf 1990885)) (node (lf 14020088509751603462204) (lf 846766893926055972) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 1098968476816965668) (lf 1204359)) (node (lf 3288686605) (lf 810743593928343580) (lf 3288686605) (lf 3288686605)) (node (lf 97926681115943859833552900) (lf 100062001053750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 738665108900970504) (lf 16443613413) (lf 16443613413))) (node (node (lf 630797) (lf 3326247) (lf 846770192461004842) (lf 630797)) (node (lf 7583703087) (lf 112156629106716) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323595) (lf 9298276015816687157320) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 738667308461096972) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087049461892) (lf 3473761) (lf 1044949469739221040) (lf 954862087049461892)) (node (lf 34638441930803) (lf 9150449838557864919070) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 116008409235476) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 1153035863212032012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 125356406538405) (lf 878301993499017246) (lf 1153029269363392572) (lf 125356406538405)) (node (lf 16913006781) (lf 1116988373153038382) (lf 16913006781) (lf 16913006781)) (node (lf 1007691) (lf 1062965522482430002) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 1044916484390125588) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11074084997) (lf 9445881521099734106334) (lf 1153052357497307172) (lf 11074084997)) (node (lf 7315169293) (lf 900818886352863260) (lf 7315169293) (lf 7315169293)) (node (lf 15503794375) (lf 1144014369366736950) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 8707628889501600137224) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 3277113) (lf 8781505956480817807402) (lf 96217938911367)) (node (lf 133602945179827) (lf 131948912312348) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707800064226900869260) (lf 9150666041026793046100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399416036) (lf 765688906225369100) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10067542152) (lf 3375473) (lf 936846584397103154) (lf 10067542152)) (node (lf 1107989974220161174) (lf 9372062969021915398174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726246480931749908) (lf 950367284521107492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837136) (lf 765690005200125966) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 100617059360903) (lf 107214598307894) (lf 1153049061109858372) (lf 100617059360903)) (node (lf 34638576082975) (lf 1080959575597514798) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 1004417078730031164) (lf 2056347) (lf 2056347)) (node (lf 141303956300021) (lf 1153024868632461332) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13355835527) (lf 1157564759124410560) (lf 6936777503711955402790) (lf 13355835527)) (node (lf 61026049810471) (lf 1080963973643681820) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 131948912312378) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7674692286165279014920) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 401423) (lf 3408201) (lf 936846584397054000) (lf 401423)) (node (lf 64324987412517) (lf 783713203023888414) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858267791) (lf 1044951121154342920) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 1044912086343614476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537050976269) (lf 3219847) (lf 1153051258925187122) (lf 33537050976269)) (node (lf 11511308769138242388008) (lf 9371765736944066543656) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 1098956382189060110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 57728185999399) (lf 139651063988320) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551768223) (lf 98962489425972) (lf 140200551768223) (lf 140200551768223)) (node (lf 138553297895628) (lf 1062965523690389572) (lf 138553297895628) (lf 138553297895628)) (node (lf 16980599027) (lf 6567806592340562624548) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13490266249) (lf 3293461) (lf 801734195516145706) (lf 13490266249)) (node (lf 131403384938639) (lf 927847081589604380) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302214667) (lf 9298113881832055013440) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063144) (lf 8707502790911056789516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403094675) (lf 3424597) (lf 936852081955274800) (lf 10403094675)) (node (lf 103915996995733) (lf 819742000042917918) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465225) (lf 1044951121422778380) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 140746884055052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 794655) (lf 107212987154460) (lf 1098992666072973368) (lf 794655)) (node (lf 4094124061) (lf 9150539916047970631720) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 122608297689136) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 738671706507608084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 128104447385737) (lf 1116979577059786780) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953567420) (lf 9298077846437966217268) (lf 12953567420) (lf 12953567420)) (node (lf 1892547) (lf 6051162634893771505672) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 1044925280483147812) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 8707709969688055742500) (lf 1597587)) (node (lf 7315218469) (lf 900815587817930780) (lf 7315218469) (lf 7315218469)) (node (lf 125908377247941) (lf 864791190456238134) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 112159649513604) (lf 3457327) (lf 140748897321002) (lf 112159649513604)) (node (lf 532529) (lf 1144026463994478620) (lf 532529) (lf 532529)) (node (lf 121510062301381) (lf 1117004865827766348) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 8560027917512914272268) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691175943) (lf 3195235) (lf 140751447654448) (lf 3691175943)) (node (lf 34638441930775) (lf 9150485867354883948574) (lf 34638441930775) (lf 34638441930775)) (node (lf 131955422773448) (lf 1098994317488193556) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107241) (lf 9003074034455920082956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368103) (lf 107212987695134) (lf 1153035866433257532) (lf 1368103)) (node (lf 35738356244535) (lf 864786792409727022) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 116011093688376) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 140747420860436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 6936741474914936373286) (lf 13221601413)) (node (lf 11068532865974057336844) (lf 98962489376796) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15503777927) (lf 1080969471201902650) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 855758700152225800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3473723) (lf 8707800044979138199594) (lf 927828394254614662)) (node (lf 1089971177462849682) (lf 1117024657037197340) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1695823) (lf 1117024657037197408) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 7674611223571009454092) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14496743560) (lf 3482023) (lf 7010609522600271380530) (lf 14496743560)) (node (lf 31339772813353) (lf 7600842277067709333544) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 1062972118612672548) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 8707628892800135020558) (lf 16577896691) (lf 16577896691))) (node (node (lf 1035923583082487942) (lf 105559559266368) (lf 1153051260938453072) (lf 1035923583082487942)) (node (lf 69823216672815) (lf 9298239972726016966702) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 1062972120223285308) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283609) (lf 8781713109969049321492) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1062940778772758566) (lf 1122313)) (node (lf 61026049777679) (lf 105557411708956) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 7527172407557188288576) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 7674728314962298044424) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288440841) (lf 3244363) (lf 1098976173398310960) (lf 3288440841)) (node (lf 64325524332597) (lf 7379508364282998194206) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092566125297862) (lf 950349690724188172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058031) (lf 140746883989516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 105014032031895) (lf 3441021) (lf 936852081955274808) (lf 105014032031895)) (node (lf 94905178124558541550665770) (lf 7379562412976084877352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777863) (lf 116009885630506) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 8560136005003482988558) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57727649128485) (lf 756691601501437980) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019871287591070) (lf 9298023803242437673012) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778271) (lf 1062965524495695952) (lf 778271) (lf 778271)) (node (lf 1144052860663513322) (lf 7674611236765148987428) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 9597722763) (lf 3473693) (lf 882798990016774186) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1116998268757737500) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980235) (lf 1144019866924875840) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 6272559594774731063308) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 1098981670956531760) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 900806791725006878) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 950349690858405902) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8560136003903971360780) (lf 1974385) (lf 1974385))) (node (node (lf 6510092317) (lf 107214597963804) (lf 1071986461069115448) (lf 6510092317)) (node (lf 35738221977629) (lf 7379508373079091216430) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510288969) (lf 127557509644336) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513108) (lf 1153011674492731412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 127554691580040) (lf 810740295393411100) (lf 127554691580040) (lf 127554691580040)) (node (lf 17181450430) (lf 8855364995867386429492) (lf 17181450430) (lf 17181450430)) (node (lf 1089999768121016514) (lf 6936606350433440595976) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304224719069) (lf 140748494602276) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 155655) (lf 139104664527069) (lf 9002812838871671652388) (lf 155655)) (node (lf 11678343306) (lf 918826688060915740) (lf 11678343306) (lf 11678343306)) (node (lf 1614019) (lf 1080962874132398132) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 639585917098639368) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3490079) (lf 1098971775351783466) (lf 11476787339)) (node (lf 401455) (lf 954873077803057180) (lf 401455) (lf 401455)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3391835) (lf 1071961172301299760) (lf 10182981059645083369476)) (node (lf 846776247694688404) (lf 1080950779504181278) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7583965261) (lf 950363984509779982) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 8707718963693170966540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 417827) (lf 113262784528412) (lf 7674701321951836094524) (lf 417827)) (node (lf 4094074909) (lf 9297969756748374245422) (lf 4094074909) (lf 4094074909)) (node (lf 1777877) (lf 130856849883184) (lf 1777877) (lf 1777877)) (node (lf 9298276040562678857908) (lf 8707628896098669903892) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 3288637453) (lf 1080959575597105180) (lf 3288637453) (lf 3288637453)) (node (lf 8412634141899923931268) (lf 918834385984782390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 6936723444023752441864) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 3522869) (lf 8707709972986590625834) (lf 3154370575)) (node (lf 7583703081) (lf 1135020364117164060) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323533) (lf 1117005965339394126) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 747674507178983436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546515) (lf 3178857) (lf 1071986461069115440) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 954849988864278558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 950357388916310052) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 6936642382528994508814) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88859811120682653817520134) (lf 107214061125678) (lf 9003074060844199149628) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 9150485876150976970798) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 129756532932664) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1153019371074240532) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 141304358969537) (lf 846767993437683750) (lf 2617319431)) (node (lf 61026184060971) (lf 100059450884124) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 109957605818426) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 140746615554056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739465) (lf 3440961) (lf 1153049059365027882) (lf 1006739465)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197556239) (lf 1144052852273938528) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1153014972490792972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 3408249) (lf 8707718984583891894322) (lf 3959676955)) (node (lf 35737953542185) (lf 810740298346299432) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 116009617195046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 936826793187737614) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174565) (lf 1117004870861127756) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117047) (lf 7084369478396991160372) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 140751649865788) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315186392) (lf 747687701318516772) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9002857875967457067046) (lf 9740205152082650513412)) (node (lf 105015105904807) (lf 6442926108) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262138234951729288) (lf 918839883542921280) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 9002947931467330224136) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 401417) (lf 3490125) (lf 127550328602672) (lf 401417)) (node (lf 64325524299813) (lf 9297969747952281223198) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 116007872364556) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1153019370537369612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459918) (lf 3383707) (lf 936853181466918968) (lf 999903581552459918)) (node (lf 1548349) (lf 900812290893873192) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 116010422517808) (lf 1728663) (lf 1728663)) (node (lf 134706483601589) (lf 8781587005880947834894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 57728186064937) (lf 864777994168942620) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362592313) (lf 8855337974269622157364) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 140753059340392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 1153014974101405732) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131228) (lf 936838887815708708) (lf 1204357)) (node (lf 128654538793098) (lf 1116985074618007580) (lf 128654538793098) (lf 128654538793098)) (node (lf 46734412161093) (lf 9150666023434607001652) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7674512142180183867400) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3211559) (lf 8707664936990316838954) (lf 1155085)) (node (lf 62125695688745) (lf 1135017065582231580) (lf 62125695688745) (lf 62125695688745)) (node (lf 100344237589254090412032012) (lf 1117002666804510792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 6272631652368769122316) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147925125) (lf 3375457) (lf 1044942872669356080) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 7822284265248361283614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7584096337) (lf 140751649488910) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 1153029266142167052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99517145063557) (lf 136352529055772) (lf 1153025970828460092) (lf 99517145063557)) (node (lf 139101174472885) (lf 9297978763947629002798) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 122607492333618) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 81367618945044) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 8781713118765142343716) (lf 4630814725)) (node (lf 7315267597) (lf 819754091852234780) (lf 7315267597) (lf 7315267597)) (node (lf 5302198343) (lf 1080963973644025910) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 7010528434717234380808) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3506487) (lf 7231979454286396899370) (lf 96217938911371)) (node (lf 63225878470707) (lf 1117009263874179100) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306960629901) (lf 1117009263874277460) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1153012773467504652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 3162479) (lf 140753863868464) (lf 12282159239)) (node (lf 135802505322675) (lf 1144001175227203614) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 950362886474530852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 8707610878401625505806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100616656707719) (lf 1144021519413788718) (lf 1153055657642852412) (lf 100616656707719)) (node (lf 34638576148527) (lf 8855364992568851546158) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 950363987596787772) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 140747420925972) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13355786375) (lf 141304224686273) (lf 1062940778772693030) (lf 13355786375)) (node (lf 61026184060943) (lf 927841584031383580) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877768) (lf 113256140750906) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 936823494652919816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122889) (lf 3260741) (lf 97860293378096) (lf 122889)) (node (lf 33538661834773) (lf 6641611579735509680158) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929432590) (lf 950362884595482632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 855760899175481356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1946329101) (lf 3506553) (lf 1153049059901898802) (lf 1946329101)) (node (lf 11511056563710617616424) (lf 7600878305864728363048) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 729111) (lf 122606687027238) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 6936777490517815869454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26940786663433) (lf 131954482479200) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015642808479) (lf 900818886352912436) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 1062965523287736382) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 8560036937906308562980) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11342520453) (lf 3457297) (lf 1153049059096592422) (lf 11342520453)) (node (lf 131404458746027) (lf 139646432919580) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302231115) (lf 9371873836529263165504) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 639588116121894924) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035389090457404407816) (lf 3457359) (lf 17180327984) (lf 10035389090457404407816)) (node (lf 93091568025196665124454420) (lf 7379517371482252951582) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436465229) (lf 950362884863918092) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 936825693676175372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4362330141) (lf 3506559) (lf 140750642249784) (lf 4362330141)) (node (lf 4094124085) (lf 9371873823335123632168) (lf 4094124085) (lf 4094124085)) (node (lf 1630359) (lf 116011093688368) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 6272631656766815633428) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 92919941079177) (lf 954849988058529820) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362543153) (lf 7822338320538517733428) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 140753864646772) (lf 1876163) (lf 1876163)) (node (lf 141304224768245) (lf 855774093315014692) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1597575) (lf 9335178535360133824700) (lf 140748494667812) (lf 1597575)) (node (lf 7315267627) (lf 819750793317302300) (lf 7315267627) (lf 7315267627)) (node (lf 117111747322053) (lf 1135007169977466934) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 6936714436824497684488) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167620109) (lf 3457321) (lf 855777391849963562) (lf 5167620109)) (node (lf 4362477609) (lf 1080976068271767580) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 6936714439023520940044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3490145) (lf 1062963868517138480) (lf 1237015)) (node (lf 31339772796967) (lf 9298023791147809767454) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 116008409301012) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 8707908114877520871436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 125355601207428) (lf 107212987383838) (lf 8560226102284798001212) (lf 125355601207428)) (node (lf 16912982196) (lf 1135002771930955822) (lf 16912982196) (lf 16912982196)) (node (lf 614427) (lf 1062972119552196658) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 1062930883168043028) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 1153055656032239652) (lf 13221568645)) (node (lf 7315365901) (lf 918833285130780700) (lf 7315365901) (lf 7315365901)) (node (lf 13490512007) (lf 9298276005921082507318) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1153014972222357512) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 3359035) (lf 1153025969620500522) (lf 113810124955783)) (node (lf 133602810945683) (lf 136347495694364) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898132620) (lf 9298239993616737894484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 6936741460621285212172) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118757323341960) (lf 3408241) (lf 1062947375842525234) (lf 118757323341960)) (node (lf 1107986125593821334) (lf 6715398561528040243240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771141) (lf 950373881590972452) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731804368) (lf 6936741461720796839950) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 127005875364007) (lf 107215269134394) (lf 8707908152260916215888) (lf 127005875364007)) (node (lf 69823216705583) (lf 1116988373153349678) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 1044951124644003900) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 8707908119275567382548) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 1157564759124345024) (lf 846767993437749286) (lf 11208417415)) (node (lf 34637770743823) (lf 1116992771199516700) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035269) (lf 136347495694394) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 8560136001704948105224) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 663567) (lf 3424585) (lf 1044932977064558640) (lf 663567)) (node (lf 64324987412501) (lf 8855220868584682405918) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 1062965519663857672) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090799) (lf 1062926485121531916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85837127663780156267462668) (lf 3375485) (lf 1153052358436831282) (lf 85837127663780156267462668)) (node (lf 34638710399019) (lf 864783491727310888) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676557187077582389300) (lf 7010609502809062080526) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144030826654) (lf 7822284277342989189172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794719) (lf 1098994320709419076) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 765702100364902436) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 900812293645844612) (lf 3375389) (lf 93462246850602) (lf 900812293645844612)) (node (lf 131404458745999) (lf 954868679756480540) (lf 131404458745999) (lf 131404458745999)) (node (lf 99740291179273090748661770) (lf 1080969471202164800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855486620552901755048) (lf 8781289767206029213708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3473749) (lf 1044938474622779440) (lf 12013707411)) (node (lf 134702859460787) (lf 9150404802561591132190) (lf 134702859460787) (lf 134702859460787)) (node (lf 62128917192783) (lf 1062965519932293132) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762365821102) (lf 7010609501709550452748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6510092319) (lf 107213658325020) (lf 1062977062656868408) (lf 6510092319)) (node (lf 8389107771) (lf 1080956277062631464) (lf 8389107771) (lf 8389107771)) (node (lf 6510288981) (lf 116011630624816) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 6936714443421567451156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 92919873962120) (lf 1134993975837704220) (lf 92919873962120) (lf 92919873962120)) (node (lf 140750441922748) (lf 9371864822732938641460) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 6272523563778688778248) (lf 1990891) (lf 1990891)) (node (lf 139105067245757) (lf 1062939679261065252) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 873778601320824964) (lf 14093884496544902398014) (lf 8781496945983028166692) (lf 873778601320824964)) (node (lf 4093992973) (lf 918829986595848220) (lf 4093992973) (lf 4093992973)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845))) (node (node (lf 13691363466) (lf 3162419) (lf 7010609518202224869418) (lf 13691363466)) (node (lf 7583834161) (lf 954876376337989660) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 1135019264605683788) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 8707601870102859120652) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237139) (lf 3228003) (lf 1062977062656868400) (lf 1237139)) (node (lf 31339772698647) (lf 9371846796239801221150) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422757064) (lf 950350791846445092) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363565) (lf 1153051256375050252) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30239724216359) (lf 1135014319085289502) (lf 8707908141265799938108) (lf 30239724216359)) (node (lf 35738356244527) (lf 8855301942174068244526) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 116011227922488) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 801722101290909716) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 141304359002361) (lf 7010528451209908797478) (lf 11074183301)) (node (lf 1433647) (lf 1080962874132037660) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 1116998268757737530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 882780298319101960) (lf 1908841) (lf 1908841))) (node (node (lf 927837190347636870) (lf 3506491) (lf 1153035865225297962) (lf 927837190347636870)) (node (lf 133052988022930) (lf 1135039055815114780) (lf 133052988022930) (lf 133052988022930)) (node (lf 61028331806795) (lf 1135039055815114848) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999))) (node (node (lf 14496727176) (lf 3506545) (lf 7674692309255023198258) (lf 14496727176)) (node (lf 66524279136309) (lf 783718700582027304) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 1071972720797663268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 9002776797980024717326) (lf 16846332147) (lf 16846332147))) (node (node (lf 1035927981128999046) (lf 107215269396544) (lf 8781713156148537688168) (lf 1035927981128999046)) (node (lf 69823216672799) (lf 9298276001523035996206) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 1071972722408276028) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360920) (lf 9003074038853966594068) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4899020807) (lf 3285391) (lf 140748628885542) (lf 4899020807)) (node (lf 91277957943850287122169894) (lf 109955995090972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 7600959383852160712768) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 1153029265873731592) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435924489) (lf 3342667) (lf 140749434142768) (lf 5435924489)) (node (lf 31339638464533) (lf 7600869293167915466782) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191291231262545068174) (lf 1004392886252634124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 801717703244398604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014032031887) (lf 3473789) (lf 1044938474622779448) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 864783493874843688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 122606955397162) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 8707709957593427836942) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31338833158153) (lf 783713199668314140) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019320927797406) (lf 7527172400960118521908) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827023) (lf 1062972121565462608) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 8560054952304818077732) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10403029131) (lf 3490077) (lf 936842186350526506) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1135012667535654940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772278987) (lf 9150666030031676768320) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 666609713886167052) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3424599) (lf 140750105313328) (lf 1220629)) (node (lf 103915996881045) (lf 918821190502924318) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 950352989393338382) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 8707709956493916209164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 794689) (lf 13086703644) (lf 1099008059235991608) (lf 794689)) (node (lf 68723839311925) (lf 7527082325669036064814) (lf 68723839311925) (lf 68723839311925)) (node (lf 8120967257) (lf 127558314950704) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 765693303735009300) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127554691563656) (lf 819747494782369820) (lf 127554691563656) (lf 127554691563656)) (node (lf 17181450428) (lf 954862083492184116) (lf 17181450428) (lf 17181450428)) (node (lf 1876069) (lf 7010393326728413020168) (lf 1876069) (lf 1876069)) (node (lf 141304224719037) (lf 801730897383931940) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 1153019372147982372) (lf 77978150488493595035746308)) (node (lf 15704899755) (lf 954855485616750620) (lf 15704899755) (lf 15704899755)) (node (lf 1630403) (lf 1116991671688233012) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3195173) (lf 140748897255466) (lf 11476885643)) (node (lf 7583703087) (lf 109957605818396) (lf 7583703087) (lf 7583703087)) (node (lf 44535388872717) (lf 8855365006862502707272) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 8707529812508821061644) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371454885892) (lf 3440987) (lf 1098982770468175920) (lf 83418980840616371454885892)) (node (lf 1098981675319574692) (lf 1116979577060016158) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62128917192777) (lf 1004417075643023374) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 9002866868873060663308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351717) (lf 116561319460892) (lf 8560145037491505184828) (lf 1351717)) (node (lf 8389107765) (lf 819750793585803310) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 134154579509296) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 9002776801278559600660) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 141304358985967) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 7315267621) (lf 1116988373152940060) (lf 7315267621) (lf 7315267621)) (node (lf 8412670170696942895236) (lf 9371864823832450269238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 7010510420318724866056) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5301854223) (lf 3359031) (lf 8781496949281563050026) (lf 5301854223)) (node (lf 7583834161) (lf 1144027563506122780) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629957) (lf 1135020364117311566) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 6936723446222775697420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3211625) (lf 1099008059235991600) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 1080950779504492574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 1004400584444756004) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 738668407435853838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100617059377319) (lf 95663954444323) (lf 1153051259596275772) (lf 100617059377319)) (node (lf 69823350956087) (lf 918829987938271278) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 129757338239032) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 846758097833099284) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 141304358904001) (lf 855775192826642470) (lf 2617368583)) (node (lf 34637904994343) (lf 864791188308672540) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874249) (lf 1080973869248479290) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 6936777487219280986120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 122893) (lf 3522881) (lf 9003074050948594499626) (lf 122893)) (node (lf 31339638579221) (lf 7600815249972386922526) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 9298276037806919712880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 801717702841729036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671579283) (lf 3424633) (lf 9002866889763781591090) (lf 10671579283)) (node (lf 66524816023605) (lf 8855247895680004816936) (lf 66524816023605) (lf 66524816023605)) (node (lf 729171) (lf 122606686961702) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 1062927584633159694) (lf 2007157) (lf 2007157))) (node (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691307167) (lf 819754094670823476) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369933) (lf 1044951124778221630) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410180968664) (lf 747687701855387684) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 1153024869840420902) (lf 11342520455)) (node (lf 96218744414351) (lf 131948912001052) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 927847082797678656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 1153035862943596552) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 663561) (lf 3359055) (lf 129749620293680) (lf 663561)) (node (lf 64325524299797) (lf 9371756724247253647390) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523156041) (lf 122604942131212) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 846753699786588172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552427150) (lf 3408255) (lf 1062953972912341048) (lf 999903581552427150)) (node (lf 35738222026805) (lf 7600977385056530694184) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023647) (lf 122607492284464) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 1153035863346249742) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592305) (lf 9298059832039456702516) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 1071986467847127148) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 801730896981262372) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597573) (lf 9445872513900345131196) (lf 1044925280483213348) (lf 1597573)) (node (lf 3288686629) (lf 1134999473395925020) (lf 3288686629) (lf 3288686629)) (node (lf 55531042054213) (lf 9298239976024551850036) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1153002877594271752) (lf 15638241477) (lf 15638241477))) (node (node (lf 237581) (lf 3260711) (lf 9002812842170206535722) (lf 237581)) (node (lf 4362477615) (lf 1144024264971190300) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 1135017065582428232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 738667307924226060) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 3408225) (lf 1062957271447273520) (lf 14295408773)) (node (lf 1098981675319459988) (lf 864777996316704798) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912858317001) (lf 950349691261059092) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 8560226075896518934540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125906229469349) (lf 138551552344092) (lf 7674728343549600366652) (lf 125906229469349)) (node (lf 12886450356) (lf 864786790262194222) (lf 12886450356) (lf 12886450356)) (node (lf 1007709) (lf 950362887414054962) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 846758097833033748) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9463472261) (lf 140204578889919) (lf 9003074047650059616292) (lf 9463472261)) (node (lf 4093943821) (lf 98959939239964) (lf 4093943821) (lf 4093943821)) (node (lf 6912811079) (lf 1116992771199860790) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 7674611221371986198536) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3178809) (lf 8560145027595900534826) (lf 113810124955787)) (node (lf 92487031301390908245950482) (lf 1135023662652096540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 1135023662652194900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 765688905688498188) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659209) (lf 3285391) (lf 846774590507515954) (lf 10134659209)) (node (lf 855784546461073558) (lf 9150666011339979096094) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 1004406082002976804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 8781397854696597929998) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 127005875314855) (lf 107214464090164) (lf 8707908142365311565886) (lf 127005875314855)) (node (lf 34638576148511) (lf 9371873826633658515502) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 950367286131720252) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 8707709960891962720276) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10134610055) (lf 141303956250817) (lf 140748628820006) (lf 10134610055)) (node (lf 34637770743847) (lf 954863182198259740) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485861384) (lf 1080977167783411770) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 1044909887320424456) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288457225) (lf 3293509) (lf 846774590507466800) (lf 3288457225)) (node (lf 64325524299827) (lf 6715398556030482104350) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858300559) (lf 950373879711924232) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332567834670) (lf 882782497342357516) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 4093878293) (lf 3539321) (lf 8781713126461723738162) (lf 4093878293)) (node (lf 94300641436780481776877608) (lf 819747497601056808) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 680007) (lf 950362886608748582) (lf 680007) (lf 680007)) (node (lf 66528306045013) (lf 8781451897892126474254) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 57727649128487) (lf 136352529055840) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833775) (lf 918833285130829876) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353237) (lf 1098994320306765886) (lf 16980353237) (lf 16980353237)) (node (lf 8523833403) (lf 1153012775078117412) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13490004101) (lf 3490065) (lf 8781713119864653971494) (lf 13490004101)) (node (lf 131403384971407) (lf 900825483422728220) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 954868680561950784) (lf 7181279307) (lf 7181279307)) (node (lf 136904835670185) (lf 6936615359831718608908) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1543675923) (lf 3490127) (lf 855787287454646320) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 7527091324072197799966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 1004406080392364044) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 1062926485121597452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6509813789) (lf 3539327) (lf 1044949469739221048) (lf 6509813789)) (node (lf 33539064504349) (lf 954855486422417448) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023575) (lf 122608163455024) (lf 2023575) (lf 2023575)) (node (lf 136905641205941) (lf 738671705970737172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 128104447402149) (lf 86867861291036) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 918833286473154612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 5239505895649074839560) (lf 1925351) (lf 1925351)) (node (lf 141304224768237) (lf 882795691481890852) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204363) (lf 9445872510601273245884) (lf 7674692301558441803812) (lf 1204363)) (node (lf 4093992997) (lf 95661404307484) (lf 4093992997) (lf 4093992997)) (node (lf 125908377215173) (lf 1144014369366425654) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901))) (node (node (lf 9463480452) (lf 3457325) (lf 1062942977796014122) (lf 9463480452)) (node (lf 401449) (lf 1117004865827602460) (lf 401449) (lf 401449)) (node (lf 130305886871749) (lf 954875277631717452) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 7010501415318493364236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691175955) (lf 3514795) (lf 1071971067906097200) (lf 3691175955)) (node (lf 31339772796951) (lf 9371810767442782191646) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912791199944) (lf 950362885400789012) (lf 114912791199944) (lf 114912791199944)) (node (lf 13577312605488242360368) (lf 1153049057351761932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1026919682362613892) (lf 878307491057238046) (lf 8707800054874742849596) (lf 1026919682362613892)) (node (lf 138551351550132) (lf 7379562416274619760686) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007643) (lf 1098994319501459506) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 1071938082557001748) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 765703199339659302) (lf 10000375941)) (node (lf 11068316686594471133196) (lf 927840484519739420) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 15503843527) (lf 9372080996614564446262) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 74770549178376) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 3391803) (lf 8707746001783609655338) (lf 113811198828687)) (node (lf 100067639189650) (lf 138546787385372) (lf 100067639189650) (lf 100067639189650)) (node (lf 8707854107422429315212) (lf 9298276022413756923988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399416012) (lf 7010528436916257636364) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14496743572) (lf 3441009) (lf 1098976173398360114) (lf 14496743572)) (node (lf 1107989974220062870) (lf 783718698031890472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704738771093) (lf 1044951123033391140) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011597586640) (lf 7010528438015769264142) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 819750800968704134) (lf 13087014970) (lf 8781695128555888640080) (lf 819750800968704134)) (node (lf 69823216705567) (lf 1135002771931267118) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1044957721713770556) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 8781695095570539806740) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13356032135) (lf 1157564758855909568) (lf 855775192826708006) (lf 13356032135)) (node (lf 61026049810447) (lf 1135007169977434140) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 138546787385402) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 8707709954294892953608) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219407) (lf 3457353) (lf 1062947375842476080) (lf 5436219407)) (node (lf 33538930286629) (lf 9371729702649489375262) (lf 33538930286629) (lf 33538930286629)) (node (lf 113813078204559) (lf 950337596096102412) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735783) (lf 1071933684510490636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302559) (lf 3391869) (lf 1153055656971763762) (lf 1302559)) (node (lf 33539064487979) (lf 92365419659304) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 1098994318696153126) (lf 1777875) (lf 1777875)) (node (lf 112434528969722038816768052) (lf 7231970431693979353102) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31339370061861) (lf 1144046259834699888) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287656622) (lf 864790090944610356) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778319) (lf 1044951125986181200) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 6936741473815424745508) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2885804043) (lf 3391773) (lf 846770192460939306) (lf 2885804043)) (node (lf 855780147877691534) (lf 105559559241756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13893214411) (lf 1116998268757999680) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 1152999579327774732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3490133) (lf 1062952873400696880) (lf 12013723795)) (node (lf 99517816152213) (lf 9371765731446508404766) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 1098994316951322636) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762097385646) (lf 7231970430594467725324) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 532509) (lf 107214061027356) (lf 1071984262045827128) (lf 532509)) (node (lf 68723570860061) (lf 1116985074618466344) (lf 68723570860061) (lf 68723570860061)) (node (lf 5973385289) (lf 116012436029488) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 8707601874500905631764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127554691580068) (lf 1144001175226662940) (lf 127554691580068) (lf 127554691580068)) (node (lf 140750441922748) (lf 7822347327737772490804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 630578717843881992) (lf 1925315) (lf 1925315)) (node (lf 139105067180221) (lf 1071946878650023972) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1089541) (lf 14093884496544365527102) (lf 9002857874867945439268) (lf 1089541)) (node (lf 7315365931) (lf 927837185984806940) (lf 7315365931) (lf 7315365931)) (node (lf 125908377182341) (lf 9298023804341949300790) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455))) (node (node (lf 112159649513604) (lf 3195187) (lf 7231970447087142141994) (lf 112159649513604)) (node (lf 925745) (lf 113256140750876) (lf 925745) (lf 925745)) (node (lf 114912724033677) (lf 1144026463994642508) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 9002749775282748817420) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302679) (lf 3309923) (lf 1071984262045827120) (lf 1302679)) (node (lf 34638307680295) (lf 918821191845249054) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 1004396186398179364) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 1153055654421626892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88858040197222780681601030) (lf 107213658783784) (lf 8781695117560772362300) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 9298023799943902789678) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 122608297689144) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 6936777493816350752788) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 141304359002353) (lf 8707628905994274553894) (lf 13221666949)) (node (lf 26941189349415) (lf 1116991671687872540) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 1135012667535654970) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 936823494652854280) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 927837191354310794) (lf 3522875) (lf 8707908131370195288106) (lf 927837191354310794)) (node (lf 133053122240658) (lf 1144046255204073500) (lf 133053122240658) (lf 133053122240658)) (node (lf 61028331806735) (lf 1144046255204073568) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856929871) (lf 8707628891700623392780) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 3195253) (lf 8781496953679609561138) (lf 1269787)) (node (lf 35737953558569) (lf 9371729708147047514152) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 1098994318561935396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 1153014972625010702) (lf 16443662515) (lf 16443662515))) (node (node (lf 1035927981531652230) (lf 109964249792584) (lf 1153055660864077932) (lf 1035927981531652230)) (node (lf 69823216607263) (lf 9372062977818008420398) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321693) (lf 1071979319478042684) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315284712) (lf 1153051256911921172) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 40134925950983) (lf 3293443) (lf 7674692302657953431590) (lf 40134925950983)) (node (lf 91277957880799342247591950) (lf 112155286781980) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443769540) (lf 900825485033406528) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 8560226073697495678984) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 401421) (lf 3375437) (lf 103358120001584) (lf 401421)) (node (lf 64325255864357) (lf 810734800788160542) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 950350790235832332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 6936777489418304241676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014031999119) (lf 3506557) (lf 1062952873400696888) (lf 105014031999119)) (node (lf 94905178124558541550600218) (lf 8855301938875533361192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 1004406082405629994) (lf 1777815) (lf 1777815)) (node (lf 136905641320629) (lf 8781496933888400261134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 57728185999397) (lf 810734797835190300) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 7600959377255090946100) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1071972723750453328) (lf 2089183) (lf 2089183)) (node (lf 68727329366077) (lf 8707628904894762926116) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11476770955) (lf 3522845) (lf 1044928579018031146) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1144019866924613660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893197963) (lf 9298276011418640646208) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 6567707499954620760076) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3473751) (lf 936853181466918960) (lf 46731190509587)) (node (lf 134702859460773) (lf 927828389891883038) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 116008006582286) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946257) (lf 8781496932788888633356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 303139) (lf 107215269134364) (lf 140753326932024) (lf 303139)) (node (lf 4362575901) (lf 7822230230848925761582) (lf 4362575901) (lf 4362575901)) (node (lf 8120901705) (lf 129756532932656) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618382004) (lf 6567806583544469602324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1400875) (lf 92362869375004) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 8855392017465150701620) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653533) (lf 6936777502612443775012) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 1106053) (lf 139104664395965) (lf 846766893926121508) (lf 1106053)) (node (lf 128654538793098) (lf 92365419511836) (lf 128654538793098) (lf 128654538793098)) (node (lf 1663171) (lf 1135006070466150452) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7674485120582419595272) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3309861) (lf 801734195918815274) (lf 13624500363)) (node (lf 35737416622121) (lf 1080973869248479260) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551661581) (lf 954873078608461896) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 9002677717688710758412) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925139) (lf 3490139) (lf 140750239547440) (lf 12147925139)) (node (lf 1098981675319574676) (lf 1144001175226892318) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510223433) (lf 1062965520066510862) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695761) (lf 7674728317161321299980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3557105701) (lf 13087014940) (lf 8707718990081450033212) (lf 3557105701)) (node (lf 68723570810909) (lf 819750796135940142) (lf 68723570810909) (lf 68723570810909)) (node (lf 1777865) (lf 17181597744) (lf 1777865) (lf 1777865)) (node (lf 8121147507) (lf 1153014973027663892) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483200005) (lf 141304358985919) (lf 1153035864822644772) (lf 2483200005)) (node (lf 4094042125) (lf 1135002771930857500) (lf 4094042125) (lf 4094042125)) (node (lf 8412670172895966150788) (lf 927841585239539766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3408183) (lf 9002857878166480322602) (lf 5301985295)) (node (lf 1466419) (lf 116554675683356) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1144027563506270286) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 8707610877302113878028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3309929) (lf 140753326932016) (lf 10671546503)) (node (lf 93696104730988573316399126) (lf 1116979577060327454) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 116009483042852) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 6936714440123032567822) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96218610196615) (lf 95663954616366) (lf 9003083068043453907004) (lf 96218610196615)) (node (lf 69823350956079) (lf 9150503890549486485550) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 134154579509304) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 1062930883168108564) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9597689991) (lf 141304224751857) (lf 936839987327270950) (lf 9597689991)) (node (lf 26941189316623) (lf 900819985864507420) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877828) (lf 1117002666804314170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 7674647250169005228040) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288457229) (lf 3547567) (lf 1153051258388316202) (lf 3288457229)) (node (lf 64325255864371) (lf 756691605259616286) (lf 64325255864371) (lf 64325255864371)) (node (lf 100948774286038799349235726) (lf 950349690455752712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 76969572433932) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579275) (lf 3449251) (lf 8707908135768241799218) (lf 10671579275)) (node (lf 66524279119913) (lf 819747495050919976) (lf 66524279119913) (lf 66524279119913)) (node (lf 729159) (lf 950357389050527782) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 1098956382188994574) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 57727112241189) (lf 113262784675918) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117039) (lf 9371765743541136310324) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241755165) (lf 1044957721847988286) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 6936723459416915230756) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13490004103) (lf 3260681) (lf 9002866883166711824422) (lf 13490004103)) (node (lf 131403384971431) (lf 136347495383068) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 1153055654153191432) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436219401) (lf 3408207) (lf 130849266139184) (lf 5436219401)) (node (lf 64324987297813) (lf 819741997492781086) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 116007872430092) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 855760899175546892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 3441023) (lf 1098982770468175928) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 7822338313941447966760) (lf 4362575931) (lf 4362575931)) (node (lf 1826967) (lf 14160429104) (lf 1826967) (lf 1826967)) (node (lf 139104933028053) (lf 8781713106670514438158) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57728185999369) (lf 918821190502694940) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362575929) (lf 9371846808334429126708) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 1071986468652433516) (lf 1925349) (lf 1925349)) (node (lf 114852565098911132447113276) (lf 90163711967268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 1062939679261130788) (lf 1138823)) (node (lf 4094042155) (lf 1144006672784883740) (lf 4094042155) (lf 4094042155)) (node (lf 97926681079912863791333380) (lf 864791188308705334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167620109) (lf 3309863) (lf 1153019372550635562) (lf 5167620109)) (node (lf 62126769446959) (lf 954875276826345500) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 1144024264971386952) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 6567779557548658819084) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295670933) (lf 3440993) (lf 140750642249776) (lf 14295670933)) (node (lf 1499191) (lf 8855301933377975222302) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 950350790772703252) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 8707800028486463782924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98967322140804) (lf 139651063988252) (lf 8707746011679214305340) (lf 98967322140804)) (node (lf 138551351550132) (lf 95663954542638) (lf 138551351550132) (lf 138551351550132)) (node (lf 761883) (lf 950363986925699122) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 855765297221992468) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 1153051257985663012) (lf 10000343173)) (node (lf 7315365925) (lf 864790088797028380) (lf 7315365925) (lf 7315365925)) (node (lf 13893181639) (lf 1135007169977778230) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 8560054936911655288840) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198697611) (lf 3211577) (lf 8707718980185845383210) (lf 113811198697611)) (node (lf 100617462112403) (lf 1144030862041055260) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 1144030862041153620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 6567806579146423091212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14563844233) (lf 3342703) (lf 855781789896474674) (lf 14563844233)) (node (lf 1107989974220161190) (lf 9372026940224896368670) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632852) (lf 950363985986175012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 1153012773601722382) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 127004935774343) (lf 878307492667850806) (lf 9003074061943710777406) (lf 127004935774343)) (node (lf 69823216705591) (lf 954858784957300782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 950373883201585212) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 9002857866071852417044) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11208351879) (lf 1157564759124410608) (lf 801731996895559718) (lf 11208351879)) (node (lf 25841409253391) (lf 100062001020956) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 116554675683386) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 140746615619592) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435940873) (lf 3375433) (lf 855781789896425520) (lf 5435940873)) (node (lf 29140480991253) (lf 783713200473751582) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967751) (lf 1004417075240370184) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 936825693676109836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093878285) (lf 3187075) (lf 9003074055346641010738) (lf 4093878285)) (node (lf 11511308765289750364200) (lf 9150404808059149271080) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 974919) (lf 950367284655325222) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 1071934784022183950) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31338833174537) (lf 138551552344160) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 954862082686664756) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 140751649882174) (lf 16980353229) (lf 16980353229)) (node (lf 17114833147) (lf 765702099828031524) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 110512261111941) (lf 3277077) (lf 1153052357631524902) (lf 110512261111941)) (node (lf 131404458746023) (lf 918839882200645660) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996939) (lf 9150539929242110165056) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063176) (lf 7674485122781442850828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422724115) (lf 3391829) (lf 882808885621522480) (lf 3422724115)) (node (lf 103915996995749) (lf 7600878300367170224158) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843434569) (lf 950367282910494732) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017710) (lf 1098955282677432332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532511) (lf 13087014947) (lf 1062963868517138488) (lf 532511)) (node (lf 68723570860085) (lf 8855392010868080934952) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002143725928598) (lf 116011227922480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641074869) (lf 6567779561946705330196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 128104447402121) (lf 1080950779503951900) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744829) (lf 8855355988668131672116) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887)) (node (lf 141304224768189) (lf 936838887815643172) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1597579) (lf 2089087) (lf 8560136017098110894116) (lf 1597579)) (node (lf 2885984269) (lf 864786790262095900) (lf 2885984269) (lf 2885984269)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 112159649513604) (lf 3359023) (lf 1098971775351849002) (lf 112159649513604)) (node (lf 7583703081) (lf 1135019264605519900) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871693) (lf 1080976068271931468) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 3162467) (lf 1098992666072973360) (lf 3691241495)) (node (lf 34638441930791) (lf 900806793335734302) (lf 34638441930791) (lf 34638441930791)) (node (lf 131955422773452) (lf 1062965520469164052) (lf 131955422773452) (lf 131955422773452)) (node (lf 13577312604388730732592) (lf 8781713105571002810380) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 125356406513796) (lf 900827138461597726) (lf 8781587031169715273788) (lf 125356406513796)) (node (lf 1564735) (lf 7600923345159537033262) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1099000916571226162) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 1098959680723877908) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074117765) (lf 9445881518900173848766) (lf 6567806593440074252326) (lf 11074117765)) (node (lf 11068532865974057385996) (lf 954862082686615580) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 13893165191) (lf 105559559241786) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 846751500763267080) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3440955) (lf 1153029268155433002) (lf 783713206178758790)) (node (lf 133053122248883) (lf 139646433230876) (lf 133053122248883) (lf 133053122248883)) (node (lf 8707854109071898083468) (lf 9372081013107238862932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 7231889365801174908940) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118757323341960) (lf 3457393) (lf 140749434191922) (lf 118757323341960)) (node (lf 35737953558581) (lf 7084333443002902364200) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206549) (lf 1062965521542905892) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 7231889366900686536718) (lf 7852679219) (lf 7852679219))) (node (node (lf 1035927981531660455) (lf 105559559241763) (lf 8781713142954398154832) (lf 1035927981531660455)) (node (lf 34638307647519) (lf 1144009971320225838) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 1062965523153518652) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 9003056024455457079316) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7305658333200028598407) (lf 1157563659344281792) (lf 1044926379994841126) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 1144014369366392860) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 139646433230906) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915945) (lf 1153024867827154952) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 106505) (lf 3490121) (lf 1071954575231434800) (lf 106505)) (node (lf 33538930286613) (lf 810734798238023710) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532684431) (lf 950340894631034892) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 1098955282677366796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572064459407374) (lf 3416479) (lf 855787287454646328) (lf 86441664369572064459407374)) (node (lf 94902964506261946789871642) (lf 1144006672785031208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 140751649685542) (lf 1827033) (lf 1827033)) (node (lf 112434676543674628493180980) (lf 7674692289463813898254) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 26940786647049) (lf 1144052856904466556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287656606) (lf 9150449850652492824628) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 1044957723055947856) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 7010528450110397169700) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 5033517067) (lf 3440925) (lf 855777391849898026) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1080969471201902620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772262603) (lf 1135012667535917120) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 6051198665889813790732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3539285) (lf 1071960072789655600) (lf 12013756563)) (node (lf 134702322573477) (lf 864777994169171998) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 140751649472524) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 7674692288364302270476) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 794653) (lf 107214463729692) (lf 1099005860212703288) (lf 794653)) (node (lf 4362575925) (lf 1134999473396383784) (lf 4362575925) (lf 4362575925)) (node (lf 8120901717) (lf 122609505796144) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 9002749779680795328532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1044928033423917192) (lf 783718697226534940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 140750441922748) (lf 927840485727911988) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 630578718380752904) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 1098968476816900132) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 2483101701) (lf 14093884494345342271550) (lf 1153024869706203172) (lf 2483101701)) (node (lf 7315218445) (lf 954858784151683100) (lf 7315218445) (lf 7315218445)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 747672308155727880) (lf 7449944167) (lf 7449944167))) (node (node (lf 13691363460) (lf 3424565) (lf 7674692304856976687146) (lf 13691363460)) (node (lf 4362477609) (lf 1080977167783411740) (lf 4362477609) (lf 4362477609)) (node (lf 130306960662733) (lf 954876377143345230) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 1153011673955860492) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237127) (lf 3342691) (lf 1099005860212703280) (lf 1237127)) (node (lf 93694038668630720082395158) (lf 8855355976573503766558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745107) (lf 116009482977316) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 6272559595874242691086) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88859811120685952419553314) (lf 878300895061114926) (lf 1153049060572987452) (lf 88859811120685952419553314)) (node (lf 69823350956091) (lf 9371810776238875213870) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 127557509644344) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 8707664924895688933396) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 141304359002305) (lf 1153014974235623462) (lf 13221798021)) (node (lf 34637904994347) (lf 1135006070465789980) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729796874309) (lf 1144019866924613690) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 1044909887320358920) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837191354310790) (lf 3350935) (lf 8781695107665167712298) (lf 927837191354310790)) (node (lf 1482805) (lf 1135043453861691420) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 1135043453861691488) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574823) (lf 8781415867995595816972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080612379) (lf 3309941) (lf 9002857882564526833714) (lf 2080612379)) (node (lf 66524816023607) (lf 7084360464600666636328) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 1099000915631702052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 846754799298150414) (lf 16577880243) (lf 16577880243))) (node (node (lf 1384489) (lf 112163273048140) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 9372080992216517935150) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 1098994320172548156) (lf 6241820749) (lf 6241820749)) (node (lf 1153058410315284696) (lf 1153055654958497812) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 4899020805) (lf 3318163) (lf 8560136018197622521894) (lf 4899020805)) (node (lf 91277957943850287122169870) (lf 113254932627484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7969930299079227113608) (lf 8855337980866691924032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 8707800026287440527368) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 663565) (lf 3391821) (lf 104457765847088) (lf 663565)) (node (lf 64325255864341) (lf 8855247890182446678046) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125265038) (lf 950352989259120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191861423) (lf 8707664920497642422284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999886538786652302) (lf 3539325) (lf 1098981670956531768) (lf 999886538786652302)) (node (lf 94905178115550791936065562) (lf 9150449844055423057960) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728711) (lf 1004417077522071594) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 9002857862773317533710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 57727112224777) (lf 819741997224149020) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592317) (lf 7822320306140008218676) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 1071979320820219984) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 8781415881189735350308) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13624254603) (lf 3408159) (lf 1062942977795948586) (lf 13624254603)) (node (lf 3288719401) (lf 918844280247222300) (lf 3288719401) (lf 3288719401)) (node (lf 1679437) (lf 7600977402648716738632) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 666609714423037964) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509573) (lf 3490135) (lf 1044939574134423600) (lf 46731190509573)) (node (lf 134702859460757) (lf 954849988058759198) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 116008006647822) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 9002857861673805905932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 319523) (lf 109964249595932) (lf 140753863868472) (lf 319523)) (node (lf 8389140541) (lf 810743596881182766) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 129757338239024) (lf 14564368585) (lf 14564368585)) (node (lf 9150688575524852891828) (lf 765693304271880212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3959808043) (lf 864783491727163420) (lf 3959808043) (lf 3959808043)) (node (lf 565315) (lf 9298113875234985246772) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8707493781512778776584) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653501) (lf 7674647265562168016932) (lf 141304224653501) (lf 141304224653501)))))))
set_option maxRecDepth 524288 in
private def p37285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a843e9880aa583183c0c852bf8bbe0f0495e804702c94af62ef83c1251e495c0a2801aa577041c00d48a9928e22a295cc7930f1e17e295bc95712aa1f92460c8c112c14ad636d84d8a56717741e488330b620582958c7d70faa17e2957c25521ed4ab628f85cb0a7d4aae28f853e8a77104c29d52a98c121ac2953c51f0a75244e48a8912a54b03cc15a52a38bba0f4436e8836a543049c94fc4330add49a632d9268a53b1b8c37385f8a5371d743b685f8a5331f2c1b487e2a52f0aa489c52958d9e1b542fc52938b1204d2948c6c510394a3e2ef83c1251b04a40b0528b8b12499a944c5850cce1f0a477d26f11dd4a1e485928592c62582941c5cf0d562042940c5d70f1a0eec40d527f885e119293ec95712a949ee4ac92750a5d23c647887e3128e256293cc2a905d149de4ab88d0a4db16249365275928e23c2939c5d70f92497440d927192aa49be4ab8964a4db047409a526b8c4e20c28f1d1e312a949a63c885dd0c9e17e43eb86cf1061499e0908134a4cb147c3b5868d0bf1498e3ac87650bf1220e48a888290eb255c43a5261922624544a548c192c6230292fc1210f3a0cc292ec7c90fc5496e3b792598b021efa92bc14702c149562e584130a79494e03e925184ce1bd231bc6370c6a15ba927c79d106549362f6924b809206e2924c0350139491e01a9245a38a0252921c6170a721e0a920c6090d6517ee2fd8e3ca47718b491d523f900a184435b409f810a16ca04dc09b0012027a91ec589026d48ee02781bca47315b409b52378b121e443e052358c2e1dea17cc0f305f2481a919c5850cda1f02466c909119948c624b84ab0b65487e2188464a40320141ca51cd8866006a732c5ed0be606f400882bc9c2b003c00a81bd0bde0af22fdc01d1c2a088c10682250bf5398e2bf856e8ce7182c3394e61807a14e40884e5f8e7a0ada3e2c26f03791ef63de855b0f89397634186b09cb318cc02791cc9c9717cc15d4e478b9e203a716c5f30ddd381e3478204999f099402782070bda06f2666c68910b5226e30a86b0803b38f400e86151cbe084c71685e7045637f43aac07d0411007671e801d1ca2089c10782290bf737f47168e5f020701f443840238e06192200ece3d127e382c081801d004600a46fe8e590bf6397c10981a31c5917ee25485fa820738f40818e5f0456084c6fe8e2d0d7300dc0d1c07d0129040e49f8e0b0346226c6fe8037032e0bf41778e631c8e487c2fd847f095239640818e068bf724fc7058037032e0bf4731921f199a333c04e85fb10121fd48e245fb85fa398c1778e470e6e392c2fd81bf034638f435c86b70d0639847328e5d03f217fc3d28755240224f649e8951124939963928e64a43f149c2948e59084f100c25484269c0f0ffc3028529082124fe01d82fb032d226e71e82111c5a1a241048083018e381a42fc4a5092a16ca082c0ef0e6e0ffc30285290206104423f80930d6e1f6c08245fb9c7a17ec0c98009006e37f4108822b243e38b22fdd20f1cb20ffc0d18e3d0bf6185430c8e5f1cc608ac10982291bfa38b47288037245601f417d82ef1c16391c04e8529005211fc0818410902b253c44d47578b5a12ca082c757020a217c49f480d901a167c40a522f8806109a916c0550add232e30a886f8d12064c42dc0090411040e07788cb10b621bc081522b806e063a914c04f037122264a78888923f00fc30d819490c7178c431891ea44f00dc0cb41a38346391c72582bf058a0b1c7058e63244b00ec911c619032d0146202805109ae18c421d52058d0a1a1c2d941a3a40a382c15f80f3056a00ec0d1522182560cd2902c2bf2409487e4388e5ea43b001c00481b90bda081a90dc89b129e22b290cc403007e186c2115217880600fc30d842490e31a24104485f90be21c290ac88b113b254444e40038306074418980028347044409085830271000e0d180030559484e3ca83330aba1f0225bc00f040d12c625b859d096148462c38464a41f00fc30d8192a41b00dc04a520b8d26021c104520981e6481e39e82baa40b392c16282df1c8e398c48dc6190e7a0aec005819690b3216448d85e2a4070ad415b800b0bd2065a900c1ed05fa397473187030bfe187c32446b58d6a179c35c51ff8302011412781a0817f184c40540bd817a003c05f4e258e7a0bdc3bf4e1d808618840d0423f847e387471482451c5508fe8ff8e25047e387a8ffc24d047a38e28fec1f903e6183c33751fb810e16ca8fcc73d0c161de28fbc08311ab1a2410548c3928a251c46146799272235233bc6790bca19da8fac5db23b947ce8f9870d0e1645ca8f9d0e30e0e43928e7d1cf02ce47c60a3801a88cf10c421981bc834718840d1446188ce1564230468d8d1a1a2c2d951ef8b0e04da8f6c587027147ae48691e992ae23ba8f3c14701114796478894710ed478e4ab890c891711ac24548ed88fa1382432c86511d947860878136a3bf176c21784750a1a136a8eec42f09bd476e23a84aca3b31d0415d51d79c3e38d40e88e3e8deb1a3c10546f38dea17b437943d98f3a0f628eac5890271474e441891512d504ee0a0836d06b504c609d855d026147460428208a39f048c0a28166a39b09c40de51cb8c1619ba8e4c6a50d5a17e21bec37d06ce298a8e3c2a90645471603d807f0b65470e2f391c18076065a8dfc0f30571) (ReplayFast.packedGroup 6 0x4e8e05084c6a743217448153898f3a20ca9c0c5c90f960dd43f1537f834a09f29b9c1a5066948860d59220a57b4af43d3536b8c8211329a2c68f04114afe01f861b032d4af62a78446a56b1f3c41852a1a71220c2948c46b098949a617a81ed0665499636283b9103d47860d2832ca39f12442d94e1d8f924a424b1c7950f81255e217845c92a300bc019853c8097012c2b7494f88324a9a4a3c1250035122624484c511ca23724a2c7db27010416163810492731d6c932492f8b124dca496c5bb26d524ae09492bc925304a495f49218bbe473a48ec575268924664209268922f0b949bf49158a224ad2463c5df254120860e98e1c9037160c8f0419d82fe0672156c183055906860bf81a0833f05fc0cf440f87fe103a208c3ff0821131e2ea84c68a5f1474297452b8a3a14aa298c51d0a6117862e985e08bb3175c40d41578bb2055a40ec5d7103920662eb88188997175c41044c98baa132a262c5d5098906262ea84c882fb05f40c448bd918e22f2451c8c7114523fe48a88fe91b7245446d486d922a21b243dc91510f5235e48a88d69203254448048c992a22322442c9511109189649c862491c324e4470489592722252435c93910d5224e49c889291f3251c47c48fd928e251244fc947113d23ee4ab88fa91bf255c46f48bf92c623f2459c9631165225e4b1889690c322fc4304909917e24ba483c8bf125121a64848868916324b445845e3929e178a482c94f1255189649086248bc7245c2f14903923a178a480c9190bc5165e482859691ff241c2cb48fd9202165a47dc9030b2d154e47e855291f323ec2a948db91fe154a46cc8f90aa511ce46c847290c3236c239400590c20012966c5d325994e7e10285f304064e7600a82ba8a7715fc2e5853aa73704740b0481f8bae207a935c5dd24d54d362c4934ca3bb14448ee53258f9e4c9292bc5df24ad389630c8e2492370bdc48d48ed8bb623b220fc403083d109620184248e87148c3a140f98a4a03e22a1c51f0a8514f628f853c8a83147c2a0442188061082211c4030845136e2ed84da8877101421d44dd8bb6137226cc5db09b1137e2ed84de89c3176c27048398bba20e2418c5dd106120d62ee8834a73304848ea41658bbe05920afc5df02bd05862ef81609067177441948378bba20da98dc7cf26354b6e1e192daa68b13f49a2531f806612ba961c7bf0f7a4c7c3c792c2a72f161433387c0a6ab0a2c9aa53958fae1f5436a926925361ef29c9c1290796059e2ef8166a723102c224538f8cce1eea0b1c5df02c54e3697087aaa71716ec3e4878926d549ae3cd926aa7131dc43af9294a70f1a8496f53858ada04d29c1c5db085e15ba9c0c8170f92214c3f186670e8a1f029bfc2df05ce401a9bec5291b0949ee3a8927aa6f70a8c38a533f823a47b2469d33f11a54de64ae88e3922a238a93dc51d0b920e1c93d537791ea257293bc42b0916112493b88dea6eb048409b527b8fc6040493d53738f221efc3e1875d24d14dc62b58464a6d715ec9b5536f86821e2c3d5536d8f121f242e483870e964dae4aa87e2a6d3250c3d35367821e4bea9b2c4ed26854d8e2828714a6c303ec09a535f8fa61f442fc535d8b4216c4409535b928e234a9acc6a726b121f6463887ca6b31a842fc51dd8dbe47729abc7cf07a24c929aac19b20814d4e3b0877325294d463d6894112c3258c2eb896110354d3e3b487bea4df1f342eb83af0f1a206a45ad26f11694d363ca87c2a6971f341d792d4a6931da43de534786821e2c3d653458c8e0184205844ca5a7160c969524f8bbe0f3c92751dd8bbe02d48ee452d8a3a14b29a1c42b08954d0638b8945267f251c49a533d8f8618ac2b7533b90764ce63c887bea66f0c14999830690bb0014484885ca5a71dd496953358c1217e229fc51f0b9a14fa999c03b03254ad621792b4a66315ac09948f5922a23d2472c96311c94cbe0168094a65b175c3c486c50e2a207c9428930a64b1774992532b8a2612c2192c54b0a920c92994c51d0aee04043a785c30a5d14ee28f853aa4ab147c92a53278c8e15f4030842b09e2112a992c83d0dba20d249bc939126d4c8e2ae856d0f7d4c862e786ab10154c7e3c9864f0f754c762e7880aa637177441d879110654b4e28f85cd25a5475e82481e723ad4c662e78810a3eb14448fa531784c24c564b4889992722262989c6ab2623173c409530f8a3e4b4a4aac7ab065f0cbc4aa52f3a5e61eaa986c56b0ad20cc2985c5cd10254c2623a85b2a60f16bc25a53058ebe17e2197c95712850cb6196856d065d4c0e43d891512b94c063e5874b25ff0dbc3f152fd908a0fd2963d2c70f4d4b6e3ce92daa5f7048497cc58302694b6e2ee883f25b54bde28e87490a5d4bd62c192aca51b16842cc928ca5e747a44a152f190960fea977c139026a00bc95f52738f1249ca976c32325d70d6c45392e992ae22d2973c51d081614aa940c7c925014b960168098914b258c45252e38dc64b7a970d28512814b7e3cb879b0bf114fe2c1853e918b231c46252dd92d223ae49c88eaa5b71f3c41952d98eea173440751c78f160cec8e352d78aee172428e87490fc6053429752d5855204ea969c10f0a7d4b462be92cf8c821eb2948c5d7077a4a42966c5790a0a1782965d1c500354b263e8880ea58f153c22552c58f2a1efa961c65b0bf2)) (q (ReplayFast.packedGroup 6 0x41c41118fd0aab318540c85557806a0442aaac5c70126054aaa9c5cd0d4e1dc440555518cd652e2aa7c5b90bc155362dc84ff0bc1552e2dc84f90bc1552605980ad0035551e01c93c8aa8b00ec2a15543807600fc29e52a190224a8440755418ca61b64399553f8b221312a9ec1650b5e15ac270553b8c221deaa9cc1a90c711eae3e487ab25c22062a9bc007012d54d623e801aa4ab15fc92a55338bda19baa98c035007214f2950c7cf270e4a82a97c1ff20e9049ea8b816502c6049c8f8552da5be20daa95c03729a154a63e587e2aa4f01e405d52e390664b8c41a55258fbe0244a2755238bd20ada9dec40b0b6e122c46f93bcaa431f344b0551f8aba15ac231551d844a3f5aa8dc5f30efd54661b5913aaa2f05140918160a74b05149d2551582860dbc3e592ea91570eb408b94fb028622ac441815685d34ca4080836d05520ba2a89d34b116a49baa88c4d30a2d543e273950d88d606229dcc12727714bae15483ad25d653eaa5dc78b2975542e3c5878914ad54262d0859f07925034a83c3c9106554161e281648aa717542158552aa071f2c34c87e4aa0302d40b154fb822e53eaa7fc5f30d6553f615483ad06de44e2a7dc3ad238d53e62dd94bca9ef23fc4ae54f5875607fc85954f38406082413688a18fae20e2174c8a105d153c61368202a9df1a7c3f24c358f161e2461a54bd8e9652f2a76c74b0e922feaa73d4e729de53b483a822d1d5953be106822304423acaa76c215042e3b22a73d4e71fd23a3410d8fcea9cf539c74582271fa953ae10682250442428aa74c215043243d2a73c211041e3a4a567d0f91dae086c8414acd959a0ef41d98ae6959b2b341da8b84876f0edc1d783bb159d5396320932c876f0edc1d583b9160d4ebe21593aea9c74b843d654e18f1a537e40f94dda50e1782315c62b0c5215baa6dc5b70a5d527e305949ea9b308541109084a9af142c4b054d58d76138c26c54d38f1a25864b085e0a9a318540cb54cf8bbe17741ed54cd8b6e4bcaa65c40b0a5953269bb925ca98f1d2c9c6c7c9271a1762a62c9130bc1530e3d594c1a4c21782a5fc7890f1630c2479c40b11e5228647a88a0a4f30dbc93c54bd92aa4c02a5dd38d24dd52e6217851108c952de038812123d95246333948b0f7a15a43b6846529221172a5ac773101952ce36e8836a3b71aac8ed54b18f920ed49c092710bb152be36e883492c3258448554ad90f622eaa55c7490f554e563c88833272a20daa54d27d0fc5529e362881ea94b0a443628714a947020c00d54a190b211ca667c083199d527e304880ca93b1f2493d549b8d12226aa4cc7cd07661762a4bc07d040d525636f94938a1e1372a48c033245d523e20385b2a91b18643bc548b909a4a22a44c6db09b1521e3a892fea90b1e54421947507861f0c41988370eda520e31392b0a903189c30585f8a7ff0ecc9ff547f8106081aa3ec1a503e9199632c86650bf151ee30894798d0617e2a3bc1a503f151d64219338a5ff1f2c97f547384e21bc2a38c66d0f8551be0eb90eaa8db443c2948f98a8d71b9437085f8a8d3051c056815e887710ec2b748f38b7e122c479852aa8cf045c940878d11f2259aa32c5ef0ef5518e30b841ea8c30d6c45ec8bd12bd517e23c84b4a8bb1cec3bd545b823e01caa2cc0790129515e19d87aaa8ab10bc26c5453824204e2a28d1c926be202a95ec5cb255a14f43a284092579513e2c8848ca89b01c409853878d4e4e1aa25c46b117d48e62ad9238884300e421054498b5e12caa23c6692691511601c94438c2e1092a20c42b252150fe2c4943d8cd21f0a9dfc5b70ae613e420593bea87719a43de5439884a184c25952c3908e4b0aa1bc167286b02ac058801aa867191c9a351db8a1e476a963c0610c8e4b1aa18c8410f221f0aa17c83b0f9e50b63c88830a85703eca14c0590261509e26480cd0e294cc62ac9330a84b1e349da54238cc617e29e6d35b11fa4f32a10c61b245d47e618191f90619507e2b68138a83b23ac488541b823a04e2a0cc42f0a2d505e34186b2a7e315fc2e686ab0a26495420993f0a82b0f3c0b052f3a5e614baa09c039084550469bb87dea7bf4f7c4b4540f898a4b7440c540d8ada05829e9c51127a5502e9ad844aa81304a43ce83cf0661501e0d6879f0c7150163ce83cf10714fde3e4929f8f124fda026c04d253d500e9af85b2a803128c04c53ff8d8a20729fec7c910314fee3e0863b08954fe62a887aaa7ef1b0c40c53f5834a02ea9f9c033005a12c29f8c4ad096211e49f7c03501294fb61e59372a7d71e641588742a7d3164440c53e7a38a02622a9c5530cf2112a9f2c5f908f61b4426c53e392ca4f8693e9380a7bf23ac0c453dd8f924f6e3c48818a7b317bc3bc53d78f9a4f563c485d8a7a710bc26d4f63814e3d8a9e8c479095d4f3e21584c6920319244808924a79b1d2432092c6a797184435853c980f202724a3c12b128d4f1e3e487dea78b1fd42d948f391c223ca9e1c8a5238d47ae2db874f23d54f0626492dd10394c6e1e8931aa77f14b48f493bd921a17829ddc4c50e1e2196432893aa773048c00d53b78f124ed63e485d8a76716bc27053b18d321c4a9d7c8f912ce132a9d6c63b0f814eae3a286970fcd1e0e23a84d88efb1e0c2f4877ca75311ac26353a78b6e1d248f5c5e123d614ba9d2c12301f1) (q (ReplayFast.packedGroup 6 0x5a2e9668505122224dc38b56898f361e5c95892951069398e28f8e6292ab1e244aa925c90370484038881a891311ac2445687861a0c0c39e8778ad0b148420285892d071e442b7519590921da440650b9a172444c107919493a721341fd49c58ab60cca4e0c9c1138a1a744e95681a98a2572b3fc5730b821d24478852e93831a7c34d89c0acfb2594b3dd27d0fbd59e61df827cacef0e5c1fc56758f22210caf1567390860f1c1fc5671880617dc2f585830a7a4a9c087877aacdf1f642d9566d8e924ec2b35c58928e946ce8d991110dfe46d2b34c7892a41599eaaf8fa905863ddab32c5b11021598e36386c3135556b6ad689caacc3100c202858708c5547ea8f91ecacbf05a40b88986acbb003400b8094acb70b0cb2cd657212a08948395657841a0864872565590fa054ab29c5830a7959462ee8521080a591e3ce9646ac9f100c20385cf0d5612d2b26cec71dda084c758564b8b0214f2b24c5890a4210143ca9647824215bab22c1290669590e1e1925ea8e31614a3856418ed2162499d563f850a41fab1ec4ef2686234c38b563b908250b2a08c5730bc14ec62e094110a5d385e28193b092af14444ab4e0f9c1e385a1acc53908490d5e1ac859506ad508e32b9422ac73189c34585f88fd30a74b1b47e18fc216343f456378d361c4a9d3c57b274d53c604194f0ac6b58746dc81031a5b58d46968d5d04423472696c20f1a5958d66b68d21042a356ab19c00f012936e66dc9633044208bc6bf56339a4208a469c44278072184c21346d998c613f462e46d38db21b4c2fc5601abfa5804af5c17102d229d258ad5eb162958c61018205001258a2410c17f104158be0d38056ac5b08242fa801a9a5b08346964db99b7235b41128d2cac5700dcad456298bce064ab0ad61502f9589e03e8202ac4b183cb11c037032558866b4822b1b49587e31681b6ac3b58746728ced0442336ab0ed61d1a42089c696561d844608b46b6561b85fe1efa70fc57d1c3d586630781f12c2f00c40c9560f83de583a482c9051245585643488869b8f17b43594da1949a29841d78aae9b3b18cc0dd4d4b82da2c126a2cd4b1a8935c61df83f09aa336746b84d4b9aa2352c0e68da09aa307240f18d509b3b36740f18dc6ac2701240238278abe757cc58a5611876a303ab07c62d2c1b01240dd560b8c6606dab04c04f036935166a28d7b03a235a25d5c5db0bbe2b4c0528baaac0f00bc03955f78c5a57dab02c0490369580e1cb83f0ac03177c4f195ff82ee2c32afec17502de177cafdc17b13d957e61d483a5073e2b9aafbc1b9002617e2afac3bb075e2bdaaf6c0432bd957ce1d68c3eabe30c5c0cf55ef8c3e192aaf6c623034157ae0b68a7cabd31f0c3df864f253557163b795c4920f241c44855e7808e02e2af2c6332451578e2c487c28aa30b5c16d901c8643078c0ee8ff6863f0c842a8831eabc3020c1328206a8e71a0c319871d09a651ca7cdd5e11f360b847fd55e185960b247b855df90924d3aaeec6cb1039576e21584ed098d57562798188a79300b49e44c93abaa320c2768c92abb30b6c1628fe4abaf575c16d82c52001575e80782cf226531fe27f84f30a0a31faaeac4e709f23212ae9c5810b9a1d9c95346d78dae10d426c51e7815a479aa01c5cf2805116622c860d00661092ae2c589021e4ab4ae28540aba303c4040801aab9f15e4ae6c5bb0bc14ffe3e693fe898b25a44b588eb122613142a385e0ab9715e42828960ab933b247f4823121e9571e33187c0ab8b1e5409087c1026e45be019860d08b2108a8b6d16f21c21c248b655c38d12570630a86b296c7190c3208b62ab7f00dc04e4973933a05dc4b94e17ab7e40347e581cf1c2d56feadf81c303b6389aadfce4d038a415aab8c93712214ef630986171019280654386431401387e27c93bc968b28243208a0096832d143208b409c1f387c0ec81cd03ca383a70fd57103be071c70f5571aae23842adecff9045a3b62addcff7045a3b5aadcc00b012d56deadb90a1202e083487955b7ab6e083c1108fdaab6f3fc410a907ca92f1a3ca4b4e999d32405c77c822321e53a66adb8ed104423a62adbc22d044e3fc2adaca2302ee2ec2ad9c5cf0d5a2042ad8c30d01e60af2ad7c017001a0272ad6c9cd0c8226f2ad5c0312b5318540c955a7939626f427789c6ab4b05b457f55a3980605dc51d55a193f205dc5a1559f936205dc4bc559d8c320642acdc08d2b35562e3a7958aab37024452e5599a02a3bdc11190f0ab2f1a3c3aa5595845642baac9d1652a563b9aac8c2671c0d563e86d90eb058e0b14161912b1f3248947fc40bf8b9a1dc405f92a6ab1b05dc509558ba652040447b88a305d955be0ff956ea05b3f8481682131fed562674e902d04563fdaac3cff91d3e08ac8175585830e0d1c8095583a4161a3cac0d1d10b6555fe1429076a98353043d6557d96fe07fc5e8557b82d22b72abcc1772aef05c44f0557580d6019400d557382d22c02ab8c1d31f8555be13f8fceaadb301462982a9185955ae0b68a52aad305b45324fd19fa255a486a820d200155a610982191fc9559e00a81109fa3422c83882251fa155968e295310129558e0bb8a22aac320fc1fc555faabe558480182df1edd558616e82db1f41557e89a8f9b05ce3feaaaed55d1d1e0834762555d842e08447f2555b9d5e) (ReplayFast.packedGroup 6 0x58a410352998e924a623bbc7770832150abcdc56b0271513e34d87e091c321e443e88e112be513aa20c4e528815e6694e9770af2f06943ce83cd06694bde2e092f6af2b05cc55a57938c8e1ea2bc8c55f0b655e3ea8a8a4eaf1b087c880578b8efa16b42cf945d0832184425657898b76530e2bd94c2af0f1b74bb8437986f229a2432c71510ca13229fcc54b27f1133e267856ea46b14f491a92aaaf0b24dc4ad56bf8a965afabc1c4e727515dd61a39774ac230eecb0844c788d6131a650cca10db61b745d44ca199421bac5d857819db2390c0618f48aeff044c8f7555180e25542bbcd77929da301abbec1212ef701c48f75779857e53b43a78cacaeef1dcc3b085f8a62b4c5412f44478afa16fc205852b0f4a111a8b5c40b22d549ae935866eaeeb190c3d4448b89d6122ab5fc8fd27f1131e27584c6996736fc6c282291bd1303665996bf1819473620291ccaee7184c304845caee31e741e68838aedf1e741e694b2aedb06940f9576b8a06024434e848caed3153447d57678cd61cbabb2c20d203d30fe3e487cb187d5d8e304866eadaf1714b6b5687861a1844b4357618e921f8a3c3c78727415d7e3b9876125395b6e3e585c52db5223e42e888eaebb10e431c575b88d6239445f854d252151962f29464aeb3457c17090109f373e6c803912d059e3e92babd46125fd32ceb5f874f19655d560de84350c661382ba9c63703755d462f885f70f425ab2b37c5f70bea101cb37574f8bd617c4337523b83e648ec0fd574d88c61c9c22f52f38aee4bcaba5c26303e95d26a8a8c28ae8f01ac0985745878e52caba1c335065a1e6415d5421807e5082ba0c71d10615cfe47c8596ae7b4ef420f46718bce17b4338573b8076065242cc69d0e2d1afe35f8858ae7300eca68563f83fe1a74b1f55b1ab620c12b9bc079016d5cd62f385e90fb15cce07982baa9c71e249ea864329c55c8e3209722ae6306d40db80530c6d5cbe34e829d01223b4ab96c087041553fe2f494feae57482c2d95729844240bab93d0dd0596432ab92c55b0aba0ccab91c29126595c8615186430e2d5c7e1fd83f10786213a5a0c6f90c862d0297bc57725ed133626685b2ae3b156c2ae8330ae371cec3ec5719886601a423157178bce17cc3bd567d8f9259f29c4c3c327115c562f385f30ef15c4e19482bca2f343948b9870322f15c46aeb8fa71eea5c3e1618f9eae1b1e7441b570b8f961f2462b567dacfa4edab84c5570b655b1639e96c4ae0f18443098542ae0b15dc2be8c86ae0711ac27386cb098a207ab80c43308c95bfe3448204adfb139caa756fb80fa0262b7cc84507f15bdeb7b83b5077a2e3ab7bcc5707622edaa63c789298d5bd63088778ade742a484282211fc55bc621b84e0addf1f3c40856ed8c8e2d52731c5db085e398ab75c08304f95ba62d784daadcf07fc84256e592a64a1494056e383fe42a2b60d6c112a55b862188638adb75b5c1b981ff2db55b7e459835cadbb0ecc4b056d78f965b5ab58d6b121795b6e45e835cadb30ed49eb52fd87864bf2b6bc37329dd4f1e3a4869f278d5b5636d87cf10624e1c40856d38d3e024424656938a225a4ab68c7cd2d9f14044b056cd8f125262a0cc46328321182b65c7c912c1515e3c59456ad93012403956c7878e0fc2b62c6190ef55b0e26e84e1085e146ab60d285276d5afe3a4874b17f9549693e88df0b8a1a7ca92551b8bce546ab5ec3c72ac157e61b58c1583fe0d724a8c95102650e8e19787a8873b0e8c1ce8c1495eb57e457a8b06ad770dec3a587e2a6834d043d6544fa89e1f92b5cc93112664a1446f85d9289f1634a2756b788d610acb4256b58ca6197c95856b39fe62b3483f4bd3ad661d2c3a48bd2ad672f643a78c70ad6342543d290c4ad5f08242f38196ad5b1014290856ead571a743894b4582f6261a500ca010c8e2d12b54c5b925995a9e4b88173130d57ee0b795faad4b15542b18132a05b40b4b528225041a4312b52d1250432420ab51ced70a5239eab50d6a10456084485a56a1a21a087c83c569f8bce17b433a40f9823603e2b17d0ef1fda08bc88655958aaa158c09a53858ab64e1202bc11f00ad39de219962e938b3a1473b82251cf50fa609089c502710f9e108959487cb43bc87c85291f190f8e1f183e707d643ea1f1d0eb07d245821efc3df07ce0f8c1f590ec87bf0f7c86f83e922ad0f7e1f283df21b95a768bf8fab0a5245aa57ac39d15e95a6e232845f0c1a48bab4cc96525d20d6ab4bc51d0b7e23eab4ac98500351ebe4bc801a8f531ea42a487aead271b7ca2a550d903e4b74a86566d8aee59b2b48c3cd0f3a04849b9568f861a0c0c39e82bc815f02bc47649919322006ab42c7890f9a1b0ca0755f586ce0a6c1f65503873e0e6452b54f382520f2c0b254cb85320d9c1f651f38b7e532a57ac399073e2bd28b6d1f322d91eae3c487aaa9d31714a8152eb82864baaa23c08329e54b3e2bc92cea3d715ec8f5492f908224ba649c3a52be931fe63f8c92a4cb1e3493241238246057a2a8c2df0aa12b3610694e8876f2b3440b83b688e7211ca234401880211ca430c40110c150462ee9684a32b0e2c8ca46178b6e50421acc61706b1479e23e91e6ab7f01f4adf54158252505248ac5dd122948961809224ad1b1f341cf93d4aa6b1b0ca9f881c89bf137c26e84372a69)))) (q (q (ReplayFast.packedGroup 6 0x2fac5ed8bcd17e62fbc2db87890f9a572c96683b312162dec94280b527b61b0c5f44b798b722de45e78bdf18022ff427c87890f9a572cb5b83b317ea02d45be4b798b7214749df8bcb17ce2f8c3c487cd09fe17844b0890b076661145bc80b517b92f965a08bf117ee28c45ef8bcb17da2f925fbc4f92a9e4efc4868bff179e28dc43a83752aa92fc65f58bf114662f345f6c7cb06ea59fa5a0c4af096a51cc3948839109d23c65f08bd114722fec2e18b412ef2301c29787cb06ea23c25a0c84b180619041f8884b18061ffc0fd84b516860a5c5f6840b2215233e9478147028a04741e081652e86013cc2e986100365ee405085b1270a04c4b82833100d60aec2f485ef0cea48a405a827110720fe41f88b4117ee2f845a18c090c8e13c49938789119e19e49f489490d861e9c601884b2ef12d065a0839297f31e947864b4190961ffc28c93f318fe2d045f18bf917fa2fbc0488e1e96832d048d958618bee003415d811130bf4e14198585d823a0f040b2928f028a5d0c02785a112a224acc2dc9ad02ee25dac16ca3d02ee30124a8c583021a25420abc143022e0eb40ab55538f9e20f492753058b9a554c982880aae770c04b9d48c98bfa188422287070c95103e3008821081e232444555c9ab9260b2b75c2052dd60822987c583261d57c60e495f0a2bf1a441045135a2be400c89f82d52269457ec2d901d0586457ac2dc2c105924042a8cc2a92a3161661b581ff2111321627a8c84b0af07fc1b582a9211161561b582a9030e3ff29f4c8e5250a4fa2c29c19b04c160663c9878f0bf2498cc0c58518db61f3cb1d584f8b121efa3bdc7812c961deac26c2ef1c960aec00a96aeb097011412381a0a01b3f9c80681cd1f893dc67b882d320215726c2595c90442088c77d55c9b0963b4c11695c8b09708bc11882251d9160b6c25982d1d1a08ccae4582d845260b2c25cff31d36089c80c58498d220812c23c6d30e5961162ea85b928953efe7df917f05b640cac21c51f0a461e02c20c79d10714fa626481890a9e4fa2c06c11d02c9392e00580091c9608227d4d80d18ba14246394fa59f4a3ea41718f70b07f04041c18e80affb1e44420943ea9f315eca7c548da91a0c1abdcc12123da01b449457998b7615ec3c493b712c259f44b387072f71198695897988cab198432a92b09cef16ecbd7494f8ed616044a74af580d239da1cec39d15e952be1e394aea9b715cca6d572d8ae65ff2b82c57b2e0947ce2ba91f2824705140914e658d265cb270ac32904c63854732820aa57b15f495e542789ee509a082c0250209559628f9564a9231614a4852c78afa4b1a9e6c5752799563e15f958ea99b15dca66539590824e52a33c5d728cd49de2729276990b142c2838c84af7b5ef425757458f22210cba2583d8e66126c396583b88ee1a52c1cc73d0f0160de28784aeb06b1cac39284b0b0671aa439a58318c321e02c17c385303960b61158e92b0571e4c3e1544f8ea2513ac14c60f2381609e0d481f8b04b1a2435858238c221e02c10c407080612d2c0fc7c90fc93d0e33481fa9cdf39bc06c8f42afa7149429182b8ade3157c26d5535903e153ca9a4c5f88ea5bc262dcc5b2fa6317a62dc50518b552be42294aeb03b1a6c3f24945a51216144a2581b8b024ab2c0cc65b0f79605e2b58334aeff01c4bbf58118cba60429b5c40b26d547e68fc81fab02b0ef49db58138b764c02c08c6510bf1523e290948eb01f086c842548da91a0c0ac06c5070a16317ac05c4b5096211d428c5809a346429c10990f8ae831ca4ba0537580ca4dd2c03c5bb24b9601635585130959600e23a84dcb0031d3ca2b57ffa3c61f92bfec5b70a555fee292852305795e4623a979109c15ebe3e5869b2f5d5fe60d38056afef11d428784b2a92711d4a4953098bb64c2220dc41b0a79525623a9494924b192c20788c91249216614e8858afeb07fc1429084afe70a1487556ab853a5aaabf8c69b2fdf0a7438b57ed8e921e9abf5c06108955fa623a850d28a9522623a850f29115f9e23a8914afa71414be957938e9e185c9309792afcb0dc461b568b8c825a2abead7d512c9316e2798c5aafc723dc43e97dea597158c08f92caa65b0a2c99657e1886a15babefc3832aa9474e8e98156ae0716e4b8157dd8c864d1abedc11b020e04cabecc6c314e15f5e3e7883d25054d4e3e7883d26424d4c4185689ad1220cabead2e906b95f4e2768c66afa3184c917417d803e180c0be57cf81e600ec0884359807a0d62a0fc55b283d24264848890a6c719049b153518f124d42be6c03b031d5f2e8e48812910b22140be439d87520e72af6c1cb2bd95f2605091dea6171dd49855321907a1f3c99057c78cf22442be2c3730fc55f0e02781baaf83184c30892a6af7f1d2ca2b48658d8e2192bdec6130d61313621693a0988b17b43584c41988214142768c4c988331042798c44af67050c3e597b2af770f0cb7c57b991fa1e9abc9c3472f255ede34491d091df4edc47792f6af6b1a6c8d157b3876207fc1b9869b06ba22f43f257b18d2e593410f822b20e5513e1c2944eaf5f0dcc3f257ad830e401abd5c36307e15ea64ae891325995e9e49b8710adbf5b7c48557a5808e006aa55c57729555e8e1b48a62a86715f4a1957a185f607caa1cd439095d5e7e035979d821604c2b14c03700fa) (q (ReplayFast.packedGroup 6 0x1b2c9e058dd8f9a2072b69c46b2da54fa69f48616a9a715cc2db94d2898b13d436593df103e163426255db8af613b4c6d95db11ca23ac48589690bc216349ea58db8af61e242c8858b12c163664548324a71b1d243c4938cb1af359c6b183131a854fae3e893eaa9df17241c494eeb1ab0eccc3558d3a6f21f92c0dc76f3035634633698bc8917171c047848ab19f16c40af58cd8b9a16cabc8c5cf2f214c0e981815291e715f43a488f2b19701ac09b5505823a5412528c17714a163262838960b18f00c409858c58766630e4b298c1a5d261aa615ca5102ee30aa089c11302691b9e1e385890dcd09cebf4827323bd62fe1d986cb0f9a132ac5ec58508c9415680490550382437ab9dc6192e7562ee2b78451027162e659d817713ed62de0d089070c9162d68d490a904a24192c59c3d1016a20e42d685b109c215ac0b3521b858e486a979c74f25e562c62e0874924e55dbe422976eb0731e542c4934d0f7e182cc1c57d3afa646fc3a085b2b15f01c48f658538512614ac56c11b020e4a4ac55d43504d2545ac54c04f04ca06d2ac0d20b0d1256029bdc64326f5629e1c5884907f55afe161914ead770124b0353c3823a057a432c0a710c94bb63e5874b06f60d14154878b25da163cb5d94bd12a6152c9e152ed8f160d6c97696bf116d629614c8295053a2d7288fc677223d591e06580c51be933162ee96468097047c0254cb1843e3f3a622c5e5188931beb8a93ca97a72f4c63e8c6f0ea22f5a606ce0301ae39aa605cc0d198a302c3a88cb0b147048408e83d2a597128c35a501982364b2a266c15b09993f56c248e0710612b367ea94eb159a41d27eacfe92032084c7ea46298b02173431453778e924e049bb92f6a8b70234a2d58a1a2c2407c0e19064b13f01c499f589d828e057ac4dc09b0b9e4712c4cc00b0579625e1e082bcb12b46ac3d2919eaeb3076c0e78fc69f4b128c04d49179f4a245cbac589385c63feac48c2cd2269623ec4782c705ba3ff2c47d00705a244b2c46ca21311705a456854b58d4e52d2c44c6d128a9621eaf1860b2cd5486e1a7921b05594f7e36580a727be2062c42c78917e147f63ca8330a3f30484198463180d647e20d3c065034e015c13e863123f947e6085818b23f160762e483893039620e9459399005e0442c40d27129d10fce1e283f2b0ff0eccc3488b5293161f69749868b0f72f949664be9879204749cd8be902c961e61e283f089f315e427c96d730ef478caa7587587820fc2c39d3ff17c72f8c4b2547597be0592373c843106e51d441987c30dce182c9585871877e0fe2c37c7cd075e5a66154969924dd61b61e483f0b0d705041b88c14b0d31f2c1b98c14b0cf1f2c1ba814106b5619687583ef21bd618e927980d8b6250525a1cb433019617602a81b8b08b24643ea963aa9f31e2ca7c54618f9651843f157578f960aa41b79756a7d34fa44854629901e1ef43df862926bd60b608f806723d92306460926eae8f469480f821921515c1e96f92b4acab1aa42fc55ff8c121ef2afdc4e72a9e611448555eb8f2220da955d7070a864aac254857f2825551e3068424a007025403d815e85c30b847d0c16f2bd50b8617081752bfd0b86afd89e28597003c004807285930b2c170954705c60b247d042e5947205c44ee42cbacaa0b2c80e82d31ff90b2e16582e5200559567b78f73059a3ddaaa3c2e11f3a0b447d742e185ce0b84167913e855b1cdc15653c9aa8e4f2422f55018b0e473400d806708bd53b61e29500a78b4f145ba54c187925582a56c90b250a4ffaa39d2d528b752b40a953f5808e549a9e2c17714154efe09a945b02614ace0ba817717a93e8e7d182db059e44da7d1cfab05863e8a890d1212832146a930ce57088646428a2c43108c544862c2851aa0cf004400a80ba9c3f595447b4c7f81e20522600c6c327d12ffe2e385c919352ff62bd94c097ef27e447e97dc97eb07ec0fa804903792f1e3c4878b178d0146028855b17d604741e481610b42545cab08bdd270a0034b38811097e70f24b7c4b4397ba0582028cbeb305a00f408e83c902c25584959884500a22d0c51d8977147e28e45158a370b761e2c3a48bf11462161c5ee4bf18af6190496692610f4d2d0e1e4956116862fbe0bb8c0696872fac1e4956100a21df4c16803d023a05842d888391cb2545c15a881702ee2f145fd94ed16861e2c9c083ab12b2419c8a288fd062652aa5f6c95d1226185a028c11d079205842d888390b56168492b95170bbe160c4a8856f239a01425f5c11d10861e449594be9a5662f9e2ad8bdc97cb24345f1d27d1ced2d0e08e81610b621684a8b8c09135a28e45bf956117be50d4a578c07180a254460194ed17f64e042bb895d12b223d447e92f72fba03ecba38b4297bf16245eec139026a011c01795d097b700c45e7c60f03292f361c983f4979705dc5204b7da5d20d5a5bdc08304052de6292851f022123c640493c4919f44843d2912a807b0f041fc928f028a04741e0814702ca5d0c027985d30c2006c467802f283e0cc415d85ef0bd204e42b88559007a00ec01a80fb2f7216bc2d08b7911e219bc38f86750e5613649fa4b79a51e04741e08147028a0594ba1804f30ba618400d88cf005e507c09c8571007a00d407d97b90b6216bc09e85a117ca20fc4258b7916f612d43ff83f096f7) (ReplayFast.packedGroup 6 0x474969842d170e2e3c5db93e3144110b6c6481770af628a45098a110f9a0cec9a889a10c8262bc50c431b92be0f041e283c9072e2e4c5da8bbf177230d43e6857b0a1625842de8a26822b00141e083c507920e5c08a8b9317762efc5c5811d2526043c513993f170504561e083c507920e5c08a8b9117122ef49699950822b574c20187671092173492c87bd283e1e3c3c9860d28a245ba02fc95f078a56d2002c95f078a56d41e283c9000a65345db4005800a286c3e683c507820e5c285817700b7287ca698a12800b00141e083c5170e2e3c5da8bb3314e2dfc154811d0b124a4ca0d92a5005e28840888015011a0a7404a8ec4800b0f1402d800531922e3a02dc57b0aee2eba002c3c5000a2ebc0bb8a1e800b0e5c9eb896b1226259c47e83c1078a016c30b80050b86288202dc50b0a122e1c5d097dd023a62bc59d40058a3a0e5c9eb896b1226259c9ad88fd12ca4ba44b487cd0f12175c1e083c50bc22e1c4d389a52fba047459d98af14422e840a0864125a223ec3d3874d0e8e016c236868100ee10b447c844b022a046418d805f000a4e8443086c90c4910b6215842d294111b60a0837106b9016e4b3935b12ca47a48f9936b088e11bc23680fd01fe016c62657ed8aea1904bf65427a84e4d0aca8ca25327e2e02ca7ce372d330344702553780f254dca9353ab9d8e3a441068eb092bf0f144af8b8f14370f14c64495f823a257c1e083c507920e5c50d8b87176e2ecc51087cd02824eac5d7994f176a0dd4b4c92f916fd653e1cb8b8727562ebc96993e3b27e2dfa9d5c2e916fe4aecc878bb4a5774edc3a493e2943704741e083c507920e5c9d592f902ee28945148975143e15eca8587cd0b6e258427a85070a02287450c8a1b23be60b42c3933f015a04d401792baa5f3043c97c53aba756212cca7994ca7570e5cca693ab07f5653eac6926f12ca49f40bb8a25144e604c508594d82ee28a29d5d58d0f9a0d8c3c68177144a28442bd833b2d3261942c780e912c1257e4af89d3078a4eacc64c17714294eae1e293ab02ee632450883c50782284c426811d0b1204e49369919005e063c4fb83393293061cca3c2951fcd63261c58a26a75705dc42683c1078a0f241cb85bb0f9649b49d582ff021e28a450987bd143e1e343338573319228629d5c3c5078205dc50983c9078a05dc9368363109a0e5c5148589023a04e43e5926f12ca49f4c0387450f7a50ec3339607008e057c508813d2d31257e42683c1078a0f241cb8b87171e2edc3e6878d328e0fec1b1838b14422ed42e4808d329221cc43e928512be132c35d93ab0cd2199cb0f8b3b052a04742c492930272042c17d82cb012a652e7518ec703863a32ca4c1410b92054c07d926cb28f0f241e28bb7171e1f344d483c1170e21341cb8b7f023a4a4c1fd80fb06c628840a092d5117621ecca38bb532222ebc2e1808d02a5651e3ed8392aa4719a439653ab8f7a4eac39654e3b0ce0d743f282a7060e26ae07d89a3843e054a4d0ca29144627dc3e694e2933f26844d189ab12ea64fc4cf486382fe188c4314195aa460652ca2d5d71f4d650e0ea904cb283173c984593f82821f341b69698b27b212cc8a593b8a0a185ac9cc4f327d31b0c9f45937803650d4c4e59358c824d42a9fc42b09de1b0ca9f93daa92b02d4a4a59338386438a9f5c76127d550f63ca943cb26316bc256592f8012065a2a0c10f0a8153363a7878b06765332c0dc677222154d6087981aa8c74a1447286c309ee54d220fd463083e18343de592d823a5da603891d4a81f1f243c484e908d64fdc3619769281d53dea7b94e8b257254ca745769aed22592c94c78d103d5c361e7970c91e7023c4795543aa86488ac93c5690f1e4f92c92c7950add4d2e3c687cd269622d426559238666066413051db8b9e476ac90c12105f20ccac8fc121027261c4925591d823e04e2327c7930c9e1f0ac8dc3bf249551ee17e959ca08f1e4c3c7947a9f93411c7f781c91f91411e0e181d5208d51ee39a947b0e656466a1f943b0cd21e4c9128bf4b22f0f141fc4e478fa2391ca7f591587820fe2c89c5ef0f3e0aec19859118b9a16043b392c285d31d3c19d82e8b21f0e2c97858338d9e1a5232ec65d306519563c885850caa1f0ac86d05703b24102c85d7591c45413e187819b06720aa4b05904ea9071e44af59483106561163c898452bc51b9e3c886e6b213410c79f824f20e949de2059276ac171774b0597310b5250b2a06c3c9295e4a8c2d8940cb20f06dcb05879b2569541e0b281630ada16c4a835609836e58240da85f1000e049ac82c5830bbe0474a8289512ea250d2c81c8b711520c7aa47c01700320524a4759018a22515294bc399252d4a862e687cf254163fe30487190d6147fe26d86f68c971884325890723fd63f62c192a6924f172caa24869924e21a403158fb8c4262da3c0c5f30f0163e640297170d6d63de0468091152963d62f986b68a6724fc17e98f10f021dec2999542b1e70bbc8ec58f185fa488ac77c1eb026163b6a1a8920b1d75e7c00d58e9a41e150260ac367182900f601e83c117bf4acc51c403d825226b40b0816514724acc5ef803cb1cf21341fc5545807e551201ec03d18096396a0a85b12809638e9dc856e8ce71e542c4934d0ce61efac70c79d06695be61e396f8b1bf10ac27884c8a783))) (q (ReplayFast.packedGroup 6 0x4c41f94c12d7a266437889a901821b1c0548f6891ff261c2fa805f13962e4426489830be21bb44e887cd0d864a7c4b2896923d224dc99489ad071623ccba795ad06e24672479c4f702d24dec4cc989f13391ebea608dde8b331e24293c57b0f9a5b7202fcb91099217dc00c805f130e34142cc85df023a274429382bd13625d441d7858313924aec4e7884b177223ca293cd05023a149c02f89bf130e2e442648403001a101c00b83c1251e4a349b281650b62212c7b889cf13924ddc07d88fe80bf34144c184f50a4e2e44264811d0b32017c9cd816511e616842d8884b02ee59c44eb857b080600342038019002e004c4c08985131e26342db878912c24e9c1d780fb0f5e23fe9c28335012a2d0202fcb91023a177c2648983072e017c1e080a72ea2161c0bb897f2bb6263a479d3651721166600b8013108a23ca293c5270b0e260c2358b910992175468285df17c6265c2d0813d2ce223fc2bd81770b322614b4b890d2df923fe4c389cf1392171c3e587490a3a23fc4ae938097c72e4442594f6932f265c4cdc3c9273516663e687cb131e53044c64527acbe34144c18b9108fe14542cc8527002e004c08e899b322e02ea4cdc4eb02ca017c0538f6491e70f24a0680bb2a0d165ea608d048a4f212c42289d70a4e11fc2e885bf0aee147423585d50a4213ac47985df2cde04f447f85972bf6257493a898725ae273a2cccb910992266c2c1965f17c6212c42296710b3216844cb8d0497c7266c5c884c917c6160c68294f7972213242ef811d29825d441e0936497c7266cb38858317c616842cc9509132d266e4e481771309265e947936891e725c44cb88f31335534e0cd827f20693f7e852908104423f7a7ecd09f20f608847ec44c58f12636c2625299a9a64a62a6bc7491bb5534e19794aa938305d44e054a18a3250e2a47c1292f2d509e2798be52b9d4e863e585d508d653da9b4c11d2ea12d165a289c0a54742a487d8213234930561cd8c149ee3172cb384c35986a27027a7c521080a160c6624f4d8e9252ac19793809e5b15ec2dd8de797ca17826efc7cf291d376e3f1927d26d1342627b857d0c8210aca134bbd879e04a40b24bb9930617d400b85f1002600141e280a70d961bdc05d81bd17712e4eb2f899893232e4caaf82c705a23dc24afd0f706aa435a264cb911a0a2fac00c85f713220c3c15e89830bea005c2f88013099221349b2991712be06f405d86f7014e2ee4365899f933e27425dccf4d1e9e0c4c79644c9972234145f58991130613244e589d1130e1f341d7951328c626b44a998a7303a273a264cbeb0992267e0bb898e899313240bb898889930ebc3e684f50b12177c08e96ad0f0a2fac5dc830f0806003400c801700261b0c5de896112d205dc2a3857311d65a542648b9f0142029ca82899e9a0b597c5f1c99902ee25c25c1cb831fd63f5c1088e94977f44d45d59893311d2eae89a82d9311d2e465f189c1937626560bb897c932316245f18991137626bc5c88171132926462c489830bea148420280170be2004c95189c113223314b24879517220efc9b880b904161bdc5df8519175613d4ad34bbf80e219b4b304bab9bbe34146af966304aa2eaa4c8c983001a17d400c80170be2004c4d884f51a1229440b8899117d604741e280050dda62bc05d9663177d34260068019002e004c4268171132249b41e2991893834a8cacf85891306100c00684070bea17dc2908019080a005c2f885eb0026048466296490f2a2e4419883350b3202e415d81a52bbe1bdc04a93710d6212d428b89c11bce342425e8ddaa6e32134a1f5365802e004c08e991701760592951d36513624a8c9d05365801a006400b801326e24e849b253e3908657aa9d0c00d0bee00642f581212c921e5419882bb032658d4178928aa6e3003400c801700264a8c9b2c1770f5d4a8e2fb80190be2004c09096490f2a4a2c1df81b906660aec17882f52c692eee42685890f2a4a2cc8f992125892ee65dc89870b92170c5dd528786ea53a25dcc5bb177140461c983fa9ec7050c0a0897098d74c8c9494c4dacba593a4ebc7cd0f96275a5f1cbe3186b05d44c342a1867a0a841f64beda50e185a5dcc5bd0b6e2ee25f1c17916892f6e08e9410977f14647b14bbd8f9a1b0c40e4bbb8806273cae989c89773100c0068019002e004cb4a95d313192eb63c8884125452e7e3b785418b0615025c9d55f2cce0b141679010938f07c45ed4983930605dc4e34b918f2a177c09496ac971716a42d1856e971315e49b24b839706088c10b907697073b2c1068eb496631a24af04a1b814a2eb24fbc5a12cc9269e0b68b30934b2edc1cd8c56934331ac3638b9e90c3173495347478c2217e2364c7950f3a2152312d205255111be8f6858726e110b617796ae8637031c7b0405b8b762fb4a434005800a257c1e083c507920e5c02d8b87171e2edc18d8bb080b70f141e4994d078a257c02d956286472f8c937405b800a0e5c1e283c131921f2c2dd805f0a1605dc5098a2500b61e3493789612b96259c2a58a1911520474949810f315e28444fb82a906720c8a02fc00507820f141e4839700be10b4c64994d0f9616ec2bd878929ad11b60879254885b0e5c5c38b8f176e0c6e51094250b9204564b2927d2f5d00164af83c52b6a001408a831b12be0f041e283c9072e) (q (ReplayFast.packedGroup 6 0x7ac925419f83920c4c311819e99f735346aa82fd1a35337e67d8cdf01ba3562a6ec5230a4a0aeaa67c5630aaa07ac09b54918a3e157c2aa846308ca1274a1054878ac6155409c54798c42612aa36c2492bd950a63139428881f110c20754298a461484304947899f7158c2aa81391ab2503c0688cfaa4ff00d45bc4257900a49fa0cec04504ae0672a07c02d0a42149403c97a4a81b1554b8453f7841e3bea9e3c22904263acc49f8e78a7674ecc9e38ead043a3b229e3c233043e41d29d9ced320fe086c87a53abaf6259341089094a74f5ec48724e9b9d36088c11582111fb93a6e7458e9b041a3af2745c213044a3a2a9d0c223045634da9b7c2dd2d7d4b9e23a9438a4ff1844c2146ef8bca179c3774c838a0e142c64151358026005c05b4faf8aea4b9a640c58700e249fa48bc5030a1632022a8c91726de15447b982dd1f5d2efe5df988f22692efec488bbea6df245c2a882d505b23dda1ecc3d907a54dae42a88530f6e204a9b2d6a31d994d4e9d593531fce08447e953538446085c839534b8b7615eca6e93dc93534a149ee4975935205dc4ba440f8042103a82bc7c92f3113ee27d9056a68731349a94cc581ca3312734c5c51cd14b761d7934aa5af1f5cc19529f80ca5fe291fc12131c148b63c898868c0f0ceca7c402b8c0e00aa216ce4b0859486e34198fea3af11ecc444e4b85de392a837c26b0de92ffe2de8bfe929f172c4a7506d84ca48a42f695e0928b522c4a250578aee4daa824c5c5278d40c641e96d489d313a4b5b5027909a5242457c5032d5521662818858910b15dcc0044118b9e60121d4c5c1290d0d3e1d4961080031e942ff921b069e000444288ae805700ac208500d90324b74c6f4fcb8e2a55c430b4fc5a99e06f4029922c9ed318b40f7991b2c1d3d9e0d983349e9f00b4a2c4f2d805a068a795d47b31d13c962c488569d530f5400283da84e309c4af24e2785e603dc903441b8b96106a33ad46d225501be713806f038e06fc75483ef17c639fc10485e70bda19d278bd00f04563a42754c3f9078a3a9e5bd8203028e4f0a726c6fd1855389e03781bf2c620f14c638e7e9c43393471091d703c607847134e219c9a388482081e520ad39367538ea9039607347264ea99d4e38d40e990e29d4f07240e881cf1c7d071e75381c7201a07240e88ff09d4f3a9cc8681d503ba4122753cfc51f86078c7e541c78382071cc99496f930625ba73fd51717c658b410180130162049a6f3c689247d1e062f3878097c7002400b8083024d216e0c8818f0bce216a4decb7b0406051c0b1406f937a2f8c5bd80832a2e02c4b1682090bce379c2f6806f1cfd3a1e3c695ca9cff5e7c1c9406f87f2212442598c703e607d4037866e9cfb39fc74382c71cf939ce2b185b29cd313acb694de797c6020c10486890bda179c4de951716f602c4b1680b529e2482c6f3811d273619d40988ddf0b421cbc0168033096a145233ac11d24da377c33a4de797c6020c10485f3137a545c5bd80b12c5a457ca78811d24da04d42ad883907f2213c098838b0ff600c4ad08991066a0ada6efc5871b9301b40994cc581c6035c7674be3937a177c0b185a10b5616c40a3958304fa080a5dccf11237208c481349bd800a0f141f78b7b1c0e26f45dc906f04963cba5dcc249048e3da2585cb0b20da092c7954b0b8492091c7b349d78456275c12482471ce5275e754824b1cd126f68268f4904b244a24c1c983044a08c44cecea31daa096473549839306265e825912304b23d124c1c2231d4e092478b496f91fe3f34124903091ff3f0c7fa82591e4923ce094974291b32c4c585874916211ebe37598b28f0f1bac08e83d1016a62cc0b3856927651bc62c4941a8d8315cc93d40c18182273a35ec4030e8a1d2c3a489770a822612357c16d1369162e47489672a7d11c617a82f70a850176238805d1369139e27385b90a92153c2f0941d252114ae0f181dd1c21132638e871b1e22031c88c44bf8d861e3440c447180ba05dc4bd41898b96592a02ec05d099202a64e681771315017e2798de680bb02a402e898309922e4402f8989031226342798f2c831313cc2bd84711216178430b85b50b1a162cb2f898507fa25c44c785df0d864a7cb428969085623ac4bf81890afe028408e816507825d42238d28501fa263ca60840dacbe25c21fec5dd0f5d03f63e6929e815305dc02ec05f172213244c185d51396261c0a080a9139e1f2c2e483750de2274447986c10d7a1b1c4d483c70d5e272428e85770e924ddc9c080fb01fa03fc4a9895d12b249f445f88d711ea23f423884bb097e14ac02e89b10f164dbc6ed88d9133a5dfcad6405d8aee25bc1fe8521080a3314b488587133a56b44de93430f4e103402e87868d5f273c4e585f50bd63d3c7b89671136226fc35785a127421a649cd8dc9075a2662479c9870152273c1ba85c90f96050402f89cb0992260c2ea88f313923dc44df84e92eb664aa479c9870152273c02f89cb0992260c2bb874926ee4e0407d895d12b6235c49b88f32b5a569c4de942926851bc64e785d527ee503c4b289bf24fa3dc43f180c18e922722054c05f1396261c5c88983080602a44e888ff0f9a1b0c94f89c912ce25a42c192d30b9a23f49ad88eb126e4a9c4d687452a265dd44d8899d1a1252dc4de40a99396260c2fa80170be2) (ReplayFast.packedGroup 6 0x2d9e1bc816b82f205ac56e4905919620bc5b846498bfa19f432489050d991d1e31b8fc48c4301143108247316d0dee41391aa86f32d9c1bc837b0f9e0f741c78747068a33348ab47478f9e0f741c7837916ce2f3c6638cf90faa16c4a0a82b714ce1d1c5294cf98faa16c4a0a82b706f61f5c3e3817919f24e6c41783d11766314c616956d066e4b5489e8673320533e61bd8345199a0f7a669c5b1273633364139160998f0f741704bcf86f20dec3e783dd071e1f540ba8bcf198e333446582b7252e293c0b989de999b5a9c1ee837906f61f3c1c787d5104e20bc31582b7199a05cc8a082a913bd33361bd8a4f19930aa48a04cc793c205cc5314bcf82ea2f3c0bd8a62979f05ec3ea85b1282a0adc0ba83790f9e0f741c78747149d2dc62ee96490c552dbe2c1923496d717240a0930327012d9e1cb87cf07ba0e3c1ef4b619cb2419248fc5b127351dee48f86190ef52d2e01d8bce91971f542c485218242497cb99813486f314841bc88ca958b20bc412918a91971f3c4654923a086096487b48cb82f205ac594488faf7a1ad21bcc52106f21f3c0bc8c5486f314840bc85210faa16c4a0a82b70f9e0de41ee838f111e0aa4617488f8b6250543e7888f185d22764138160911f1f5c3e787c7066e0e6496a9139116e20bc1e888a9227a0c7c5da867384b209447a5947f211114863e7837907ba0e3c3ea8a690ce60adc52a83370a4119cec0687cf2f2a27ca315c7d50fae16a42ee81210b124d3432a9845284618ac339488d83a643ca1bcc36506f10e061c08369145920560e18d1e8e8f0cdc1b48521855244b225ec26916f50ab615686ff0e163772156cde50e0a37620cec26516f5041640293ca8007000c082819d0422337c11193a12abe1a241568609069a1d1c69884bd0ca614823a3c51f08b2036466344bd869a1824344808b0812223425e85218e8e1ac225ec5a70abe166c393865109b234cc2578b6916ca13b45b042ad8422337c00193a10d12067411185230a42157c2b082ad097a17e431c906d018e33e225ec2230006084466f819d020a4e8415684bd1a6234ec69a87031a1a147c3088d3d0a522dbc3548b67012628123a3c7ff1a8112f63448d3b0b5616a42d385230a42147c2af85610ac6184c2fc863920da138467c824b0e8e06cc13188391a5e059c40a84bd1a66126c666922e902b2d2c5b583bb15891d1e8368cf90a3e487459c97d1097a126c69942ad8006084466f82ad27410f86022888e855b0f8434485230a420ab43a3830887c3148c29296ff28fa0af2156c1f503525bfa001c19d0422337c2af8561113a000c15683e11116533c31c42ad8006089c1f08615032600c406c8cca800722740ce821119be157c2b082fd0456000c1568689111633ec46542ad99923782001c22b0aaa227417e85610f82084466f81050a3e000c9078b711196008e68b8de90a523742001c22b05fa148c1088cdf309a22740ce82bf19fe378468b8de51b2237a46d180ef0e6e17fc0118923111220541568003061e354c66781eb1a0e030c6694cff913a15841088cdf033a157c344888b19f718e40d48204999337a43d28da2913b5864b52419f8492067a1f0c22719a107661898c2a820b04140e4822b1b4604140e581c1039206fc69395ab199104160ec81bf0422337c2918d0f07c20614113822b241e353467d8d531a9e613434486151a8e04146a443e183b2346c0ea8d4883b3084466f83e103b218b49d0834d8a4614841a6488d88fe12142438d331a6e1c9c344924083b30f840ec94f71a6907660ea81d91b3d0f860df821119be0f844458227111a3564024826303762274668c22b1b6d227629185610ac66134198488d8422337c1f0888b111a08ac669488d8422337c1f0888b03c208ac6d144538b4e147c2cd9421242e114c259488b8a46148434486150bf10f8631683e103c207946cf43e18c5a0f8466881e319910f862f281bf2c2d0d363449334863b0734a3c419d863a06741118d26863b084466f868f07c2067415f85231a26367c1a68d9b044e3664c2682fd29e256446c48da719fe3524077831d039a51e490a82ac869b08441a68cde833b084466f819d069b09ac703419d8422337ca40822b044e148c290819d05fa18646db8e070da653e46e1419d8422337c347948107c253c41158227057e15842aa8d570f820724681819d06990f8629185210c4e183c2fc419d9a06148c1f0888d1b6e341c68b8de9309a06746c8888b01de2274156488d911a1e946df959f1bd52236a148db32b3e378a1f0cdcd1b961e94a148dc4869b15842b18199066a0afc446834d05360f84615871b1b95340e2918313062e36acc268d8e869b15842b18199066a072415f85230a422d3c1a6818d115a17e4444861d2b06612c681488d8392342c6e783e1062e06741a688b11119355e6ab9509060d355eac88d571aa6567e38d87ff2935560e12295f0aa0f15842b19506aac7003c37a54818422337c34794f12ac654241849591290207d40e382232742560c67c82471a35560e68d85230a4215842b182f3100a1844691833327961b4c1898b32aac7084466f95090605557e11182271a55520629185212901542629185250ac2158c70382bd2a0f099c1358334a9f31a0c30887f70d6153de0f18d268047187c0f187a500451f1631987c49ab3))))) (q (q (q (ReplayFast.packedGroup 6 0x18aa1d4c17300b619543ef83f70d5e0e1c2e485b10f8e1d2c3f1899b0b0614841d446af82da1aba453c40500ba44d436d84e087ef016c0b683f68fbf195402d817302da1f7a1fbc8a70faa264c1fb47df8b621f1c360899b15fd1abe2d8899b1609195602d85b10ca910360b5840d0d5e2f243ef8beb15ad1f7e02d86af02da2f42357c16b00b624e43ef805b12721abc49c805b02da10343ea87d72cea162437385212846587c5c78c1116aa0ce49aa4939881a05ac44e8c3717d62c02306c60d0ed61eea44ec17700b510360b9805b0b9205ac2d887c7081a30ec5e4874b070e1f8c4ac88fd0fbe2bdc61b857b2f7e505460747df82da30da206c05b0b62103432acbd1133605b456b440d82e6016c2d8840d0c57266cab9440d8faa1f3c2d8859f133610344ae83a911ea0f0c92f973316de352c99495a4881b0e1c2e487c70fc61d2c6a543a992b223f46a5857b2f7e02e60b68ae680b705cc3e3862b00b628b453185bb075229942068a670e9615ec05c8a430f160ceca2b86552986250c383967a81731f7c02d8a2d02e618ac53183a914ca1034533874b0b62266c4f087d50f9e1f1c2d4859f0f3a0f0c090925f23b25ccc008801516de1df444e8a5b0b0e4e0cbbe8a5f017227f405283471ea122763a585bb0c824b348bb8fb7121a0b5ca5447df80b628b40b9862b14c60ea420687d50f8e18ec32a8a43078648fc92f97330a4204c42c381ef0ced1956533857b0e9616ec3c583851bb510364bd87d50fae59d4421922d0dce508ca418a1513fa57dc1e18a4303360ce482d43a992f61f541d48a6707ef2464b3a43a987525eec52143a98af61d2c42285bb0f8e1e2c19d94572f1224b44a184e306c649f43ef869707ee20bc398405b8c5605cc3ea85b10f8e24e402d82b713360ea42068655113a2d9c4ef8a531856050cc09895311662dc450983b12bf12dc642287cf078e2f325b3c60714a305c44f846558faa59d432a88430b1259d43ea87d70dce508c48c8a231412413c5284655930e246455843a98b6218ac4cd87d500b60adc49c81730fae1f1c1d48b672cd659d42c4884327c61d141cb83c70caa261c5278a212846413c503465586de16eca94895d12264b345b8975712f219545234b7182863d8c32a89e496cf0dbc44e8b670552181c4f88143075a0d6c45989531ced2d9e44e817113bd2276559978f13d90ea6412882f07f218aa02dc62b07861e7449c81730faa16b41fc81210a42232c41283310ab215c42c385832e6604c402c889d00b62acc5538a85075225649e684e309de136454e405b8b762d9c02d85e11556243493e981296cf138c28284f309b22a0244ec62b07861e740908331054e14842c185870ab20fe44228825119616c4a0a830f02e624e41b787cf0b5a27bc5588aa918162a1c0a185bb00b6518427184ed0762136444e4b13affe17824afd27d2dad24e62d8862b13360b92290c7d507861482455cab3068e281a315c17302d616c452c8a2f0c5629e449c882712be2914a8a88aa92bf24e44af882724bd257e3ea85b1056e5054170493982d628bc0b9862b14f21d2c52c836f0f9e0e3c3ea859f12725ccc5b7877d235524e60b58a2f14b21f3c0b989390552291492f83cf05c124e65178a5906de0e3c8a0462b82d625f449c895f07031e443ea87cf0bba0adcc1c83810c55257e49c816b145e05cc52c836f0f9e0e3c589882f24be257a589c93902d628bc0b98a5906de25f43e7838f0c56257e6648a44927305ac517817314b21f3c1c785b1104e24e43ea88cb056d24e692f8a4529fa22ae9cd89e2914f210c1e487cf179921fec3e887e913b2a7c525976f14390d868f187de82f35f0449c41738f9e05e44c68a6902d629ec0b987d50fae16c43e3899b13e622741cb8827078620bc1e382b714aa289c1b08abf2cea1624a11904f14190d861548143115653ec97588a706c64ba41b082550482257a44ec16b0f9e05e453d889d07f12b8e3ea95eb2cea48b4b1c489d82f21f3c0b58a7b2f56227248fc2a9067644ba44ec7cf02f205ac53d8ab510862afc2bd8845157616c44cd89f314d205cc3ea87c70b3e4bac52a812124be5ccc5b78aad0b6e1d3c09a81310b0e016454586410a0a2fc4966854f2816243a0bcc5b115c6266c571811d0b6222740b9816b0f9e30f41b6838f15c604740bc87d50fae1f1c2d485dd2e1a0adc60e82a9227a247c1cb882d07a204ec5ce8673116e41444548747063e162419d8c7c923f247c571c17702d21f3c59449398e5a1836306860b254d0e062d8859f0b0249643e18627127105e64178179104a0fe21bcc57b0ae632d20bcc82f02d61f3c2d8817927362c4a0bcc16b0f9e05b463b41738f9e16c40bc817327362b8a0b9c7cf02e628fa0bcc7cf147e05ac5ec83c915c61f3c0b9c16d180d05ae3e7837902d628fc0bc8c0682d716c45b3816b104e4e6a0b5c7cf07ba0e3c1bc838116e205ac5b38173178205e45084bc196ce16c4562c3d1273505ce5bf8bd1178a0f441cc918a82d72dc41bc83810f9e0f741c7817302d616c49cd811d17822b1411d87d70b62331a0b9c7cf07ba0e3c1bc838116e22f04562823b0fae16c451c8173023a2f3c663c8272352057ca3f90a9048643ea5e7c3791472247c0b9c17313b92f061cd83a117812dc62d8941516cf0de45b3816f13b9) (ReplayFast.packedGroup 6 0x4e748af42cf9e963d447c582cf21953d4616d82c31f113d2e7f395d91ed93cae00a800b012934be6978eca9e07440410c90769dcf0024ab34e95858e348a716ce9f1ff208447f14df18456359a6f5cf171fcd37a6115900e85cf3efc17382dd05be3de2173cfab05ce404a6f2c5e70bd24e741044de383fe0eccabf4de1845640826eed7c304ed3746307893e9b1f363c86f4dcf8eb21d9433498469b9b3734810820d215d3736109951c9b9746b410990ac9b8f18649134dc5a416027e04f82029b3f437c8b282252011366e1d983b513b5363e88282c7219d355eac79099041a084c108901322fa54ac7784d4f8062063a6a5cb9d1a9316249624d47856e0ad42f980150411350610c8f929a77595c8394d359f063dec1128f6a9a6734cc112822b1be134ce70c82231bfd34c607380cd1cdd34be78182251d29346eac3822504463c6a68bc5e527b1344e3c58bf09a1718b49258d0a9a1f0f0c91f4d0b82424e648f686769a0f1e74094833531ca09c40b24d03821e04c267fc047017a02ec0a3939a8e731f5439c883899f718dc9254bed97da4ffa5b1cb6316e533e600a95b899a700ecc634ccdae76271c3de4cc98bde38b25abc9310e252d462bd9456968f142cb404b3d8282518259ad51702520594479991324512cce5a38b33166a0ebc59e4b47968e0ecc1d58b50968f2d1c1dc8b56998f05dc50648338f22016c4194cb58b9e602a63ec0a7278130ee9378375310130e608e94752735303e19d936c979f303c5e78ac6983b4ba4c3343098b060c2260bc3732a51303e0aa816917a5302e9da896517cb49f4c0e47e7b0d21a6c45989530fcd0c261838f2b06112f4e5038bcf82e205dc4ec4bcd8b96517a5e0c4d909b61aec05091d309952e7615b8e5f0e7e613a5c6c7cf107620425b8c5bb305d2dbeaba813096cf1d14c034b11800a4e6a27dd42b09f52c1674d8ff320fe085c7694affa6a655649d34ae78c82142438a4ae39dc6401410b908e95c3424c8b2821f1dcd2b7e16182c720652b6eb5e820495b34744b95400183ba000256bcad715b23f5c10f8e9495b308c410c8eb495af3c0c8108217215d2b2e8e2924893671ab425a49af935e26cc86c82c31fed26ce16e82c71fc926be8748fe705a2432a4c9d0d121c20b1c88b49398b0a1e44420938e850f0a1c1f6491982520f2ca1b49058ac21a3495c48cb909a50ec82387c2913b508c3de487fa3ca47ca416c589269d1f8e04180ba8fbf17946e3477b8b9e12ca159c2b30e851b062c0856e8d5f05ec50b46558b9e12ba2c9c615127d12362c9859531a61232290c6b5237110363ea87d7253a54b21fbc8b306bd0ea61c983f087031f543eb92952a590deea2c80072a4d05ae43f815680b7016c0b588450f9e40420b9c3a32701016e2cf816b00b605cc1d48375028217243ea87d70f9e1f1c206889d07020dec421966b2cea16243a28521056e1b0435783f713622b8ca1186e7072e2d3432a8b872c3e518414598a130ca0b0c7fc46c18b1259d442185b113361f543eb899915e2508c3738ac7209e2b421fbc3750282172415483ad06b622dc45d88b3113e21ec4a982eb02a608c43f3437b82e6016c1d4816b081a22741c0859f0b62266c3ea87cf0f8e0dec29082b707ee2dbc07d837502821724360956d185a2c9c1d6835b1166254cbd746c18b921d2c9808959113e05a4578833b24f10fde3be83f70ea204049bb83752ada0e4c89f437b8b62266c3e385710b060dec93d83f799565d24591437b8b0615c42ae855b06ea05042e483c306620a9c93d8cab16461d2c980946112b20ec447e8baf2eea0dea1c0c5b113361f1c1c083f70a4215c42c1927b19510e064e587d50fae210cb3a8589120a508c373838118562dcc8278bb08d5f03ec0988fa3138e404c1629004881b05cc02d83a902d6103436086ae8e8f13fcc3b94e88d83210c41285b1133617242d6816d15be2b842bd86c1259a178456c84e309e6515456d46c197ca2b7a357c16b00b616c44cd957a881b10341fc816a881b05cc02d83a902d616c44cd83750fae1f3c41383c7081a05b45658393040a5b8a206c17300b60ea40b58827078e0dd43eb87cf07260814abe90a887ef32e4615951516490deeb488b6c82d7016c0b983a902d61f543e785b1071e10341fb882706f60c3c15b94fd02ee4e6c586437b86f60fdc413805b02d6232c2d88c1902da4e6c57443f7881a0dec02d817302d61abc4828c1907ee05b457443f7920a26bc2c487910faa1f5c3e385a90b3e177408e86c1182e0fdc99e85f88d5f10343e7838f00b605cc1d483750faa0c3c1548673856e450232ad73b0ef518ae0d6833486f70dec2cf87cf0faa2dbcb998583081a0e3c02d8173075205ac17083750fae16c42d485dd023a50549cd882f105a0f443a3817718322e64154913d0ce641421bdc7cf071e016c0b983a906ea05ac2d88bd30efa0dec170460d82da2c421bdc37b27351036959805a875305ac1d48173081a016c3e7838f186e2f2461d83870b6205b457b8cd3282a0cec607440d82e6016c0b583a917920e1c4d9840d18721f3c1c787d50fae16c44208919186e05b457b939b0b125ff49a68bad023a20bc5a9960b181e2e340af819b28fe418481c824320850ea6206805b0b620ea4628816d13362c0a1fbc5810c190ea61d4805b0b62)) (q (ReplayFast.packedGroup 6 0x2b240bb8cc095930d8c0bb8c570282274408e939b02ca2f740468583195e26f608085c31c3e4ca2495cb2b02ee27d248fd0cb1ff6089489947ef877a20fc1c5803d15c90ef61c583bd20c200f47828143028227721dec3bd02d226f43f783bd0ffe21241f7884b071624ac5818b2d2a2630ac48f90ff1592216c1a39948923f43fc5648347030e2bfc48f492b937a1fbc1de884907de0e2c495951315a6332487f817715e133268048177158d2b4e0bb8b26944b14145fe49bd8fde0ef43ff884907de212c3fd892b06c626f40b68a25197233245d949bd82820d8c56989bd19930ecc6f182850d8a381c8814ad395a6425c59649bd82ee2b424c9d6f7160124ae0bb95728fdf0ef43ff883f10920fbc42587fb07161fbc4de892b1326332404a945900f6058a664d517160a065c2f581271992044408e939b0b062f724c9c9931a6633267be900f02964042495c9bd2a2e0ad415d928f025223ccc898b350bd217dc664814702ca06ac05d892b19a600ec5b74cd3960a026c01697e90cde07ea3f7c3ef2a2e1fbc3ff87fb10020e2c66982b5057623cca7985e90bee06940ce943503222c146c7c035005a04c2669d51719a634cc45589909a67264c01d802f135e038c6994cd38bbe39fc6698b05132249fc9234cd3aa2e065c2f588b5a86a049a455d505016a01746699434877b1ffc42483ef10961fec1c58363077a298c5598ab10f1228944f69517273604f40b088b514420ebc52788f329e606940ce829d11562bfc69dcd3b1fcd28960a183b51169264e01a80371321247e7a88fe68ddf07fc48f43bd8ffe21241f7884b0ff620041c58363077a1bbc4de811d273605944c98a671572378c5124993827a1e244c98a6502c2288a4c9c789027a363c0b0897517ba160c2c38a1f132628626c7c97b17ba160c2c38a6114b6264e2db874f17e1247e1d990768ddf1bbc48f833b068e08eca8b811d1622541492b80b1016a017400d8bdd12a2161c28c8993185643fc5044993853a142c4c99117056a1d3c87f8a04923f08ec4c58ab9023a2c44a828bdd014202d4285858315424fa455546ef84761bbc4c58ab9023a2c4448f95048ddf1bbc2bd823b023a2c44a82813d016a22d402e83af17ba160c2c385191b1e2a1c55485070e9e45c26c7c78922da18ec33b87ad21fe23f4523858b14951bbe11d8a6712f6299408e8b112a0a1bbc48fcbdd016a0a7428585870a3243821dec7ff107e21241f7884b0ff60e2c48f8a6714ca27841de86ef1b360eec52190ff1b1e27f26cfc187052e3f9a6cdd1670e9e29846cf89d98b06411a377c33b068e290c87f89fc877b299450a82850d8a0ef4c32910522060b7416f86ef1fd624fc7c7491f86c61f340b889f113de1e244ec913d0b1e247ca5b90ff13ca366cae5491f93be0ebc19d891f2406367a89ec78902c2276c45a83af13be43fe09091e1034a5d0c19a80f3270927664ec9009868e363e0c3829715fe3f9a45ac7cd1b1e22d49eb4d8f86ba0d6c1538d8e9e0b1ffc42483ef0ff60e2c1b19061007a1f347818a3d13ba5b641da896525d20d740fe8dcd20123c143d28dcb2c3237440984f03807a0e2c8974dcb9b9643fa6e6cdcd1e0544e62d991359dce31fa897c1772af544b642583f8a1271e340b05003805a3d3c801403da0c200f484990de97972f2c6044e9ba6b22c1674d8b04a1bf21241fc50d185060234756403da0c2424c01e50978f120582849c00503fe0fbc08e83c50b7a42261419084946b05040b045bd84062dec042815e807b0e2cc2d803c82c31f340ff83b32faa526201ec11d02c204f42d0816524ae545ca60906107160d8c84485bd147200f46048c0516fe2f14a1a990524de2fec4b28967011a170c43a88fd02a603ec5b78ddf2b4250cc5f045bda11204740b294c120c20e2c5e59093061e49bc4b589130b7a2e0405a817709ea28d25c0c177142116f630b909714222e042de90cf8af6178284bc11d02c21684a8b990502ee28da849d0610716530408e816521122f2c3e680a102ee28ac51e8a112f721e2405a8a31146a40341fc86c3109628ea844c11d02c204f4a60906107160d8c0ff9089181230143e683b32faa4f52844c11d07164184a6092570476080c0ff908910962f2c1d99077050a568a844d0b307662f2a830c38b145a05dc5e850518062586491187bca09f482c25a50478b9a4afcaa188609f0b17342a14f7f845641c27becf7d1efe425c16990869efb3df47c282c521193df616f82c71ef940ce7bd822b1cf140868418ec104564312808c1fd1f560b1476f82131d89403e8078211043e3e4a807ce7b04263a12804d0df04260844ac94f05a20a08447824fe1927e17a4b994f05a20a3c14109952b235d3f5e10282030bce64ba7dfcde51c96065a7d5d3ab274d2bfeaac922b10b62bfa6c7cd8f04263eaa7dbd543254d3eae8a19165058e46ba57fd3ab15fd3e8ea1d88051b9d3dd61068213205d3dae10682231d853a367fc9085042e3b62582cb0519633a341188cb09d1b3a3410c8eac9e073c0c7f54f51acb23d427b1ce9d04223f827a8cfd30426403a6d2cd3504263dd26b2cee71321336e7a88d6519b5364e11295d72e1e65126b4c2251dbe0b0c7764d659aca08946c982c31b4935966b482c31ac93d46b108f511a7208ac6904f51858608c46c94f4b8fa2) (q (ReplayFast.packedGroup 6 0xaa489f5153990230a40a083711392424ca898baf17f631f4455c11d162200149628145021622acb474c8182820dc40908c81195e1e741e192db066232b415387cb303a254c459835f03fe48ba640c14106e21e240b0922e925311fc2628aa7125230a48a98c80a46b6124a1651538f9a49bca89915292532a9c4e491d9195e1f34564928b273232b4017981d1252254c59188b3076a61ac917cd71175d454e5fd896524fa6074c538cac992b63149ff486585222192640ccaf10860fea63ec16916452c4e14889c9076605a459197b9190e1424a724aff8a125c8a1b7c5bb0f960dbc5894ac9824216249cc879525162124af187bf05f22bfc56444c5951e48d40bb84c52669241646295f4898b4bfc55484c525d61d964c2811d29820f249cd8165155a16ec5ee858730f62a0a262d33525fe2aa4557922f149a49bc4b4893711d63684975850b192a287ca528765155613146408a9a8ecb4bfc5548aaf245e29349378969126e142c9758da111d6325450f94a50c761b144b58913113204742ef87cd130a49b4378802f18fa2ab42e78849314e578c3de8a37173a04443b282a9028a24148a94c7d8f1a16ecae789611506151cc578c7d140a2a6cbe49852992b2614a8283c5014202d461c8a9b1556636c64a522fa66a4bac55792ff155226141e097b918722a0c5558505245e4d3450f83b32e454d361e08d7126871fbc1fc52ffa5fe4cd60bd8a72a5ff26140b889eb25fe478c55752ffa5fe05c44f583c1024226149cd816517ba156c19a9335155a30e455597b9150615e42dd87890a0e1784293890f143e4d6ca4a81a515364c9c5025321909a2eea97fd335155a1f2c2dd8985149a05c44f592ff155615ec3c58607146e478c08e8aaf1b42258427a850715362a0ca348587267e60b409a802f020e5a5297fc17113d604744c2884d1872645c9908004a26f293451b8b9d05524bfc89b8745067250ec502533d8782639a99ac84b25d60474c8b8a1f264316f4844c1ff21114bae0b889eaa58b545ca1a8164a54f167c2d684ae9ea33d4485451d98b1259448ec4bbba69a19a42c4864f177532de3e687cb196d4a5e1429864917b5ebc45e9868a4f30eac9ff87cd31850f6699087610ee61f3c2ee8c4d0d56173c9a19689252a158496f83d908ee60ec2d98147040549061d5986aa47f1aac8ca523582ee2982640c63b0c82190c5418c81140948be42783f8a25b0efc896522d909a61c290ec05b2c75485632f96b5252a61028f2c11d24ae63aa8f1c84517d147860e081c6a3b30f0c2c48843290a20ca8e9c6a32ca946e610c9126a35f144c03898d0a35b173c8bfc769258545de30786190f8132062868c80a2db144cbb3465d8a2619728b3c7911071325636195d4951f2a3c0bb8c94a1bf0f0486f516590824e5441951558dba0f4441a50cb853a023476948cb8cd2232a80ec07103f5404e094815ea013498c9614f8b9f1643a416990ca9ff733e4aab4bfd8f162ff27fbcff71ff608841118efe9ff756ec87c4ff7a03a3fdc1138e9c9fb33f6480482151ff540268049014a00b4014800822526dd401616182c72b11348e03e924895bf2b7c89b900505ba4552686cd0d1a460b4c69e50019d1e3f94115900095bf2b7c80982d122fd450eaae955a9ec74d4c4d782c3058e3d8a8a0cf1905a63b7a89ed4d124462032882c21520f1440e1378732a1c315642ad8638a14742941258f32919f233c87540898b3a16840445097a0fa3b4410d90f2a0c343bc766821b20f1416e10882272141393e72790a9044e3b0a727c211041e3c0270dc6d304ed070670d8e4f2c1e3f3487581c120b53f360e199429c37404c7fc81e10392386cb078fcca023393c8098ff903c2386a727d0111c9e0754721501183b651ba804cfd9041e3fba7fdd09f041a43c27f9d6f31fe65d9487d4ff3a9b2083c7fc4fdd880a101c26c805c959b2b347fd8ff3041e08a47ee4ff39fe608747e74ffb959a53ac11796b29fa73f4c7fd8ec704523bb27fdc233044e43927e9d0dd1dca08ac8ae4fc380fa040c7e0d15f10213ebe03e92e49f1f1364a7886df1cca136a7b6c5bf1f5d3d46b7f984910213c1678290072122083486e4f059e0a41cc1108fd29e0b08541078fe69d7b17343e8875f101d39fe7e08fc3041e3f1a6b6cd6d207208348214d6d8442085481a4d5d9aba56f411082271d3d3576780901f044643ea369c6df00ba1b4a4c9c9932dee2b441d98b2a959f2b3c6ae8eff0422429a6aec227041e3b026adcd5d1ab63e2a6aed7271ab7356c16b82c52199356e7c682c11f1133b62d686d726bd33866708d6d19ca086c6ad4ce199da35741138ce099db08441078cec9c3f4ecc70f8e7f04224fda73fce1f2146089c75e4e1f845208ac1098eb29b4b36947b64de3848e40e26cdc51f319934ee8428225218d34ce7f18f751ff1334e08097e3265133267a88d3a95ff3da41994adb8b12193c9319819309d25beb5e956125b612f456d96ff1c0e589c1018fd70bda003c0de896e807b3c0c01e838b05c92b96c8394d295a700c4a684ac98b124b14090928b05f247f23f7c7ef077a20fc5648171156d2b260b487ee925701f4b1647ef877a20fc42483ef10961fbc4958ac9156e2af4560898f2a2e04749cd925702ca2f7428585830b0e2abc54691eb2f2603ec5b78a0e9593) (ReplayFast.packedGroup 6 0x31042778c4a8b8f096c18983568abb15740b2454d8f221db43ae929d107209f40d492b08a9713fc3894527a8d202cc00d4521814e637a23dc17508f50c960cd83252fb9132e3e7885688f703f4193c17718d90c7e215886481fb0c7c4c2854d13d60474293926d0de230e401783c5064e2aa442680fd155a2b6c3e986a1232a3b9c08880f102be419c368847b04061a5207ec0fd151e149c18f854d13d629844c28c3907822fac5578a4d0f1a1f341938aa9154e14042dc884d000a0e5c937970312c2259454d857924fa2a0c2909136864f149c18f854d13d629844c28c3907822fac5578a4d0f1a1f340028397023a03f454786c50522132c4b3896912d622a449b89131c2e2ab455396a92a9a629c541854b146e5da41548a0503360c9a293c31f0a9a27ac53080fd151e2aac29385c7155a5304c9e8aa7155e3684a8585b90af65b422e3c527063e2aac2a689eb14c2261407e8a8f0b8a1f2c2e38a4d0f162a9c2bd91e3155e3684b6745c781fa2a3c18f854d13d629844c297b9154e13e45414527863e2aac2a689eb14c203f45478aa90b8e2ab4a608aa7155e16e42bd84ff0f9a1e244b085271b424d3450f45c7863e2aa42a689eb14c203f454785c50f96171c526878b154e1d942bd84ff155e36844b045c7863e2aa407e8a8f0b8a15344f58a61130a5ee45538a8319da0d8cc3a454d863e05c455345218a22409a274c7990661131e321932c863f14840bb84e918fa131cc9e80fd151e023c42594c10282171c4e48caf0f9a30a41d7831f195649b456d80fb0d4246545fd836d28e50c7e63e84c7298232bc274993d18520ebc3e680fd151e023c42581410b8e645c5d7854d17f60db419d82a925aa4b7445b88bb115221ec18f815307f60664124825101f601bc839454d898e643c27444c782ee03f454785c709d231f40a08bf31156131c0a08cad195e30a45d783752125131e65b9505016a02846568caf1852327c2eb83af08d650944b2896911f623ac2a684c6915713a463e8bf301fa2a3c0bb88aa91d3592461c48ab878204740b2928f1156272461c8cad139232bc5d78cab17ba0eccb8e93b7054e238660e8964915704741e0816501424a3c91680b51956017464f84eb17ba5ee4235855b190e0cd49e781a511d22db49ad932689d313a40bb8ca889d313a4290c177189d13a663e80fd151e148447084e921be05dc7a844e991c2140c08e8177195627242748c29075e544c9378bfb12d20e2c49b88ab175e1b14148937b29ca2db4c578c86915708ec45544e9939204741e097b9162605946438baf09d202d464f48e1a98205dc657452181fa2a3c63e900d01fa2a3c281808f0a4249b407d88e102ee32b2470c1410b8e0dd434c88e102a5148640b8a8f0a06213c0bb8cad13921a6461d852118525ee428d500d82ee140c04781410b8e32bc65689c917d6266c1ba8699250e32ac0a2814711c2256c0a9893701f62dbcb908b6c9ea3629c614951317f53c0e93896d898fb05dc63e4cedaf5253a25f4ced91cea03547884be5ad86145a5ddc4692d852c8e02d938892df001461c492986ea17240a0945b30d11f9e3e587e68fd35164a1c44c58a1e476c9de8cec81fb03f423f84c5189d1c468ae8225200d0ef638090f281fb1c4407e847f098a2a9c6548caf02820ef41fd884b109a32b465583750f121fa45918161000a0fc23f4c3fb109a32ac3c4884b195a17241ba87cd02820ed4a5896d90e8a5de44b2887525d249f4a7143bd88fe13145538711195e03f465483bd10960fbc4268cab0fd22c8c08e89c9273605945ee8587190e1e241b1814102c20e4c5d792c502165e7c046813116da400c01982950c8e60d476847e98f1232b42e483630f9a05041da96d929622594bbc92e924fa0d743f281fd0d2e084c6e6986505f61e9409896191b950ef623f84c5154e1c4465783630f9a050407e8ca9077a32ac5dd8c2924de0ebca89896517f64ba493e923f06ba32b42e493810fca1d141098219309e1ef47fc9619283d0ef623f84c5154e1c44657836302821e241de8b23322e05845d7471181fa11fc2628ca9108a11fc2628aa713922fa463e438187025a22373d81d2f0a1fa207ec47f098a03f46148aa7139224a45f28caf0e221b9c4218baf07560a140ff88bd195a629c4b7908497cb1f34a898be48e2311fc2628cab01fa30a455389290e223c0c41f96bd06765fcc5d7471188fe131407e8c29154e27244948cad07261f2cc0e895312b222cc47e9241175e0f1c1de8b23023a266c0b292c517ba5e7c2b897dd16d90ef623f84c502d22a9a07ec12108fe131449480fd19564a2c564839305fe0bc46a483ef23f903f6090847f098a2a9c0a0892906c61c4465787cd0f1205845d783bf01fa259493e981d195a0ef41fc40fdadb203f45918c9f016a0592388c12108fe1314553814112520d8c1e192db24be32b41c982a705e21f2c34d981d12a6256c459893706be07fc5d7969116da0a5c32187170e22138c35d8131026a01642ac85710b0e1e0c643963d193d2f96937803d12ca2f946564c818d864032494c47f098a2a9c1b88929195632046149153195e48bc59183ad2d8e2ebc0ff88bd195a173c41f8f50917b05042e488bca45f32ac6408c2906e227241e494c12a2e32b43e5981d12a622cc9208baf11562fec3be9779056a)))) (q (q (ReplayFast.packedGroup 6 0x3af46a5908781d23b2275ec5df27825164c674d4b9dee1ca4ae4416782ea02342e592b70b06147c08e85df072a31dc5ea89bb1e024f0404a94590b6201f40b390a9072e50dc63a894f032e407c0c3821916b6469491f9205257250fa604c2c31d892cf60799556916f0504c3748a98136228e0468efe822705a40894629909216243b390471a962b7a175c94f0c51085e7959556822730240ba8b2b18f2047462b811324da23a4a3092a518622cf494385bd05522124847411382ea31e45958c57028204744e88cc1022603f42e1810128b61d3c994937707825ee497788f719860594a8b974332265c7464788a310fa64f40ce82a70576481c1758153197a17a410b86410cde4302089ccc102ea31e4595811d13a2160c97794730b9a254475e89d10b064bbc618833b18ae0aa408e92870b7a2edc1d58357116e22a48e38113254a421a977c11d25dd51ce0ba8c791656517c59e44fb89f647ca5b9cb3b05222dca126c24d20e9286e0518a1a972f51cc36286c3172d51ce63386cb173551be426943aa8c72134a1e52ff87660ee4608413b8f9a05049ff829107661b144b2896910ea4ba444c81530276031415399229d7b0f149624c819982314c602951318590c961a083248ce73af433948918a224bfc731458b8d9613ac053950c889719042be85090f1232042c5842b11224d6c066844aa8c308ec9368b112a0a1bc405a80b1005e0174ae8527b8f9649eaa2fc23b162216840a2990501fa516c603945f17a22f1460283af0e9249caa2fc5c90202230c616951318a5516e62b8c0918620ba46605451aa2e620aa25c3cb023a4a344a892a0a88f0f14a7680b52a7948be3a88ccd8b924972474c3c10bbe23a2624c549245e254a5aac7c90b92544c58089b5171e04741dc942512ca25a493e88eb126e49743f287450e961d4462980fd24da1bc49528109021a33346288699189214ec62185210a12312ca5294690c8a006c0328b54999b2134a1d8ccd15bd2cf65958cc318ae302461889d1176e17240a082a90756619c59e88bb0e8a1d2c43d8cc124da1bc461c80fb254a054c06e94470f7a271c56f544787de4332a1bc74b24e7172493952f386764bcaa05d0dd0446401a315c79f0c554fde118912696c346a45b08f608f5b1e2c19f87aca7b31d143a4930f08f5044e2c18112a5c31e24a5392e12fb94dd608e83cb26e6156c58993e527b24dd2998c0fb2661301e6038c2ea7d3042c6ef53e5820e0abc9d253e384ce2c129bad37531d94f6608592a09233177c79593c12a622462484d39b0b422542366c14702cd06860d089090d994f3e5c381ff18214f363d290f2a783026c2e59564a77b172c98753bb854e0d5a9d3c009274d4ece3e4981ca73b18eca5248918c824e72431c86311214eae0d48e1a918715dc3a48bfa850f0d2414342a1afba230c15053a98a124f329d3c47928710c7e27b8641063d4bce2e1810125e54e76361871512622394942953ea71f2bd4c76538daf2e341a94cc5c12531137e7ee84dea7131db4ae34d07879e341a7f0c2f51fc126ce2e789b2996332c4745c22b1d1523262bb938c83a7074c4645381897a511a9b7c71b29f14db617b96c494e703f453952b78b064ada8ebc51123ad4d5636a86cf0db601742fc534fa85e1b3c36a985100ba498a9a6c01930c121a62c398ba8c531d9c3144027804e21a280cc793324d40362b39018899b176c26649a5a01a2692299c6190a65391e723880ca66b1844c7c532d8bb65e42976c39925d94c8e92a82ff0a754bfe2b4879927c938260638e08a5d7047497c52e387a2103248cc5b112314a8609083cb258914863658520a53b176c3cf97e089a313442b7529588f2495420985130212540290ac3cf24291dae95888388eb720f4950440d881a4b8a0d5c8410f221dac3b7875b252a4872095c12b03560cca59ec5c916792e7e2c4876f021e54d45cf8131270a4a723b5c5810ed6196c3dd516f8ede45ba95bc10d08351c3e38793bb1266164495b52dd8dd65dc28b7d32322dd4b5694d943a980f301c62a49858d9626128b7c76f021e2e7ca9a923d22de1ef2957c6db2c754a768b787c08a971a642a5528798ae07fc5db525f8b021d9c99d525b8f2a496a91fd2050d6148be94293b48bab1754a2551fd8b0e55428fccb012a262bc2416c847105947d695c95e8a2cb102c77451538b56059a89bc0330e5212d286fc975003541063338956a04f199c2c28956a01b0e9c1cf8b8e9ea3066c6b397312081385e3ca91f89b4318dc1994d0b8b9e5142676c11d196f0f2c1988335055e06c4c764cab8b4250d40af4c8786661f040f78d0a98fb4754c568065326d313ec4e801a96af13dc361946316ad18de2b7863730b931069d68716985302d4c014c1d91820a82603d513180d2feea64852e97b710ac27288e527512ebe36d91f4965b05b45964b6d8b9e1f3cad98811101e1a94baf97069627042cc654aaf8f3a0f3cb224a9b87a21e1ca8b805d116928de3ff8856943f1e741e784ca940b056c90248379c9e43ea265c837099620e24f5cf3f255e41d2491c9231e7d272601682cb012d261605398529157124c25085b28877004408d843a914f229c682892e914f2f6c4974865880e229a3b2c841079e5c348b286db00b91bae375805d25391b46958942c8d2b31046288c411886) (q (ReplayFast.packedGroup 6 0x357269ad5712a99334e38e9416990714046414ccd8df657ba640c613282530ee60c8b9903362d6a607c43d0a29301e6318c6d08163172602ca1703fe29625ffc697303d1f16ab187c496eb5f6453e43a596ea540c53583a514852dd652c8a7d075e29121d0cb75074228541cc8a1296eb296450b83ab14890e9e5ba8bff07360e9c5354bff942a0e7c5144ba9a4c2467a1d0c39b0742290a50ec291054a285a361cba90d861b1450e486b97fe1b144354bff994e1b1c5db4be398ae30c41d58bb697c32a6454684e51549029605180a514392f164f789f10c8227925d4cabd14521b1c5524b61847a09041218b60973b024454c4b75942e29641d98a7c96ab3e844f64b0f98a607fc5d94b0994f21d2453943a38e920e8a56ec5c5303d26f62f485f30d6126ee34887d892331e243e494d691ef2f8c438487d9b4a34d41068d408b2b170c97b88f724ea21f44ac81530b2a5d82479c175161e30ec58448e1a4de0ebc47048b782063fca44fc69d1df521de03e96ae90d71b0c5d44861844637a2246c03d07250ea66a7818f05db00ec09841678bd263d209dd2712849044eb138ff2820b05a41768167020a2b241768167020a2124089889f23f204743788b9d200641440468ee31de20b0c74f410585da059c08981050136023424683a902762b745938789068e2b1c5808a3515a21ea61df90fe82770484046809b327a0f04a8b816511e6067409d803d1ae255f4759413b813604841e0816501424a3c09e87a925de5ee42ad8583027603f23d4c5eb0bea272c4df86b30d3a432a246c105011a026c17681670f522b74593848d15e11ea6046809b05da059c08987a9007a2f145e88141075e424c0028ef28f53044c0b38c810f12023404d87a901fa4bcc6118c110282334a3d4c16719020bb408985cd0f52123619d83a8820b059c24682ed0b9e044c0828add164e1e245808a3515a244b41df90ff164a2b1c0c383472b1603f44548d9e820b0484c9e83c1251e545c0b29743322604f4050819d020a03f49a692ef2f72156cb8e82bb0bd219bc09d8be1007a301460186411ae255f4850413b8b860234090810102a621dc43c927510d64ca46298cb919160a7409d8509176603ac87f806116e9041694785b1078264f42ef85cf0b064f0497785f508066084430810507e1123617685cf02ce044c046848d15ba00f45e2811d17a205041d79093000a2dfca8b8ef3320a400caab8130891b044c04691f905da173c0b3811319021e2424687a98f1230440a08a35000a2e1ca8b9905137a03f2246c11d25e60cec07e8583256e3af41d4cee50fde3bc2176c16902ce044c1768b290752301a176c08d02ce044c3e4848d116e1234176808d01361ea444fc167181e044a3d4c11323f2059c089811d28c20e4c2de8b55279e3aca246c1130f920bb45ff808d0136059c3d483a9091a2b721d4c3c1075112365938b1d0e961a7ca77889f12ba0d1c43d88f5158e4ca4a5b80fd162e4bec27e80fb091a5f7a3d4c2ed011a026c48c816702261ea4a2f89bb1789246656e8b27163a2bc43a5869f0676227e7778ee5266a3bb2176c16702260bb42c4889f1186273c9778c06913f05a417681670226246444f8c0f95ba2f14a3089bb8f1a2f4451a8b7e923302343e488b7a51603ec47485c926422c0459281412606607244fc08d0b92227c07e8751020248bca4e8b6b12a625742a4928510f64ed40a98397027a4e6c580489f811a4adc2e588a90726227c58088b715e1227e2c4811d1d7a49b47498ee5254a0b0c76e42ed82ce044c1768cbf0f12227a461c1691651227e62a8393180e28d46b88bb485db05a40b3811305da2b74602878907262f440a0987f16fe35c4a2f42ed8b9202340b3811305da227c07e875102022dac4618c52913f02342c18f7125f603ec44f92ef164d227e3a58b6b25de2c02176c16702261ea45938af10f124bcc07e85cb11520bb23d4c16702263204a2f943716aa4bfc5c342ed964e2bc43a58c0f067633342be8959162e227c47e92550f5203ec31d82ed030e407456348a98b0614c695f8fb6872b1e7c7b3416785c2059c04d817518c6024c5ea8395115231b44dd8c75071a14c4780983f2e72211c77d869d18e522a61ca81670b06411c298c09b02ea318c0498bd5071a3a4c77282c305b60b7476e8e8105f222a21cac167013605d46318093022631dc1ca87c90d3e3c04a778efb10a6257439488e31d923bdc734828309fa31945cc91dd18b9059e1708167022614c448c4d4ba62e207a48cc17517aa31b4080808d123205d45ea8c6d011a26ec63a81010b8604744238c73186e0504c378c1928a21e5409d83cb173126ee08085c302ea4ca447b887d02a6050461b4919871a3c0410b8fb08a634adc2c18167023a3af4046853112320e34780491982ea02344238c73053a0e34764453182ea160c0b385cf022631d43c4853102ea02342c192b7023a3af482385cf10aa4fc43558c5d2fee3194278838d1a9514c60ba808d17aa26ec61b838d028261bc51a8f01183224645cc416785c2044c0ba8c770f9217245ea89bb023a059c6368101293a48bc3a888c30a9215d44a9895d18ea317494288f5276a206429883970d761024bf48c650d861b2c6398b990a26199c230806d2589059e95b8583023a0e54089808d02ce2144429894f032e) (ReplayFast.packedGroup 6 0x4d9c52783ad30ca0d04503944d150a190428497f1126624ec49a927d11ae23f4a7492bd15211dde1b185770b825d844ac88fd27522a142c3944d24ce281cbee8a4e883703ec087966d01f90cbe0b4832f08362fcc0bb8b0088370cbc5f98177083514f69de80fc88370cbcbdd87cb108a05a42e4836313322bc404696f915a207fc1419241075622e44598929112a254c07d8237270a1a7c58e89b101fa160c3bb92ad08364c8c2e593bf0ec614f49aa9451307926c61b197608fcf0eac3f3432f82d20cbc0bb8363160226d462883c9133604740b2869b053a16842d88bdd27b2156c2c387e11072310c4ad86bb1cd10cbe0bb81691a1e26c419780fd25f2340c08e8b6316990cbe3e585c906c615dc3a4937701f604c45a6878b16c60f2408e92572a2e04d4bb0832f1bb6161c4a983412b5a22cc5b7924116752d8e5928ad1075622f25a6caf118562e1c08e85bd20060a7404681ff1d5926c60b48d0f0b9226c407e810f25f204745928af12f5e25644ad88fd126e2d34563944d162e190428497f0969b50cc3218b1710b24c8c58e49b1878e05a468787cb0b920d8c2bb874913621e2c9bb80fb2ec2376c1978959068223f45a6811d24ae1e1ca8b813500ba161c5b78b62969b2c9456397ed289a2c5a4d8c3c70f9617241b18af113624ddcbb0811d24ae4b143c3951701f625745b78ddf184e235c5a693271841343e3e5814102d217241b183c32c86343c15382f305e20bbc1579367026203f402487492ec2254c459835f03fa07fc8168c45223e2b444ba91e52495447eb488d07223e2c920e1c1ff04fe55bc83981c32069447eb21969126ce0bcc1788bcf01fa499c14b86430e92161c88f54b394c60a74bb5968b14ba4c8c52d43b1876261a2206c283142905e642286dd295e0f1ca59840d0b3e05e23bbc5cb0eed372695680fc80df333c0374489881616fc2444bdb8242042c6e448dd82861f9a245c40b0aea023c93b848b01962f6c46e4e098f96050445f4e019c123802a89c7c90f9a29a2244c42b091152ae0a18a58865f1d242e094ab065e54a21cec39d069d54369db942518352c7e34d869f163d304e40e881f0f921f343c68c12aa131f341ae550380e60a640188ecb220254061188fea8dd31ba4a9c4e39867a0fb271ac641148d2bde3ca9267024253e209fc13f15ed37b65608a67076a27c21d1c3a329ad30366f69647181937b607180d101ba37b25cbc5e72a6526865cb89a09bf738d406e80e31bf538d676580d71c71324e71a80dd01c637da60fd271303d0d3e1a795f3183d0d3e1a78c929c6b38d406b8ec6a9fb49f4a6b48b5aa2e22d2a7dc6bb288d32563e68c949927324c5744e698c825e9a550ca951cd22a82a7cc2f1066153de293815e95bb1a6456e54ef92ca49f456e4c0189ee3002448c8c52995105620a8890a6f35b5c9bc8e68a4ef16fc93b54ed998a38f406f8df4a9d70abc6d054e58aee1d245fdc5c117f5538e06a80e11bd9536606d8e6aa9af1704bb049558b821d242bb8954a99f15dc48c549d9cae038c87d49018bca52720bcc55b02f119fe33f8900a9934e1c95c9288a9530594170549d8bda1ada99ad335142d5216275850118c918363068a78848b3cac0a440f581ea0ad211ec23d048a426a063d485018e5272a53c2111ded5216a428e6ca8e71824a39549d9e7e032487854859d92035477b548380160ad27abc6090cd221ba063c0e1018e3d5aa40c3bf040951fe6958d6b044633aa8e3d47f290243c48e38e50a903036c0708e36a8ff3b248e38df8a80301e4a0054798cd2199c0394fb79f6e35aaa3ace811dea14a477f4f679ece38dc76480db21e151ce96f94509c8f1d64723545fa392026a9c3c6112bfd3ace9c392b493d708c478047c584c61f12121c24313d5287675990f321ba079c71b4907920e287471b545b876631e225bc5e50bce12dc0dc467d800e58ca0d0c2590cfa0682799cf5b04263ccaa28d6b510613a4e749994e943b28748784e939d26032c79f544982f605dc53b5437887a146a5cdca2302ea2e6a120c2413211504e0e681c922b52da62d099309407280c0bb8b68a79f16042c292168eaf167c3ab534d8b42512299ac17502ee2e625aecb5d02ea2822981cc7302ea2ac297fc3d105c14bee5cc817514414bde28c8c5f0a354bce1898d8ca4c300b4b6449178a12245a7ced5b1056d07160e2990b20a507167ce81c52eb2401a7cece13038639227b9c1df1ffa0b147b941df85860b6c7ce41dd83ba405c70981e7200d07760ef81db03ba394a0efd15b03be392292ac3472f5948be0db81b50bca001c0c951ffb09220c2360c51f0d8128760678f3e851b28741464f67a38e3d9a317c6270c5e1f0a8fcd625031e064c3b687bc87770ebc1dd8b029bc7177cc71424184823ccc11e8f28848309046f151c781ce036477b4e05a9e21a3c73291fe920f241c72880d51c0944b63a082bca1971cec4dd4623814a276a0d0c6230341430601b803f0969428e0b889eea03b17cc1044fb7800633aa7b3cdf901c200727aec0730b12012a711c1cd1c453af66df8dad0a523452759ceb31ca607848ad4eb383ca078c7244e9381c65a62121d0a3048609047ae4de9844a466a6d2c2891445241e07380cd1ead0a36511828d14ed208645b8d5c8da7186436941d39042241c0e94d418136))) (q (ReplayFast.packedGroup 6 0xf04859460d800a289c0b280b5014264e4551432380be03ac260860d06461b9e0bb8ac28c1b017c2e3c177157513060bb8a68864749b408598ad0de2120c08e805f01722c44002814702ca011c0bb898d003502e61b193ff0d8a07fc14283b3192a25944b4986514aa4ba444c85c680bf017c191944880bf0c8c05c87c900be0d8c9b3848301fa13040bb8a6513de2ae478194d689834d9c07e857302421f242dd93e50782495c0bb898915725ee449a891916de2802191c05f0646120e2c480eb25162bdc17f8d4907de214a1a7d4ad25990c8e0bd805f01d602e4427832326ce2e8c07e834f19150eee4a992852cee4f52191c3ad00be0c8c9b38ae8869f1d24b3b9056864702e402f80eb06c60d3c3068fa10646278a1a7d3670b7605b4191897d1612621482b8a6d074e161c5ed92a0864715ec9b381210b7611ec9bb874912324aec07d98850c860e5c1d99267270a161c19a8b95034a2d620b6c17714f102e6075892f02f603ac568805f01d602e42c4816d11d239dc4a9817711662bdc4fa83b1077e28a20b6c0eb10d902e63e5805f0b7603ac1b1884f0722645437389351cee257448992cd24ce161c546816d1635017e1d680eb00be0eec24184c106460d3c2dd83630172290c4f0869b183e4a0205ccb9f01fa15cc05c87c90b761e340b693b312a625749428913097e2064966954d15fa1aec57c97e915f513065688d0f0b760d8c0bb8a4312f61a6cc0f8953250a49944b7448397460eee02f85d30f9623cc4ea848315d630ac1dd878d24de25944b5891311062e7c07e851d0ae6185c271817713de050c08b815728ce26c4260842908d22f0454f44838b760d8c5758c2b24de0ebc4b2896b10ea4ba48f4927d1226607c34b811d0de249b45cf80fb01fa15cc30b852d09c6102424189a31526400c25849a38282268ca8449d581d62754583c177160705c44fa49d581d62bac55e89d515df49b461c80fb15db0e5c494800495d72e7c574c0fd0ae61dda479c0eb28920d8c43687cb0b7605dc1d28a45284a1e344b2896b2b9649f44898a6d29d229bc9918a730a16185a436c17714f9017e436805f2af10d3eab48b02864729ac0b68b0680bf21b407585bb06c60d3c4798ae900be30ac937896524fa4974c0f832f2dae2c7c0b68a9280bf15ec3e585bb06c61d1c191805f1cee254c4ae928512265b649ed92cd15da2bbc35d97e915d52ba64d3926f12ca49f473b8b2d1571269eab58af291e71b9c4798b2f02da2af2479c57b0eed1b9e4d38ac0869f03ac436834f0b760d8c58a950d12ca49f492e8fa115d2278c37388f290db03ac436839118b2343e0bb8a6498b316ec1b18ad10f92322c3c4857b0d36607c4a9895d250a244c40c85e10e02246462c4c8b82ee299a568c17714d521b6075884f10da2d8c615886507f261cc002486d81d6213c1c885bb10da24bc3c6926f12ca49f41b187cb07f20014568976118b34bac07e4ad1946a2ae2497c177157923760bb8ac090db645c1fc886d000921960bb8a56875b0f741c840eb872203ac5f58865075a1f9e580816914c50eb61c880eb2cd62194b39884322de03f417f87910b120eb49b8948b18b24efa1d6cbeb23b259ac3a283630fce2ad452789ed156228842e083ad11b91f9e2e1814102d20d8c5948b2515e21f9c5684865872203ac5f58c8b2e8a21944974c8b872203ac5f59579072203ac421916f01fa15cc5f58177191627ce0b889f2991705c43bb89ee98b300344974c279f26443429491249243528c4904c219c0e48d25f9c6172ae258da5d3c4f30d8e3f2a1d8c1430761224e3b7858112c507a61a094330c8e01844a4889303d12d365a68c76974705dc52c4b6382ee29125a6c17515692d1e5d384f9174526c628e85c111f524ce283850118b1236670385bd0ada47fa02fc5bb00bd21b634d81ff050a4214b7f91268dcf1d149de88d88a7b3e84586432f8e8a1d2429e416b81f6043c9bb80fc81d705ac0758abf02ee32fa075c16b01d61b9c4c691e3065e27ca373c16b01d62ad42bd898d15760cbc4f983c9133604740b285b117ba4be42ad858701fa20e454585b70d7614142f08911126e0a749b1432f82e22ad2075c17702d6273c07591e3118503ae0b58cbb18aa05044e78363011a0a740b48b290792266c08e85b102ca4be40508bdd01fa156c2c385c31072323435d86410a121c54499893b10ea21b40a9942b01d505ae0b5832f1316299c55986e71572478c52846e79cee2574489850b0c2e03f40b892f9023a27c2197c32f02d605dc4e691e3083705a4593432f82d60cbc0bb8c52865f05dc0b589cd19721f2c0b48b270792266c08e81650b622f742ad85871072322c35d85090dcd05ae197841b02d626664bd91e30b2327840b88a6282d70d8c3e5816b126a21145f996f9270a05c44ed81ff05063f54842416b930e478c4f697bb149e16441d68143014605aa2c8d6f91441106e197841b14ca1a6c531857b0b760d8c28585e1121a237c93e87e50fc216443a494b301f924d607d810f2cfe03f220dc7cb065e0d8c20d85bb0af605c43bb898913de0f244cd811d02ca4be45ee80fd0b0e5d84543895d0a0e53123bbc5bb168e39da20dc7cb065e2ac434d841b126a27b408e813125f201643bb80fc926b1f2c1978ab10d36106c14e8363026201643bb8aa70b06) (q (ReplayFast.packedGroup 6 0xf6c1f7800104920becc778aa084932804b7f8d1b2b0e4fdc76c40018dee0fbc1b182bf2c4e19f4b9b8249061e0e5c3e581ff21323cf48428247049640fc40e83291ed207ac4b2908f21863f8c93e8001300d092633e97372c4e1bdc0ff8e3301963cf20f7c8b110cd06f62dd836307f221340f783b704fe37ec03286f7076e0924b7f8b7b1c0e08142f681bd07ce586439784e30b32269c3c69093146a18ce0a189f087cf260c6978de111fd09260ff8ae91d6a1bbc0f583e720761c6c12490b084ff589c37b82830ddd07be1fc87cb0b760d8c090832d26ce2b5c02480fd03d607bc2b9827f15d207f4b7f8e070e5e2b84271861712c2242c3c288b327760cc213fd6272e6e2b8437b8dcd03fe1bbc38d8f35049642c20dac88100be03ac0da83db07de4c844d48633179e1bdc0ff827f21d64214b7f82052c62561c9268fcc8c670fbc99089a92c4e19f404d932f0596144c32e86332c462f3c0e186f693531f2c4f946f782ee18d60b889da836b220431a8bcf076e017c1fc81b51bf6581437b963113aa585a37bd605076e2e0c0e390552dfe1cac7e480df1a5d06d61fc805f01d6589c33e809b2e6e06d44e189a9265e58acb119625059617942f391df0a261bdc397463582420cb431a8ad7249a492c10285e52c2e2ba65c18ae187660ed40bb89da95af0484a0f94f9026118d6090832d0cfa06e431a94f924ce04c42c392609543048417d82ef270a0cca500ce8d1ed638b2319cf69037218cc39949f386c604c449a82fb20224f124ead6190c2a2b846e581d103c641124d4c9a91b99270e0988e2105f61c946e6492fa81a04d2440c7cb00be220411d9505078a645c588892f015602c405a805d0976238c45a810b123204c40378031160a1c6c13b89012f3e06ea48cc5af0b42042c48c91370261238e08e900327de04c225dd505016a017411d8b110b6216bc09e85a1322e0f1497580fd0ae6147408e85bb0ba60d8c9ba832d25de41b4962855b2e3a042c17982ef0262400c0198cb126a62d04c0f895312ba4a1445f891311c623d42f089b10e92533c9ee972d064212ec2408b64936305dc5504881910204742de83f9211200124d1c3af0766563248cc5af0b420474085813120064c7a440c05f125e246408e83ef27360594a8b92570b4204f42d7837b2f3e0254440852701762dbc032804f2f4125cea1c8729096a485c582488188060174c1b888086f704741f792572a2e05942de805f01d658244b9837b0136268c4d882fb318e149a4d8cb83160a2ccc4d4c725038d268e3e58363017633fcc168131126a0bec9e281c3168d0dee1f7939b2a2e04740b2805f06f6143c2d7811d0a4e2f7408585590262136438d93f286f70fbc9cd85af0b42047492b816525d60dec05d8cff000e60b4098943905f61ca458249738bd600344ba89730326070a497c11d25262134378810b05fe613c3de878528f2004c023896f02be04f4c3f4919823a16f497580fd0ae61f2c2dd805f06c60f04947928d11d24f940b29257027a16bc36680b3065a1fa404d888117ba5ee48f2971d24520bbc2f285ed0dae1adc2718ad70bc20ecc48694fd168d22064ba83b330fe5b6c3c489c28fd3143c36b92292f3e52dc3f4432d865a0cd417893848d9b017405d804f0b8d120e5bd86cd04050ec636593152bb902e693e980680bf017c05c8c5500be02e45a6805f01722ad41d88c2f01d6330c1d78cbb24f2230c5da89cf12de001445a8cbf109e45a4bcf834116ed0ec602f80b9156a03ac6618cbb0906213c64a9871176902e602f80eb0172315c075805f017222043e580eb00be02e465e8ab71232213c660981d02d6254c4ac88b311fa0ec461894bf248205a45db8cbd13a22cac00288b525d604c40368caf2fda323a1d8c92f076261c45db492f997a274459597b925d604c46478caf00b24ea248cc0b901d6017c65e848318622adc3e589d1303a254c459924112de23ce0b48b2a910331e4261c175156d02e605c839087772c340ba89ec81730eec02f80b911e62c920abc1170a3a050c2ba842b11f25cfc44084c302ad23ce0b48ab0877702e43e4805f01d623cc427891914c6314c1dd93b292330d8c48c89ed15661a6cb6c896524fa2b743f0832f152124660a087c906c632549d9895311664a149378919076a5b642ec835b176630b43c282a702420efc1984919a766254c942926f12b223f42e48b2715e205ac090891926ce03f248cc78906c6533cbf68643162e5dec56348f38172017c24188f314c62c0460896e5276523ce5cf80fd0b8223cc4f68a4f2dca5eba479d3b312a64a14937888382d22bc205cc05f01724c0c02f80b901d6314455892eb1952220c65c884f2cee4aea441c9cb15dd02e605c839090331684983411594c605d461b40b980be03ac97580fd0172213cc8b81148b8f2f9c19a4115822a298c5c78c53097f4ecc36289a912a504562e097af12a6256494288fd27fe12fc5d989752f721e24bf68ba08173017c47480b928c2045205cca6318224ecc93880b8822b23a497580fd0b82045425fd3ff24de2e1a05cc7c90f1a499425f93fd171e53ec625405f8172017c0bb85c68c1b64ec54545c782f629ea05cc0b900be0c8e0bb89f28173017c07586e701d60c8c427805f0b8e047497c80fd098204740bb860d047607fc1d980b90b7a) (ReplayFast.packedGroup 6 0x3ec9398135072e161ca8b925718862dbcb7640b1800204bc97580fd023a1f241b180b11566261c3c494d729ca254c07d9285026a49bca4c8587149e28849ba826e8163017c000812f25d603f42e0811d0f920d8c0a085c7047654141e284bb322e2c4405580b100ba238c45a810b2f3e377c48c83e70262023428a80310ba6535c3a494cf12a618ec459928527ba1aec39788f7120209dc0dd971d054e0bcc1af8ed7041a3a722e9cca326f232622e3d2eb01fa04743e483630ba61e240b594d70e924aec51a813512ba0e5c1d789751622161c47a816524ae2e1c2d085af0b8e2e847b686cd0fd22e922e9c11d0b7a05041b18b0f17660ecc849808d125230b407d83c10262495c9978eb489771b7ca23426f8b820d8c5598a8504de281a240c3af076a2bc2211c11d315a313a1f3c11d16850ede2d386d686134a2c9cc82ff05e20c22097c12f07210dee60c8175149d09fe4418a4e836321340d89504825f017c097827e82af2134936811d036203ec576816482770ed43e485c1022e1e3428e85d702ae4eba000c13b000255e209dc13b01d60004568413b875a4bac1bd8001174603f41b18001023a15cc28e87c900be0edc09d823b2a0a0f14c8b80b5162202ac058951700ba04f4471817714ce290c52f98ed23ca2554afd89190682280a09dc7c902ee299c5218a1529ae0ee409d43b786c6000408e85730f9216ec1e0928f1916059492b85af29ae24d44a9895d026a12ec94289130ab21b349ee94d50bc10dee02f812f00022e8a097c11d109a04ba184c589023a1e544b19397066619a4b5d427f909a4c8413f426f8c8e533a0e0c84d24b506f627a8c60800300041c8406fa3c258348084001800203ac0378b0683631bc4936865d008e042ca3c406f80de645c00080eb036223741fc800503fe04742de92eb01fa1f2c1b189350e9204c4864900305fa09220d8c11d00de04bec8b85bd0de249b480182fb140101be00080eb160e0fbc097805f023a495c9cd816511c606c405a805d116a042cbcf8919026201bc0188b050e3624046ee41b1a5d603f428e83ef273616bc09e85a1023a495c471951702ca017c426812f00021f2c2dd85d301d60d8c2de81b12f3e62bc4b981bd008e437c46e94d70e92254c4ae88b3117e244c47a98690c2e5cb41d58481184906f609882fb247506c602f884d06f604be00080eb160e048400087cb07820594196819d07f204841e0832d02ca013c92b88e3251e16bc0da80eb27ca4d9c07e85bb00be0d8c6588b050fca1ca438d895d1fba244c97797b90036185c2ac891909b205dc5f0400180be000444085bb06c604bc0de839707de09fc37781b105fa0bec1779619038201c4137896512d649f4489981f0d2e1cd439684e30dbe178430b85150ae23722137d26f27ae269a0e0d619179e483cb0b83090c2a03f439686752d3a09bc1f341b180be2204000812f037a0fbc13f86ef072e1f2c1b181c1076e28045e781fd04c65e7c03881b10c6607d44a994d70cbe601c07e8745065e108a0e0c05f1102000409781bd07de09fc37783970b760d8c33e809b005a4cbc7a7807d0382219c0fa82790d76486c609896524fa601cc0f832f0c663dd410c8ff890cf09bc7b4873309461cb20e0cbcf00e6144c0e046ef87de0e5c3e585bb06c6340c09880fd126a0bec2b989a713521e3493781f312c2259413784e324fa2ffc398427f84fe197433496192c1e47845e7465dabc61ef417f938487cf078c0e4906a876f47841318a00838347840e0910284ff1624a0f961b026106f6097805f000222043e5836307f2213413f83e7076e06f417e82fb0062565432e818d289a1bbc0fe81b112a6601c31994d7065e03f4211c4230a8118ce4d3926f12ca4ba4a8481410c651bbe440805f000204bc13f836307f221341f383b7037a0becaca865d03d606349c282ef05fa1f2c70d82770e861aec38d87230dbe167c6098757261e259407e88df24fa535c4d8465dac320bbc17d82fd00be03ac5e7920f2c2e0c242f397350c2a354407e865d04122b64165932b0ba119766e58fab03c641dcbc69364837b16ec0de8b8287cf1f2c0988dfb126a0ebc4d3427f87f219f413f81311e9e4cbc03e827504f636740f5871b1b9a0ede1d783b5065305dc4ef427f909a1f2c1b1893502160bec9f789a728b201f41d7827b0e3637320dec1fd0362254cc0f86971a5e08aca8041b191664a14a84926f27ae050c579412f86c603ac02f8881000204841df832d15ae06d419481bd26ce03f42b981b3034a06c491687cb0b7634145e783b72b2209fc1f3810b05e253e4b03812f00364c343c2879904022584c0885f909c65dcc39743e783fa04849c292670662161c15382cb06ae082443888bb2d3e244c39784e30bc109fe9b380fd0f9609fc0fe81210f964e1493383310b0e0a9c165820910e25a7c39784e30c2e242c48688b324fa0d7ca6b81411bd90ede9b380fd077e0fe491687cb0b762e0c6588b05076a607c394871b12a6257413d88d7076e09fe49a827e876f147409085bb0ba64e1493383310ab2161c15882cb23a6579c26c84691c1227c44f2891d13cd0ca60d283bf07f248b43e58f4f005a4cbcb64807d0b0e09ec933871b126a373413fc1771bd906f60908107055e617a0dac12105f60bbcc2f40019102017c07581b5037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25944b3887525d223ec47e88f902a60d741ad868100ee03b408c831527f203fc155885d26a21d3431f890286430474075817500020e2c1848c75064231e2184c001071605d407592d318da30dc0a08c3506c620b42c48847270a46b411b80fb18c6317443f955485f705d4000838b01d631e40978c190f1a30dc1d787cd0bae05044db89b906c64c0c9698c6d0a3a170c17d8c750aee3e849378b0d12ca259c4b4811d25d223ec47e893706ba0d6c34080772fba0aac5ad98af18ba19042258509053a1e9c42c871508021d3435f42fb80020e2c0ba80eb18f204bc60c8c37260649e497d82e1315a1624000838b01d64c0c0ba8c35023a506c09a900302160bec046829d286a108c024806532962d6a097c001071603ac0ba8c35025e0c240da853c861300041c5817501d631e41848c7502420b84190c17525f61e2461b87cd31aa4ba44b298bf18ca07fc2de946911c64342097c0eb02ea00041c5830918f230dc61a836310aa04bc7d092fb161a53cc09483cb258a02ac05a810b1bbe02347d4851911c63c42184c0010f2a20b43ca800102ea0e2c0758c79186e4c0c0909293192a4bec17982e085ff0d2466442fd883a3e12179c129079653e2178c11d2ef6041c0859435271d0bbe08e855b0ad22c4ca1a929f31d90a4ebcf8a9a851b35bc6e2907684df00043e793eb02421e7496e9771079a0cc419a86ad05de4f8a11bc667269108d60008c4d0b9e16248bf40eb80020e2c170817b01d508661498e3881d703ac000838b02ee25f452c92d314e615cc2db821926ae06d411a8a7d074a29e43e6878912c213d42808a71292a29ba10cc00102ee0e2c9698a730b6e15cc08e80eb14ee142c10c8a790bc2242c4878911250a23f449b826f14da62bc4ff937b2fba1aec11b8a1f148909be000817707164b4c53985b70ae6142c10c8a790bc2244449b890f26b6242c942829d01d64d8c11b8a9b0f0e5e7c538932713fd08de52c8a7d16ea4f5c05a94f307490866000817707164b4c53985b70ae6047452c897d01d64c6c2c48769315a4a4c53e813907ce042c3e68059072e50d42118219305a29b20dac11d00024fac1e594f315ae0cb40da819d200606cc74d4235823a16243b498ad25264b0c0858caa8433141496695cb121e1e142a7935b27f503ae0bd80ea83870a04b7341b18c822892075c00107160b84000838b25a604742de80eb266a2e8c0ff81b1043220f40e183d90506026c53780911d59070e000838b174606c496980eb043220f499a81ff023a16f41ec809b011a3b0a0d8c00107164cd40e180eb023a16f496981ff046a05dc5398a77051a29141d08a7920ee142c30b81b11216243c51b88011056229447e963f20fe42041928a6f0df61b1c4ff907d14e25e7cc57946911c6551cc05423583fe21541ea908529ea0a1461541c381d60004969838b0386554c10cc86d266a05dc52c8c0514e60e9c53c85b727ae0a0c2cc896901a613d428085071132097c5388a6f14da1aec23a9900838703ac000811d0b7a0e2c0e19863282a0f3c51b8147036a238c58241c381d6000408e85bd071621540bb81b1980a0a34842412f946a32543c48c7a81d7000408e85bd07161624949964128360bec07583d502ca3d3c58287ff140103ae08e929305e21624a0d80010ed21e541848c8681631f3c2ef920b11b216f41018085100239ca000c00101622d3400080b100be03ac55a808d0476273c0b48b29023a25bc9759505162212ec1e292c5322e32fc65680ab194a042c6ef857711c604c4646891900b249dc64d40eb800202c462a8bb503fe03ac66187cd156a635445c889505060d8c0468235030a22ec0b48b29046e21ec0a0811d25d616f465685c302a603ec0989003196102c6058800101d61b9a058c3ad0162000419140b181620004097817714f504be11d811d0002017ca8283c5322e12ec58880ab25f206c402e813d11c60de407e88b50a3a24640bb9513154657ec54b40b18162070c1c880010982047400089a3025e4be407e85b700020d8c10c8a55157e0a0c2cc98650a0e0d0454598af141908660a08a3521261e2461941c381620e4408e800100be0d8c1e0928f26ce2b5c2de832d251a495c0b2813d0b5e400c36687e9025e13040ff83b302c23ad43c498f6825f05dc51340b180021304058811d25260bec17f85890272000402f83910b7a2134a37865d2c0a199cb03801312de070c66340b180be4cf41c8400181d6000405884c3025d055e4dd85b2825f02c400080eb156e23cc05880eb000231e455b89d100be055c660811d25d632bc3a4812f04760f14c8b88b509762c4492b810b1bbe329c4718c8f0916246464e412f823a2adc0468c5713a22edc94385bd050608645f1812e843304741e092ef15ae5c7480182f31d81055e05880eb00022adc62b815700bd02c60588390825f24a407d813120063ab2058c0b100021f9c058812f0f9200041b1826f064227b40a183b52db22594974927d2a125b5ca6b8a9101fa0cbc2c1810f0fc24ab4109821905fa3fe41f78fea86431e241b18a3531160c8424093b724e62594197927d2dae05a458e4321877e04840b585c90f120d8c9b39385036a03f49b9833112aa1d24a6782f329620c84563426f88362aca058c12f00024bac07e80b10b8204741b189b518a6298ca728749299e) (ReplayFast.packedGroup 6 0x1b4033801b015a11f49e946338b124d3c99c42f38b0e4fc428985cb082614ec17984af2f164f022dfc10b0b7e04c2274c4e929cd0cc61988857293918c627a8c668c430474a088589079e0f9a2eac0190806574c0884011a5f204c42df8011079a585c2f482bd0001174e1e288b48b8f0cf44e945bf826a161c039800b00620f3202bc11d00ad14f637d911489d3064c30a8e1e89cb254407e44c5829a053c74444c3867a0fea02bc15f00ae47c2260c3c52a0a545c0d244bb9ae21fbcc38448d908620ca1d8c81d12ca4ba41d8448b8672367a244c3c109030cf41f8446982ea0e241b88c3c85630ac4274444b9de21e9478e443bb12a4582211c18b0619099e0d482670ed5107e37c89a0848b01ec122441d907a3aca200c03723f10bce20382f285e30bc4941429b84560a6a146c61f05190f6603b95b087ab01dc90043cd80ee5a3a1dac077266d0ec63e698d4875b04a49f642d589ca12220efc2d503bd0e5603b848c872701dc082438f8bfa33321c6c3ef21b90bf63b882fc87174b4c4ec437980ee4c2a1afc07705750d7603b94b486b701dc96c430b80ee0c2a183c077060d0c3603b830c860b01dc182430380ee0c0a19ec07707250cd603b838c866301dc1c7432d8952320212bc07704ad0c9603b927e864301dc915431580ee58d2184c8471b9d0bfe4238fa285f7545c8f2405f80be5c7a179d2b725290bc662684c48557149421d42a1908e2b6a14dd3c71d150a3637d864880030004a46426f800218c212fc0772d0d096e1dc8984846f35b473f423586ea2daa0dac1cd0c41069605a805d286905bea7388712b91050e9bf81a5268a09d2097c3c501d504660a0837102c103fe1dc92e081d701dc1f840b187f601de000838b01d601dc5aa80ff0002046403b80eb2c822acc531838b14ea554c9ab837b25f60cfc14081ff26ae02c208cc001071603ac03b8a7526060a6c08c8a9101360244b9787ff1db102c6058907281ff01dc075800107162d5407f800101d601dc531838b14ea2adc1cf81191522026c048812f06f6050c559968d067e22444b6414380ee000407592d3154e0464548838b14ea11cc4238a07046e0cf4542841f22c904be0978001071603ac07f8c35036904be03b80eb0002046454880910136298c1c58a75156e0e7c97d81ff023a04bc1ea84831d6904be08e80eb00020e2c97d807714ea03fc5318ab7073e04645488c3506c64f940978ab32d1a1e240b0858b12da04f454e88c502be0a1c293979f140d04be3ca882c81ff0004075807714c60e2c53a8ab7073e0464548836326060a6c34e80ff144202442818b5702de4b4c54e89ed154e02d42df812f06f61e3493796b912ca22bc46f86bb17765daa097c07701d6000408c8a910122026c1c58a7526060a6c1e58eca823300041c5812f02861f3c41e811907b1050e097800101d601dc531838b14ea30d41b18ab7073e050c14c823515665a344b682e1118a06d41f6833f06f5050e00080eb00ee298c55b87cd071629d41cf812f186a0d8c97d828103fe08d4559968d0f1205bc4b6816113da231409e811d050e4e6c0af8a0707aa0284bcf93e50762149c54e412f80020e2c1708077000203ac9698aa7028659045598577025e0e2c9818a6314ea30d41b1878707a22a7427b825b06f60e64150833f140e0bc428c916284b701dc07580010286590455987cf025e0e2c53a8c350f3a523c927940504de33b450387ff2b2e00dc17f4143825e00041c580eb00ee29d4981829b14c630d41b18ab7073e05bc4f6811d02860dec9378c1d12da281c46283ed067e5e7c63e8ab2828701dc0758001156e0e2c53a8a63260605bc4f6829b025e04741cf8c3527d64dd41e58395220e472442a86c90b1232dc179800717b648f40169502825f00041c580eb00ee29d4981829b0b9e57f4531836325f60e6c0ff80ff156e1f3c146812f149e0f3c0b789ec825f01dc00080eb06c60e2c53a8a6325f603fc55b964115661f3c0ff829b2bfa0cfc8398d671b8903b62e7920b2dfe03b207fc1ff07360a6c3e686c527fe25944b4896d25d222644628c1506ae096c12f83ed027a050c18980a113da404c52740ed840a080cb138085096a179c0048d9b084901de000838b00ee1f3c076883d01fe04668aa82e081ff00041c5817501d601dc076883d07b2318c0498c3725f607fc170809b050602c475640ed80ee00041c580eb186a03b407f82e1023a0f449f488b481ff03b4000838b01d64c0c0ba80772c8231d462e864105c20a747d4878705261464c0d40ed80020e2c07581750a7a00041c5817501d630dc97d81ff00ee02c466f9303050a1f3c2ee808d1d5a626c471407780020e2c1708001071605d407592d318da170c28e82fb18f230dc0978c190f9a05041b1811d064201dc63180ed18ba161c8ee8c650baa21cc9b0955481db03ac000838b02ea31e40978c1905f60c8403b8c63023a4b4c6368c350916319436f80b528d2057c2d7814509c2156421b801b021604d203bc001071605d4075808d25a631b41848c750b86147461b83af0f9a175c0a083630b9e1aac03b85870a2603b44b293d681db047443a88fb02a611a407d84b3200604ca03bc17500020e2c075949518ca02349698c6d061231d461b89b713720d8c62e842b0aee170c28e878d075e1f342eb814124de)) (q (ReplayFast.packedGroup 6 0x2c4682800d24da629c2ea40b1816226340bb89ce81632e442e380b12cba17d42f586b1071205dc4e5833d011a1a6c77d40b18bea17ac31f80b113121ac434d829d067a43d231fc37312f502c64c3805d0b12100c820897f0a0e2e4442685db2c9202c402e800d0bee00642f582b912ee065c4aa898f2b9e2b7c31f890c92ab016c95748bfb04212bc28786b088af115c9519085043a449a441c477240a12b242ec76d22ee0c32419c57b2cd10d862b985b706c1130e42284c290371d143ee8c40902b16ecb6547e7b1b64f7a3a6c10f0b061504956830d0e9a206c90c43f587ea12023d4c2290426428485387a52121115e951820f0452431a227c44f08ae15ba31bd3030d3a166231ad7470c6a40bc10e8fe28c6b085411790c68b33318c0ba8a9086db2f541b68c368a7b0e0c1b5837714b11236246911122361bf488e448d891a1c1c3809122891b14f48894481a3661c1438591ba87eb1c0c38691b6878705dc08243b3841e39e42948eb68647089c10d8f7b0a5241e211bca6506d628ea02fc1770646017c96d8b03064655dc1918237076618d41df80eb21fd0ece1d9832300be2b2420d43b387661f34191823700be4f5c4b292e9078603f4a5b92d305ca57e42c788830b310f0e1d993d712d6244c30b8323046e52dc4414393850a1b140ff93ff07664c52191c05f322a1fbcc3a4237846e0f0419184bb00bd0c8e0758b34846f05dcabb805f1592106c5e78177046e0c8c1d482e506d64952191c05f25b62c1c0bb823725a603f4191884b1ae218dc37b4323846e0fea18ac3bf2c6108de02f811380ee0ea4564803d0fde2f3cac2841a80bf122402f8322817308cc89340a3843641da02fc7db09120f0c03b87db0146476497e805e81470f0c03b811301fa05dc0518b0726421f9c3a496030b224edc1b980b912c9028e1e18077022603f43ed8177160e428c051884f08360fd43a4839720ad028e089817707862c1c09080fd0ae61e542c4929301f612043a287c1046e22fc051423797a64e64b0c831502424a4c085807707e21c4c1df8f692dfe21741c98237102a3c12240c7c917f64ec41b9869b14c90f0e1e186ef022603f42b981770b7612041728b07296e1d441c28bfb300e03ec4ae928b122623d420d86172e5a533c21f817113c912061e186ef02ee4c8424643c38fb61ea41e184808f53044c07e85730fb605dc1728b070ea20e143d48bfb12a603ec942928b109e106cb3b93b68f531d441c2944f12c11606ae481c7ac4e2b32089d3670fb60cf4c3a85810226071c3ed833d031e556442d80371c3d071e3ed833d30ea16040e38113822605dc45286ef0f5220ca452c38506e628b20e3c7db067a071cae48acd1ae2589a0e3c58102261f6c19e81770dde147c090858307f60fc46b894530e4a0e5cb7f8d2d19f6071c4fe8a0b13f2229450747118e224372474c21f2109123620d82e5179e2c1c1c2848c8e2757240d18acc8dc72b34ae4807d2c4e08248af86e32ee1160608987db067a5c7a246c74b068e4e2a0e0c69b053a5a2a089c795091a213492c81c10b02518cace87db245a0cf40898248891b23a4ae2848d02ee57142dd895502e227bc4ee89f513b61a6c1c286c5050a607c4ad89370a161c4a4b0d807157925563ed833d1ae124d61e4848090db21b44338a4292531b1428294de923b533448191ea9233172cc7e491794563a1c51d49039856141452341258a4a0494a7548ff9486344c52d42c19cbe4b2415b41df9f36077c16b82c11edd029631180a5014e27a247cc87b1805216642c8b7290cb219461848e38f1a11b2400c1691001237e6418917191213f464b48dd8772162a461cadd18921d1a236c50b08d90336bc08e01019a036473a43618d320d84aa648bf877e4dca45dc32311862ad245cc70721e5195e32b982a916b1d24b3e406980d25c02459c065323922c651d8a41147a284457f8a30915f49746248bfa910705c444148a5ad82604a419c7e7160e1bdc17287890e96601c4a99285293260544f0434f861a03cc18240a3914a1e541a789ed1562288455b8a6301460a4470e883312d2066449b928b296e04842c48a850666142417c93ad29490d3e85186350b7652dc0b889f513c20d3c4f248a58fce22948518ab0914b22945108ab713262bfca5b8a84914b16ec2bd850b0bc2242c942817113b627d4b6689e090d3141cae748339562288441983b3262e4ffa07fc341033649941dc80ff31b2259a31bc17113de27842858bec87274a2c9cc802f0f2a04842c486371b423d7443482f5038d0d8e1b1839291231564bcd48838a0e2792440d0db06aa42120f4c28903d121fe5338a4314d229ac43394c690f70db40824195a9060652439c8670766284a436c86714260ecc52b486790ce0eac1dc8a6a90cf28541d78a2890bb0a8c6d2405180a228b242cc28905462ec2419ca210d8a2ac2416cb07156d20060b88ab08fff399c72d85291c191fa61c3810488371f9c0bb841a8fcf2944559477182e205a4527476b85722efa3a6c30d060e0bd4c7447358e8a4f82246c3c309191bbe4228b228dcf08ac87846df8d061bb2366c34105123d420d3c5cf2f95047e08f8af5034d1afe08581310d0300c4017830c8cbb0fe4324c7ef0679108e085842288db1b14a6f42f388da0bca31fd27d16cd11f62c486672972) (q (ReplayFast.packedGroup 6 0x1414a7040a9801a0144009805f0152294c515890312de2e7c14286c5314e03f45f98a5481530034009878d0152299c5168a5b173e15e461c896f01fa0e5c2db805c81530144009926f12ca25ac93e89131cee02a45448a3d0a0a4bac30b80fc815300341ca805100be02a41038a3f0b7216dc4248a3305d603f2054cb9f314e183407e40518026017c5328c2b150e2ae41d7878d0af2005c51d98a71576141c40a4017801a047461c83c50b7a29944b786f124da30ac15f82a9254a616419e87ef20a2400c8a14013801a017c0288013002e03f497580a914ca30ac51d82370ba60ebc93782a9056e288a054c00d002601443c4805f015206c452180b10ba60dac2c78161142506c600687890af6017c19d81c10362296c2e983af24de0dac1548a19056f25940ff8b7c8383003419d88170b1e16340aa8a5b326a174c436415586d661ba054c00d002e03f4975801300a2205c3d1805f145628b41d785d31161005e00980510f12017c2db80b102aa02a410381c114b623fc0d88749068229a400b89fc83830ebc285883282ab01443c480130b6e02c45328a87075e141c419401380a2205c3d1811d02aa017c06081c101fa16dc10380a90e9e299461580130c0e2aea103ca2b145a28c43e683af122d0706006800b0012160c0868951256e04cc5b785cd0d6a237c4e4851b0062213c5dc40a98af616dc3a7988511fe291c19d94ba80a3047402f80a900a2542c4328abd151a0304520833b036216d42db84e48183001c08e979f0b7d01463d1811d00be5304028979f02160042028c00d023a266c2d0895101fa0f240b294c1067a002c00487a300be0ad4028877d123a03ec1648b6f075102a6006805f01520304a85886514d62af45468a4106760dac15485d325a206c451489410b1e16340ff83f681831e8c08e94c107920cf492b81652a2e014415a80c10203160c06fc00d07cd030600681110efa0b245b7818e815301dcc36800d25d603f42db8077023a017ca858865157a2a3432081b10ba62fc41a08a290e8a1d245078285174e2b0cb458aa501521a5c083935d29ed02a608e94c100be4a4c098813500b201ac80185710b0603f42db80a90c2e242c486890f250a47a447e935b01be030400b8abd151a0a7432084fb2d16113454c8697081232d206fca5314ce49bc56040c180be542c0608865110a2902060c5b7016249bc4428a2c8153138c46f8c850b9e4b9a00bc00d023a62bc02f8789102e15ec03b92d32f3e03f497880b1015204c403290030ba60bec43685bd000a005c02e40b1801a017c40b8a431856291c2e987cd10e6572a054c00d00ee4bc4bcf811d315e017c3c488170af6174c43680a914b628544948a64815303ec03b92f125a603f408e98af0af649bc419896523d214b420484e311be173c642946908ea4fbc257405d88da299200bc5b7106607fc14180df1d59004e009857b28ae2504942926f1296244c07e86170a1613d45328a5f23b6140452e40138af6515c4a191e908125cb407e80170a7e1d7c2e6830f00ba047415b8951274a004a02ec57b28ae2504942926f13c1005e00b857b28ae250c8f480fb29b603f200bc57b28ae2504942926f021204344f08013801a15eca2b8941250a49bc19d88170f160c3c08e85d3142a21b440f93d50d761b2c2c68a5f2986149c27184de801b01742ed80b1001a004c2e68b9107fa005c4c3805f2cbe25c42c19368802f05dc00680130b9a2e441fe89b506e24b4c0824013801a02c47b880130bea17ac35b95af139e261c4df83890d3e024c19e8efa8027004c0bb898c8027004c2bd85f50bd605dc05480170d6e2604080898909fe553448680c1002504062dd80130af6165427185e1121a030635e9524802f003402e8403080e17d42f58016815300340588f712b5d005e2e588be802702c4054400d801a004c00b8994813334d42a5401782f6004e61a800d8182261c2fa85eb0b2e004c35885f10182003400b8099012a16ec058805d080612c4286898b131207044bf40998026005c00680990bea17ac2cb86b10182256a00cc7a52249004e2f880c10bd6165c02e800d0bea006420280170026081ca448100840f17ac2cb805d001a101c2fa80170bee5a4c103863f013225da31fc05d080e17dcc8086bb2d2625d49e985110162100c006898f131651649a584b10506037c38d8ed88bef25fc02f80fd131e25ec4bc45f18182165c4c6459580ba101c2028f8f0c7d040604c86b712f903062cb8177139e0e2405889cd018203f42fb85eb0ef2003400c85f100ee04444d681972652040493a8f770b2a256411887e08be317c42cb8177139e0e2405889cd018217dc2f587790bea46ac42289cb0d625ed22f8c59702ee273c1c480b1139a03042fb85eb0ef2003400b8363012a228a2cbc59701620174201800d080e005c2f885eb172203f44cf8095106e05dc1b1808d113e476c32a89b50a1a0dc4ad6866f1df1227e04681770bea17ac4df89b506e23c0442589cb0d66227a41bc00d002e02544c3805f12f220dc201840709c6140432a898092f7141c41bc61712164a14937897a8b2f260c2cb8b448bab175441b4983938253040bb8b9292fb58b431f49778d6e18fa4b9c5792a9525861178ff892b72624b9789808c7f00342f58e1f160a01dc0cb45d59c9e603c76c40b19722) (ReplayFast.packedGroup 6 0x28e41c481048a972acc55a88ef156d150e42283da8a7f083cb584019a2360064872453787123232296c52d202e37a4879452d8a5a0884117911a8a5b40a41148ff08a4f1394293907d043a43ca293c527043a410c0e8838c8a4f41cc0e8903489cb4394272911a8393149c0e49413039a08a48b945278a4e41a40f190588a4f08a4109903889f7446c87982331da113a610e907889cb074482544df852e1232263ca4f06e2304225dc263037112de13184b689170e244524385a1ba43a41718fe6868f0ce41a38c1a86ef0e141bb8a7a88db316c62e8c6509de31ca226c44d1a4e369c1688d88889b113474a8d3c889b0b0c16e8d94881316243e04407880e3bbc1688eda880f0b0c16e8ee087ef35cc9be8d1087df3c7478585291d110c862e581892a76150a150cc5d02ea2a12118c00d13a6213499082310b8e0a8431986a107b63a9c5824231a6420cf40068077109a64443198f2b07b6555c93640bf817e407c74f8233205d02fe05f89eb234902fe117822d1e35027619e800d04620fbc49f85e9007601dc8e18321089a0fdc1ca80bf0fde101c44e8fe12d5e02741c580fd081211b40bb8a950d3a2ae2204c74f091640821f7c33d081203f422683f700ee08c495f80bf07de026c11b8fd7097630ac34e8a4902ee308a1f7c33d0fde11341fb8395046201dc187920307de56fc7be848b8426563a1f7c33d00ee08c405f92bf07ee113420480fd046e3f5c3f78395026241441f7833b067a4d0c1e2841a8813113403b8231257e3e1419e42378812408411b852920651026109821f26c90c861188077031e002c0c885e906425f3422683f7072a02fc42d82bb1f5610247be446d99321a7465c444d801a08c491298f1001251ec0058b6e8537102422682c505363dea226cf7f1d5d10268078213043e0b14762440787163b9a201cfab07fa0b141f3436f86de100c89982d322f5101603b8fbe88070dbc16f82c5229d0ff686a8edf0422422a1fbc395046202fc324917d07ee46f4912891b1f7a0b148a843f785be0b1c7de8fe122a10fbe778822b21d50f9e8078f8286df3eec7cf82c71f4d07be0f7834a86d7400486a82231dbd08c6118839486bf14dc2e8423186be0dac11880bf00ee0cf467c87ef0576481c3a0880b0b9a3fec43e902d05be33221afc36b04621d542f98cf906bd0dae03b823106d6351c1b7865c87275884674436f877e4e7a1b5c0bf160908c605f8231160a08c405f80771fa23324b2d82c7058a40b443e8ffb24920cf403d807f0fe6366c68e8d3904263482118c65d06d602fc1f7833d100e1fcc11883f706de0e4c7d78130872740041c98f7886df08c49058d2319b60dbc1f343f7a416347c69082cf07cf16cc0428c7f078a080a118c3e71a460fdc1fe823118123b1a1fed0d5058643921fbc2231ad10f9e6c982ce87270b1478b436f9a3e4e8466c436b9322348c05f8357935e401448f88611dde0b4474842eb9ffe4094163900a817f01dc35a87ef0fea2024402803d05d61a24ae197b7241621c4359940d1bca02fc6b242eb8d6a0bec40287ef29fe00f403b82eb007a026c16442fb80ee164cc6394d085d75ccc17342c99ec6450a15bc177192d092683e8ebb1c5e089c1158223214242f47ed807715a508deb508eb68433177c2d941df83be3dca103c78d11b9070600694a2836343ac84c821322f90586254891882ab0d9c460821881632fbc51f40a983f260a40f9405d820a0dc45e8405187b20ed4c4c8192802f0f1c075401380be005c028801314ca30ac55c8a3b0c0e055455d94c11579004e00b805f00ba299c5218013001a161c08e98af07ce27f41e4800501fe29aa02ec051002e047402e81610162290451e80a924de15ecc578bf712cd02c6006805f002e014402e8161023a055456080130676161cc57813507ce0ea49528397078a02c20b0d4c1126902c65208a29141e4a5cc2a405d802e017c5298013001a161c02f811d315e0f9c4fd83970792001428584c710c9014602f8051148601746154051801a017c0608017023a177c02885d300ba28545338013315e161c36689fc80bb003402f80c10ba604742de805f018201dc02e98af23da400c274405da5d603f42b982bf002e004c0548ac10eee530455f4051801a017c0608017023a299455c85d3002616f451198af23da07fcb0294d31411005e006811d24da1bc45f5802f002e01dc5cf98a701fa15cc2db8051187225bc2e983970b7a01740ff80b115760a0c1b9907480bb29ac3c6805c816300345f58c3912de0e5c3bb88e31585014602f8a4318561ddc52a4017801a49b4378802f023a017c0588051325a0ea400b8161148628ac4fd896f0ba6061c14b81ff0b7a3f3a00bc0171475058602f80b100a264b41d48161145a122c4fe4161801a017c058811d0de20144801992d075249b4017926f12ca49f473b8155147e174c424824882ab49bc4b292e9075e0dac154815506ae04f40ff8b108163003493692a50de200bc5f5811d10ca29ac55e8a41055225bc2e9828503fe16f48384051a4da017c9528051015202c431481611486291c4818a550af21a6c1b74161801a0cf4a89926d0de200bc08e896f0ba649942de896524fa2dc4c2b8a688163003493686f1005e047402f80fd022215cc2db80f12a2e25bc0af83970d8a02841c98a5b1486)))) (q (q (ReplayFast.packedGroup 6 0xb741618d96931334fc1638d24889b36a41688d2882c32efc22689af02c25edc043807d080e34a4478833d177d05864c882bf26a63b9c0b0809a880f088c20346ff8dfe262487290d5058a3e4a4c4c98913160b147ca86fb1f21262e87186fb21cd262686b86fb21a51bfe4c486ff0e123ed48a482c522e926268bc8989058a3ecc3818fb89313451c381914c930f1d043ec49858b12258a275ca8f0a0213ac64f49838e365014428498190820e02067c0d5019237d2061c0cf018525fe73780e729b1238e38c872511c525f6a6e844c864f05d419344cf8bb6133a4bdc49f239d25e6898900b05a245c2281c5010a062162318c63112ef142c27b8c6492eb11b40ba83f492d701dc6a341098212006a457c5c1115d0e5603b896b072a2f7a4b8c5c124b925be2dc83af2da107d64388263001253440fa496b82ee25ac03b8395145d25ae1ee833492cf53bc937491f945a05d45e440c39a6239bc0618ece85fb247c17e9101041e42ba17ec22905f9247e8c3909b042643b2282c37d2fca29d21bac375156a5e8c53a44f388d2247a1bac175186e0dd463b44ef8c2a3972246ccf7044e361a240c64907e10fd61fa8a9d09de2a121fac50509e62a0210fd021224a087c76b436d891a0fd43848480820b05d40bb836d020918362f684770c19256e39787310cd221424a5c6390b2924fe0ba8800923f247c52c837314f524be8768ef30422426a492c8510ba9164e1c48592923f0dfc1b38a6891f3180421f861f1249236e7718e8905a63c7231fc63f0e5920060bb8c76839f073c82140c190020302008c01114ed207e46d896b103d216e9f783251dce172c8e24859956220040088b248ae30bdc17a82368a4f1af449744898b5616942d8807b248e0f26997813086c75bac13b42e99ec220ac7a942b5a8924c0a0b5c8010a4e030600881771649004608e8177260631441b8801106c623e40608bb10b7a0a0ca9740c19ae20304260401182ee4c0c6288371011a04742ef8beb13360f24ab08cb90b62051c0a28489067a32ec61585c90f160044ad182b506760aa417494bd1dba32a42b893c0802305ac41980108a4f149c53b89ef00262ac23b8c11d162604d44598107034a1bb6c4e801a8a4f05d40bd8ab089bf21843e0447b88f62aa4555864115050f9e66f83e7041e083469543e79ad6085468f43b384523c4a1d4c3a91d8a083c75743a9844e086c83843238646089c1078df2867321c47e043239bea086c7144315a2ba1e948cd42fd843a41da089c2fd0226446a17ec20f045242f2139c91f04e6089c1148f091e3214a47424237959e08dc1f2947504223e04294909c84e7309c1199364846f0c8c1d993648033006411b821d30124f3486e4237a10641cc3d2907c830f08dc0c3963105fa00f470f80372c4618649ae8195a8b24f0a0c3c2fd007a09ccb0b8619101a20fc0c3823707b60652139cbcf030e08dc91781310076064c3078e20846f0bf41d4803d07e20c5442596bd030e483c01e8237067217942f3860f07ce48343aa83c5001e01e40dd82790dda2f3c04d8e2104e60b2a1f3c3c5232a00f470f8fd3241612f413589b3179e106c5f2834109be30aa19cc1932c460144004901d1c3d08de9128619046d0c5601e83fa830f061c17ec615032600ec11bd6170261065601e83f0830f00f40c386192c4606520c3c03d030e065670f831507e1061e906800f2c46179c3aa85e52c4a00f49ae928f07522034425805f179e03ac1df81b910b2149a089c21d20f900f603b803d0226061c9079559245606440c797cd2b3a216c0ca82fd046e03f2194c0770fea201440488712b0200245bc8d0c830f044c1f3803d179e061c49f894b1fce0ce43b8832892970f9c14a8bce927f061c13f8339328d044e1f381128fdf12d404e43fdadfe612440543e7a68600141f3807707fa00f4795922b056a24fc14182ce87fb01dc1e0894716690f9e01e80770fde483caac8191031e5f34ace885b1f0a17a400580fd057608de11b8c2707fa0f9c8a082d3042240823f7c7ef1d4e251e1e293428fdf1fbc500493f806a4fbc49ad45900f64f0a494d3ef1e9e01ec096815e924303dc1e682b4923f0f94a3a822b1f5a463c29491a2923b076cb0a8062834f1a3c2ca400d801a069a48bc00d2a911986006866080af003402b447d801a11f2481c00d1241099e006826685df00341774179801a05e220ac00d082923fe006945e91c70034a3948dd801a532220ec00d0839232e0068de28da3003436848c1801a47d245fc00d25a922d6006944a916300349ba48a5801a4b8a451c00d2429227e00692a0835700340d5489d801a63b243ec00d16d921ce00688ca8a9b00342a6486d801a4022432c00d23a50c26006830890c3003495c4837801a2272419c00d16dd0bfe00682fe870300341c047e1801a4d623bbc00d1a151d7e00690188eb700343ad474f801a5dda366c00d27711b1600698aa8d7b0034806466f801a4c12332c00d30211976006975e8cab0034818463f801a5ad2319c00d128d18a600694228c1b0034a0145f9801a5742093c00d024d17de00686648beb00349ca45f1801a51aa2f5c00d26bd174e006929a8b8f003493145bf801a4b7a2dbc00d2561165e00691c88b2b00342fc401b801a006a2c9c37118a9163e04e83fa8b1b170445a40b18162) (q (ReplayFast.packedGroup 6 0x7635a8849030e0e2ca7f87df0c2a165434394170ffa026ca438891003a5d8c2c398af305a5a6c2b3801b13672f940409204803b5084a8f88df0a36331400e4987813a1ad404d883f0ba9095635a94c102d602742ef87df29fe026ca7386150b2a505c1fd83f10ffa00141e2828504aa090c6b58a0484ab05ac14286870bbe095466f8ead210248140a7815b2d861b0a12ac5df0436338c76a920504aa056c735489594ba0dcc54b48799ac2360c1078dbc903f157c2a8479f8ac215942a8451d879248146bb820f1abd0f2666f820f1ae909163cf98170c71045e1eb8849006e061435d84e302d61854a0b89e90fda125c08b83f50473176c26d855f137d045e24b83d701fa14741cb84e302d605dc2e182390d2a314c6088c571602136cb8294bf022e175c214881e8473125c34b815386e2050404582450d7a503409a80fb02a621e444a829d0471097e113820f1d69085e4f3864929ce085c3fb83c9109a097c4c3890128ca12ac254852b821e594a0f3c1e70a55097e4f383c9109a085c30887f70c920f9ca738d2d0efa1de44d9873b0956491c12f498793ce192469694e707ce085c3fb83c9130e21344f5809b0ec621924f5c6112a7651749188166930f19244f383e729ce34b42d085b1248e1c0425496528e03026ca7343c98c92539c4f382170fee4f2c34289e907ce34b492394e70fee1ad42518fd9095227a49b7965318de05ac3db95b7042b1c343808214842f279c32494e7042e0f9c6968d8f137e1924a738d8f13ce085c4f483e71a5a0f243f686ad27cd0f264f48987248e47141e4498787e2209cb9a42159fbe085487b455193d2481491f86b30fda48c210ac2151fe9085e4f3864929ce026c35184a90956212c42283e71a5a085c1868305130e491a10bc09b00ba154448c82168f430c342a8805c86570cac3d049e98ffa12ac35a49e78c922b324f2ca8502d22c5a093d517122e049a29bc50b0a1214dc54249dfb09220e24eec0710849276e014860c93b3142c27b8a9c93ab11bc212457fa31215fc8ab49d18ff604c24e7c2f52e65273678987a51e31272e6ea8dd7248d27260b481711509270e0b5869b1175014610485e70be601424e0c41b179e190c0b549bf81360254255807b238a1fb491f49b98c2a4cca4dbca1b1642029c56a444b88963c524dac6471c7d26ce0b396f493631a2430a86b6935f3ac4763820f1dc926861078ed0813f3994c24809e92df3114bb148d58cca28ba327c5890c9d093612690ec85cb26847f9405d80ba44bc17247998f4a106a377c8d50b030024a6840b9adfe1602058d0fb01723b6202ec05d016205dc51585df134628b4377884d108a212c51e8bcb147e544c2bd8bc7075e49bc245881512de25942838a3324fa28c4a6b82f301f91bbe0588177134604741ca83f30b7a28b484487988163268c1ca8a3901620fcc3cc8283023a2f442de957d06e241d2058c9a3108a212c058405d9346017c377805d1471268e33292b3145d268622b952b0ba923e62f688f892af203c4d1880c91f317cc4d0479997022dfa16ac69705a918be41d942f267618bc37085c68ccb05d40bd8a388aff1e948c24415a3ae147c2bf8e63253a1e6420a866512ad183638088f88707179c3064155873205520a1c3bf0285004e0bb801286ef0e0c1bb49ad8e8226ea4d4c0372801269e39e859480df06fc03746c38d8605aa43ec07710f9268e3e887e093431f842f58810933f337c4cdc99b041e08746be499b9ad6084c6db4995a41e56a425849939c3e4834566498f8bde17949d5497f82ea0e241c18bd88fd30afc3f4491f9c3e5ce4a7347fb85ea5ce2027d067009d08be1178d1f1a6e08a4695422f8ff608841178d7c8ff736dc1128d6a8bf7354c6aa87dd1a99033e02381c08187030c2fd80cf123e380a061c0c312fd1fbe3fd898f0fde38424c7c2250452384a3fdce411c32088472a47ef845e38da3acc653280d1bfe07b83068c533c3c1148ece885b05dc4ff404f80f2013c00d44038ca6609a184c33d0537201c3fd880507260a6cc78800900ee4afc6e3947b072a489448d833508060c2490587ee87270cf414d98f1001201dc6e38395244a201448d839308050a6e14d833d0eb263c4004842d0d2e51ec1ca92250ff60c2431481ed24a21bfc0b546298eb263c4a3d80310c5207e23acd8f100120e4cc78800900ee5c5c10443938406082411d875885371a5c1c980771b8e0e54912861912360a6a3acc80731e200248af800b00ee1a4ca8d9047281a0cd40a48005268518a640387fb31e2002434b947b0eb20c2431486932182027419a498d9af235ec2d945339d86084c78d4393b1e2002403b8dc710b63eac8af8393131a14cc19e88072e5526366738df11b450c2618486690dea1cb24a3d3c305c1247e69894e290b7201419e453380ee4afc6e385a10b5e389c42d88052f6e14cc0b389bd095e1ca41ca80771aad216e19a98f10016002442d82030292251c19e485b80ee371c7d541a78c4e069a29dc53d123e0dc41b38a2e865b0d1419d82c88653216c04d42c996c630620b6c16d18e908364c882bf041a4fbc04d8ee700fa14ec48c832d1fa108361068bab05924004194833c880f457c2d9420d85860b7420389af044a08348a781032119262e405931d0b9a3fea203c2c305ba101c86c49899312) (ReplayFast.packedGroup 6 0x149429182bd0047008c001803f0a3e508429285610aaa483c0d3899f00ea00a41148d991b1a33ac24e807d1b5e006c385812b00d219ac0f68c2b062635320d3c003241e147ca10855f0aaa109c24d891f19be222c32c807108c906066cc822719cd00a6001920f007e147ca10861b0a4614942b085551b4636444cf807519e6127403e801b025601a433581ed034e354c15681d88047000c011920f037e4afc15f843d0a3e36146b38d631afa1cdc213891f19be222c30e86591af21e942ff864d127a1d4a011c003241e1a5c01f851f2842186c29185250ac215544cf807519c6127403e8d75003604ac034866b03da069cc6b8e4d1b01000e011800305a201dc01489b901df01d4675809399e608a467140298ac215541688003060200a42af845d08c601dc011891f19be00ec1a68525031a5c640f581c1036a01d4243888a80eb01d46688d6a80eb089c1198d7c8053000c01d85630c1e62bc0c9402385a201dc1a680232b7e267a011c00313720b4417a830100ee148c0118dad1b7e35ac6c683ff0c0a1cdc0149619285217dc0f68ccb1b7619ec6a6886328d900a62af85550051008e2af8555004600a67d2845c8047000c4dc82d105ea0d342af85610ac61554b0c9269285219ac0f6845f2b8626a466f8279041e358c6c08d4331ae33f41aa82591709000e2b191ef05a2008c17b80030052358c03b8d6b0c320d342af85610ac61554b0b961903d611746a1833331ae334c6c086391116337c48f835504a2503c13c8b848053000c16880771ad635f44cf82330126338a001c2d100460bdc03b88950006337c4e0899b281e0604b15820f2c3207ac68a8dad1b6636346808d4d00520ffc077807507c20c724e0c2d100ee2684001c89505a2000c0118619069a157c2b08555012626ec1148cf311165864b0b845d03d6121e669863882a31c9cae140238046024c16880770ac6267cbbd962a81270d34adf402385a201dc1a6855f0aaa008c231845f0126279c0a884870e4e570c4d041519376147c0018d1102a227024f3ccf500063612243c51f0b3603f42d4881319e6121c556817518e12706539836714c126ee03b8fb68047008c01886150ac65dec0c9402385a201dc1a68022890f147c24387dd1d7a2a3a243c69f090e374c3ee8dac8d3f33ac3ee8cf481270b4434f89c101260b4234fccf50127000c1fb40238b52166c40980930d3e3af401189e7046633d234fc51f151e2ab4539869f06fe36da049c5a90b36204c28f89bb13ce03f40498a8e93cf3af401182331383335c2948cee8127147c0ba809318e20e2467542d185a200c4038818e9377346467a81511b7d0b4616888958ac647ba1a6c55f0aaa0d3444a922b244e183c0388462912b0d342d385230abe166c2aa84b529a2556401884630bee26ec352833c869b169c2af859b0aaa0d3425a86151382225423149c180ee26ee30a891f19be222c32c886e869b0d3425180770d72267a4d0c91f19bd06d667a8cef19ce338c66e8cf119aa18143d2829d0369247e48f8ceb041e338a48fc21b042235aa47bca75054a21621a6c55f0aaa117cb0c845c85a300ec5bc424985a251fa0bcc51f2dfe56040bc89ba835306a4b754025804a1ca4392871b049223dc113898721420d3485248f7804a41ec83e834d21010926012821b0422261c87b834d21e5060e124821b042243ca0bfc17f0302060c81b48f1935e0b6416f8e808e03418410882272139097e04680911521028e12f80a28ae301dc2b894e68c1b089c10d90728987130c7504485890a3afa2c9cebb13423be22c7c4c71ecd130e751820f1d49121676a820f1df90ff61fe820f1df21c0c77e43fd9d7e1c0c75d42e3925e097c76542d199c6088466c42cd859a502c11682271fcd0b367638ee504423a420fad0f1045a3fba0b3c7a1069e03cc0b0cbbf00b9007600e868902c21adc30a809b03ea1ad4422833d02ce0b342e8961d2dfe26ec4389581001251fc26089e8859b058435a809b003a1a2435b86150c2607d43948611067a3fdc166854100b90b3615f8de5059a0b8c1688edd04464332166c2cd1fca3ff41138e8e859b0b347f480e920290d36242860c83eb07d40b0833c83eb007434481610d6e18546a0416182c2163c00e868902c21acc30495c30fbe027404d88491d3207d44e088f705f70f14b7f41f58c121a241f894812e962fd20b0c01d0d12082404280870012212c9788077072a379c404803d29a20ff49a183bf03ea25ac329834d02c22624478401d803a130c17d92f089871c0430a82fb003a026c34b83fb07e2130c392884d0e520e5c2c9846f130e247c4f39086923f05dc48f4987a13e529c878491f8a02141c53f446f88de225603896168b270e5c4f480050b2605dc44a85b90a02225448f81ff01223ae248fca692b36299c535891f2cf9164e2c9898693d322ec1b983890b21279e0468987956a298c5598ab715225b04b6b491f97f226ba380c70105f70bec04d864914011bfea739545007e00ec2fcc23701f9095607b80f1060d052604085f90dfe052200ed4ff0fbe027404d94e70c2a165434394170d6a175442487f70ffa061c4c3816b04aa0e2c07e942107e2106c11b803b123e041c00e961903d60194038801b11be146c28e80812d8609e41ed805f13ca21ac32091b48a3b14746d88daf2409))) (q (ReplayFast.packedGroup 6 0x5c00e80b9257e5ce4aac94d1037e002400589bd00ba21c42aa8acf11e20094380400b803a005c05c94d1124e002cb9c92bf0aaa0ae42fc94d10062556430e94770ddd02e6912873d05ee1fdcc1892bf0641005e2aa801702f2539cae486890fee007430893cb134e21343948d170172172c1f9887082f310042aa83f10aaa2b3403e822f1b72005c39e87551c2a12f483786912c4e0be4b3c8921057a33e434784770bce16cc1c188ab0b961de43db884d08c902e6bdb8689003a172c28f85550952125424d961d0b661fb43a08179111d005e05c801d0aaa005c3fe84ab094a539c3448405059a261442689bd1f390b362aa8e991fee539c1f882cd05f61e62202d8352551005e05c8555080a539c20687ed309226b400b805a881b155405c840529ce58740959580880b02e4200c103042d0fce03e93d08173155456695c901721d542f98d711f390dbe48c8ee6828305041b7421f8612087c1ca41098212160c459421f85a6101410f439b8bb61342105c20b0dea228219dc33b1c1603846f7433b81ce036474142ff8abe148c4a542f1903a637461f8c3c85d718c44bb8858859f04541cd92fa84a305dc5394231934a2e64a2d8c3682e31bec76a4141859e084c7be413780ee63f459e40bf82f62962037ca6302e201bc4cc80be80df0504426806f2876274c19e82ff26860c24118406f93a600f601e833c80bf02fc42682f10c9e01bc9c386ab10ca1a8c19e8a690f1e0944245937100be3c02037c0bf109a1624178864f05d6017ca1d866926e221cc39685610aca04dc25091c50d1621b4b8d405f817e21343278a6300be27f4200806e85e30074acd809b05d700ec76c40bf94d6298c02f8a4314ce15ec0a080bf003a29742c885012a9e2434487927d11fa0bc407e92eb145a5efc5a88a690e8a212c175880c85e341244428a69321e01720a0c17114c502fe5338a6b14c6017c521878d0b220bc45349513028202fc9758745145a122c19d892c85e3299c531805f0b2229ac521878d0d56212c17589f726320bc41f98b110f8e297c43384f50fcd0bae42583950676645c20690ea82e305c400989e08283299c07e8a690e9215dc535878914c6017c5218591028227f41a0978911921eac27184f510ce1aec6148a5e8283017c5218a6901fa15dc53587890282219c40a88ef0a0e03ec08e977b14b5050619e9878817f017c5218a670af6172c0098583256e4c3cc7e84c1145a14c420c8867142a0cec141887f30ca1aac42588f9017d04fe0e78c3b02ee14ca086c10d028204fa086d4ab13c504260868108841b237c10682c305d51876392949a81eb04d409080f48c0b03a4a7644cb872a01dc4be44878a32650428d42d386de0b4c11582cf89963e2a10fc309072a3eac243821e8447088c16742d385a639f2226c989089a362a2fdc3950a36237c4bc45558c920cd2299ca450336285a0ecc05d2b4500ee68d85330456089c10891a5218e0e5418491bd0aaa00ec72581d88aab08ac11391a500ee0c248de83950422431c0cb85e9309a4544163917c8a6714cc78d82291e0201dc1ca83091e3a15540cb85e9309a3b8c1638ef08aab0e5401d8e4b11b50dde4ec817512ed0dae4bf837711a90b1616282250452406a162d1a1044240aa111c2232e2237ac800822b058a2712111c223044a3bb4161836a8997132c16f82c521b1132e7cb82c71f11087e10f82df201e3dea169c2d31dc20b1477742d385be0b4c76d448786120e542438555201e084c2658f188aab0c242438395204239e4265c2df1f55121e1ca821104560afc86284871f0647042f48fab058e273c845448785be4252232c36d02d509d604291fa84db09a413684ca8093011c0248275268a09f2231cb5b02ea281a22cc5890cad114e34494e680ab015402999252e6110b68558e2b088642b2213c1eb2c1904de2b6855b265e4fbc09b41f583ea3b3a207c5dd0c22260491f4347811a0d1a1f0cf5f1eaa14a4791435583820c0c02e434da90a16621a3c09114dd02fe05f87550c6902ae0a380ab02bd0d160b3876b00b90d0e0bd8ab4863b15b4a5442d18b6e4b5c2df8830855b16143dd96e10ba5055e905815684b301f49f787a084a316244604249860a0172116c22d06860d1419b8b4e845b0d1c5af833b1691077e49986d883b345441698fbc839f10b45ad41c183be3e6a0dac9c70f85069e71b81cf21b906068778e3721e6103c821412b849251fc113822d1a3d01d63478683159901a61e580de8047019400d40038006483c01185632ef5008e0348023005301c40fc402380064afc03b812b0ac2158c03482f506664894011866b036a32cc2fd80290d361f749798c2a8053000c95f8077005235f2034c0230a3e000ca10855f0aaa07b40f5949108ca126c95f8077012601d4912869f19e5008e011807705a1008e01180690006147c22c92252d4901a6034855f0aaa11940018071241d01a601182d10602000c28f9421093a126c0494023804601a400192bf05ea267c00192bf0d72024e03a8093137501a60d380690a3e000ca10855f0ac2155424d8465241e06040f5888b2dfe541c31c41a7834e06d6001920f0302196444541a78a4a01a4001803f0ac2158c229899f2c4e483c4958af5097a4dca0c0c51f19be267c213891e8257359c6cc851f045206042138da280d3) (q (ReplayFast.packedGroup 6 0x20600581170aaa020400087fd10961fb496987f7060a1afc00e86ad076a0c1c083802519c2268404485af01fa05ac34b829d015e50e417184e303065fbc0f6961912760fa4649812f1226035c30b8ec509860c4c13f40af8d7e01c4c168149181902260b5801d0b6625ec23c801b00ca0a74a7640258016007400086ad0fee0ed4182884b02d61fb43fe808101d6045c905887105f6020c0428c0d053a586403882e31319000604080eb072e1a5c0008845004a0bec45d841b011203f42c68b0702a502264388085003a147c2e5930f25f214ac865856710bd009600e80010d521c6c3948725108a045c07585550016539c23780892c2e06fc0f5817f004a172c087930f25f21d8c9c2856b0c722192012c5550e4a060ca73871b0e521be400592170276418405783ff0c0200949128ec5135e12147568acf0e6e1e9430f867e82770a0c074800513d2261a057c5550e4a060c38d8729003a11fc83080251cf612144ed8ece8113007435494e708de03ac098941f1122340c4dc9225242e4a9c00e874310ca54e43ac8ea9050653b2000c081022e03ac005801d0aaa05ac000810b021e31bc182949b0c2a064c44d84ef159e19ec04480af030625bc99f813b065e22ea0c1c59320b6425a09dd33f083502be00e800b022e03ac040816b0002042c0878c6f060a526c30a819309de1554567889b0cf6022431d812d0242547c830812f088602ba097c3231c6d048624d89d4811306fc15f855507ba0164b0c807103d6022490b817f0bfe02bc320863d025a048439b83a9219904b61fe82110e06089c8524121a0c20ffc2f188ad06a226bc30690dc815f0e5c2aa80af188e2a2464888bd02d2001458c40af8f4a26bc306829d21b900064de811702d60204075855500160c0c09880010062526c30a819300b2586403892eb1176106c42783c7011219044f281770dee16ec03797b3178902260c18592810303ac1cb8117001600744218849109a05ac2c498ad2a6a31140908303060e49b4949928b026256549c2885d0ba600c4a4d819309de159c2b580711066485c04083db011202bc050813b025a061413f412d847203f2090c84d1092045c2aa8121244a114c9e541218216045c00e953501fa62b42c4884d02d6212442180eb072e15540058305293618540c984ef1166006c097856b0ada0484096811d24661f041ed81ed04f202bc05085190276085c11cc177160e64e43c68a4a842f163c0c2c78d02a723cc55b412f8aaa045c426884900160c14a4d89a119c213bc44d801d2a6a16240b5884301d60e5cc5791d5242e58640f587c1242615a43c28081093e1e0c09d812f000a004c435828521023b5410d90f6827703f445d813b0ae6142c40a8b0682775c2c4f2827f0aea054c4f68ab714c604ec54e4153981623ca040c687095e481428c808111d9045e00e86970aaa12a425584970946040c15c8217030a00dca9586152c5614ac07e8489022e2124426816b1176226c11c85c10d0a147435e89d9315e054c34a41178206085c00e84ab2a56002c24484a90a5600dc24b8117060e1fdcb7a873b0a4d045e08182b9042e54ac00e84ab083612a429580fd01d60e5c07d8117108a212c45d88ef160e23cc2a5411782060ae410b962b0aaa05ac19981b30aae159c09c98af022e58641718db48667040c15c821702d615542b18003290e045c17196191b6508e6a2c823885c70ccc20d411782060ae410b962b315e007425184ab02d6106c24484970aaa0b8c3f6940d0272586408b83338c8227944e4817717890b8e29b851d1135045e08182b9042e58aca9598af003a12ac00584890c2a1e7c251816b006e5164254852b01d6125c41f87ed281a272c4c68139041e1c140f590bf0666045a15cc01d095606566c78489032906ce01b8615137d05e604280090b6605e4001851907e5005e00b884d1c4a002c2aa80fd01ee1ae41399421241e485c703916c81ef0bd4be740b98e4a1c6cbae8864801702e407b8017001600dc03d867d003502e60058017003a02e43fd84ab255612a430a855501fa040c15c82e30aa221140d942e38bba06ca15cccdf1d7a083c1fb41b3802e007405c800b02061fec25584a3092e00dcb1586150aaa0ae40d98849109a13bc3cf816b113648cc342851d281a0fd43e0817703da5864171945904f10b8e43588792d4a189215cc01d0016128c24b80170c2a176c11b980309b61c6c40f4237806e51620d9c00b002e007405c87fb09564aac07e84a9006e58ac34b855528b21ae40d9884f0e36524c11b83f1278604c420d8397117607ac2c68279136d08de11b82b9041e0f8215ccf471e8214a479042379e6e3cec2948f1e8367002c00b8037003a1fec25584970fda149a0bcc4950936217c6cd80032871002e00584808147028c497400b802e1fec0bc8017003a002c3fe87fb0d4a1fb4bdb8871290211e4bfd9581281a159c09a417980161ff400b801d0172155437f94d102f20ae42b880fc82f3005c00e80b90aaa002c3fe86ff29a2061c98781b28017005c00e80b9001605e4252930f002e483c17a81b3a89a485a051c0a305c505e600b801d00160ae417a80b90c2a155407e82370d12526c0bc85950e36100434494812dfe06cc1b14401857a005443842b98b9611c20bcc9bd0e521554438808309020bec4f480c68017) (ReplayFast.packedGroup 6 0x15942aa8459072a01c403580eb28761ef433181f10eee17ec28d820c81d715942b080770aaa1ecc3b388070b8e201408880f10d1a0e0c396851b08c9031619e855528e216243df8359287e116403b95d3100e171c40287f31dce0314aab8325006a1af407891d525ca4c2423b8519095903162c485550f7e1fcc402845900ee171c403947106b2574ca1f80c500d606d4c058b7902222c1404e80f10d26086417040c58aaa51c42c487bf06b2574c03b8ee7100a201c2c491d5290e506c2b3829b160a44d400240818d4a391c3b48836801b092c5cd4005a416101a000c00501023cb42aa83f10aaa0004ae48081001a585c30c85e71a9e483c0c39619000a082425b8083010a0b2c9e18541000603140758d45179d03ae2f38209010a021c04f85b3078e5cd2062c5552b92483c0c38bcf0ba212c4289816b13860a5c272400d800a04ec35c800c81271bec87b823302e100362aa80810276586400083f1000a003413480fd09f60f1404980eb00e2054c45d4093818a3b22006c081027607ac018800d2446489404940fd82c205fa049c0051cca00042aa96270406381c5bd98490126021407e814d02fe35fc87a8ed30b6603ac0a7811682ff03740688e70829b15540a68161845608a40688e6c829b155407e814d046603160628f3e829b15547648e7b19ca03ac0a685b3022f1fe451340fd81fa275c4918233133903f65858996802f43e41158efe801b00147328081027658642aa8001040608147038b7b309202142f685f3002e4f0c0b5836d022e22ec0068be4802f001409d8555000202041f896271fa607ac0df884b109a21140028fd7057e080c0428b7b1c0e0f742aa93c3083627a41ed88bb061e1d341a580fd002e22b43a48889234e43e489f819f20c504ee00285550002572479680818aaa000404095c91b1e1c4a097c2271bfd022611482331be902062aa83f1000a12f435c8c0c80df0db4397816a80bf41ec10e90f080af02240404013841e38c2002c55500022b3402b8e1f1b8e0fc491282f7006e017c1e0800500de04bca2c8241045208740758f7b20e240d4839814d0626131c52a884b002504be0008555159a387c02b92250c3263bcb11406f800215545668e1f00ae489402f83f1000a1864b11813b31de387c0fc8f4f048204bc0a6806f03fe40f483f82471e71017e2aa8001159a015c912805f02775864098412f9f06083c7c94121814a044c114821d0e0e41ea052c0a50e1622e2052d1930e1243c202fc0a50aaa000470f8acd00ae1864b118dc707e2489417b803728b204c4a2681eb0242017c09d8113025e054e424884b05c605aa097c55500022b3470f80571b8e0bdc30c9623006e5164912813103d604841f880a5289a017c097813ba1ea03447ad405f8aaa387ca228acd241a01fc03d803728b2026c1cb87450116267c09d84ad0b9e04bc02f413b82761c8c13c85428277270c28c87eb3281017e2da85cf1176270c422884d083604ec02f952912a64a149db882c827705dc93988f282435c9493340a58aaa000456680571c3e371c1f886192c46489401b876f0eea1d8c45d809b0b964834a2c807f2ca64be4681849d0ad61af40f584db104e213c39786d30242029412086f7311902961c48229043a029479841219c3e2b3401b9459217204841c480e920fe3d14825824f0c45048607490f4822f03ac34d90f523361c0c8d04019803202243d4853f0629015e02b80010aaa2b3470f809b0b964c3c45440578aaa000470f8acd006e015c49a920c80af155402b83f101fa000470f8acd006e026ca2c81170276106c00c81ed2c3204c407b83e901021d2445d883f024209e41ed4081b0120204892413b8aaa212442689c321ea04be07588ba8243155456687a300321c7c3078627109e17ac98841178aaa00040448117109602ba08bc0fd11761d2420d884d015f0a740b54089b01208a410790c480af15540008acd01fa02241f88e1f2c46179401b818f015e0f141e081b71252041c448945900ad02be2aa8e1f159a588c2f29625030e2f3c45d80af022e04848ae81e323350486089820f03c6425208bd0f501d70e241b9806e815f155405780eb043a0e348798a1d03a2410cb0683bf1ab103ae83a87dd210502be11482132142078c8484089800215541f889931c3e2b3401b818f060e588c2f49625241e061c00a9713312e2f3c45d81c9184e0f943ee8081843a420a012cfc5009607e2005d07b04363b3a000c555022e002c00e80010102172c45494e724160094426884b0e5212bc044924306a9022600e80810b96002c2aa800111520584012c081003a172c08b8555000222a4a7397b70049020608b855500020204a73868901121ff405793cb109a1df2057c01d022e1554000808129ce1a2404484a50ffa101416685890f824e1477388708113045c2aa80010102539cbdb801d0aaa045c000808129ce482cb0e812b004a16cc426884b0e4a1ca4bc582cc81035344b9c98c6804b155408b800129ce04acb0e920b0b66016c3f689bd02ad00062aa81170016007400087fd10961ab43f687f7060e1afc1da8107004a33844d08089003a002c2aa811700021ab43f686a50fee4b4c18386bf076a041c05780251342212c3fe80eb0b5e50e4a508081099a051c0118c0c815f01c42c3941f0e8616542fb81212289))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec36d86dd036e038c72b419f8db61b5436e80d90e4620ac0d78271036e0714b1498b9003a08fc0e3823d033d071e00e824d2085071600e8f67036f007402393f50fc6387a0d7c01d018e241cb148d5904822cdc59c8b3b09ea0a64878419f81ce417206cc01d2b92036409a418f803a071206cc01d2b922b3403e818f045e457ca5780d925fe1b7403e915f2ee2177413e88390ab615b433e975281b3007436e8acd2b9201f48af97712c7603640c785dd315209a499288390ab64f04b8a8362831f00742ee80bf033e1b740c78acd00fa06bc1328269264a03648af87391072156c0db865f27821de20dbcf4f03ed06be00e819f159a1b7440b80dd035e098c0db82c521ed06de00e81b71e7e089479341b7803a06fc37c81a1208608947e341a1808a06820d8c8270c7d06be0cf86dd035e18fc41a41af908a067c36e81af107216c40b182e0835f211418e419f826a02fa0c7c8412a4504d600e81c681bb037400e8e5501c643d206ec01d21ea03740688efb1e9e3d6a08dc11b0269061e00e8acc830b0074389417f8c16269a0b8c031084e07ac2f28192828700740ff828520ea5bfc87a4017803a005c8d140b984c6027a029c01d00a6566201ac03500ab000400e83fa806b489401a801d29ce05bc0428083128d014e00e81f50442089c74b4035803a4894308803500a602e43f8880302861f7c35980550d1234b49f3414381721a943fb92250eaa03c600e8ff2817300740298035244a184408186b5279639749658d2d07ce3f6425484ab0d0a220c8e280f100363fcc00e83e71a5a00040a187b10f721edc782804b2b6e079c0fd821516b9015600e852307ce1a242ca4053803a014c91288b680a7014c00e87f7244a040c69683e7030a05fca32810f1a2d014e00e87f70206489469683e7030a05fc0b8805310825c6a029c5ef0fee18440c286b7095600d491891c501e2000400d80530f621ee405c81af00a9014e21c85ef0fee184468b88510a6a16fc2b78053017106163fb86850d460d7c565417f803a1fdc08192250c221adc1f384ab1a5a165439d924682e3007448084ab0bde17b438d922502060f9c69693ef00f2471413d88270fb105862b082fe8287007442b8ff2828300747998f3e827300741f14137909a0b844268847027204dc1a18a7a826f04e409b876f0f7221344208745023a4a4c07d80df072e05040bd8aa7115e2ada0a0ca7514fa29cc2b98bfa827304dc3b787b9109a211c420874502ea05dc193893f18f225c42e0895312ba4a1447a811d01be4a4c1cb80fb276a15242974137909a211c27940f5aa2e0af206cc01d01b25722079c01d177e092206cc01d04b22b32062d01d057902fe00e95c88117007470f407f803a02c201ec1ff085900eea20941d12e5007601e8171007a0074176803a80ef04540bb80be807b026c00e8077007a371c95f920d06de04c201ec09b1e56031400e8555072a01dc01e93ef2aae01fc03d85830b96514c09c85672fa62b7c06c80f4807b04c400ec03d01ea022c00e81372c0203ca09bc03d003a15541ca83d505cd03ce03b83910fea0ca201ec08b007a155403b952b0362022c03b952b1b8e04dc4e3803d0aaa0e5416f814301e6050410990c281e701dc045952b1b8e00742aa83951f3203ccac74143872a022c03b952b1b8e04dc16f82c7003a15547de915101e70e4407998f3131505061ca808b00ee54ac6e3813705be0b1c91385e70bca007401e855504261c247c3908f072203ccc7980f70cde05aa045c14302e10076045803d00ee15541ca801d1de2050474f82dd05b60b0c78e8e8924122b8a0a0c143003b00f41ca8077003a371ca959227257e17a49068f2b01360dbc15d8140826f00f42aa90c9237a084c895401d81ea007425584a910b615541ca82e7026e2b7a07ac03d0aaa34cc07a8d3a811705840458171807a155450041618116050e018803b80ee534401d40f5807a15546998f75237100ee01e85550076449c4748ed881b301dc402825713d5027633a87ff01b20fba01ec335007a01dc04e833d01ea160443840f5807a1a241ca8809100a4d0c2659581290225ac226409d8fea0cf201ec0c5067a00f42aa807707f202742e7810902c2050c00a80f5240e3d2c40540f5872a01dc1ab80f50445050e19e809d0b9e482c01e855507f2058425a8077021212f41ca915f0406050c104931d12d6179c2f9877f0a72088a0b0c077067a173c084962704c63cb40f94109a4164afc8608877096902762aa833d07f212f401e920b013a026c0848161077e0f14135896b0e5a1cc432f86530cd617ac28a85db09c2157c0b88dd1043d05c619e839500ee0d5c11188072271058619e8077040a4e7cc248fd72a360582084c33d01360e5403b851f0b9a04249cf8fd719b6027a084c33d0b9a027404d855507f200f41ca83bf04d625ac396865f0ca617ac405866f07260804084822282c30e544c8855500ee262c1ab4153845a2f0c59f834117ad053e87883bd21ed053624e80392df504ee3089824822f0c1c169805c816300ec05840fd9c6a30aa062c0c5007a0cd207ac0151dce39845e640eb874a05d40bb82c918f20ebc08a40c58aaa031463580c50b120e5403b8309067a20143f980f5252604c4aca82230ace01acc4d8094818b0314a0f833d018a1e3c03b8795237e) (q (ReplayFast.packedGroup 6 0xddc15a41898116311425e923f01720f3c9d28147004a006a05cc05524ce0f4a006c0552c0202e4006821129360622108c055001a02e4b0083390fee0626077809e801b015405c83390ff2215ca4d87b700aa381c5bd84f301ba08440c4822b0e1209c4006833c8313015404982b48173015419c81090c3206fc11d80b90ff2215c429949b0f461edc3ae88170dd613cc06e8211051a130205cc055067204240c4818b2c021864282885710a6526c3d887b701de4e04905854d096a12cc05c842508aa07e2282c339021206240c58619244a1fdc90584b50966109422a813086730154b00861907fa01fcc1285cf0fe25604190c48d05d9062602a876f0eea215c1fe949b00fd042602a9225257e488c00483210672172c0c484fb0212215a27dc87100fd0ce691292bf064213ec2e7922300120ce491292bf064213ec2e781098fee042227dd22300121e04104432185ca022c3fb89bd0642608a272c0550a0913462e9984e81e73c6476b8229002d00d601a80f28667067c10242238002026a102c4d1040a088c1994205840a5ca2268c22d040a449a265c7bd0f861e4c2e944c783f60932261c5b30fe248fa248c4912416022a260c34b04560cf200ec01d1245053e00e814e8243007409040a5803a0292096c01d0259020600e808080bf007402f4093803a024a02bc01d00ad12f600e89a0830700740c14215803a08520b3c01d02cd0d5600e835482570074095422f803a08ba25bc01d130d060600e8180868b00741a244af803a338203ac01d00e912b600e96ee894300744cf4495803a15fa245c01d0fdd122600e899285cb00741724485803a255a240c01d22790ce600e833887cf00741f34471803a3f0a174c01d05d1006600e801888cb00745d440a3803a028a139c01d04e50bf600e82fc88b300744924457803a14b2229c01d09f50e1600e8384889b007422b443b803a1b8a0b7c01d02dd0b0600e82c0887300749894435803a1c42216c01d0ce5109e00e843a88370074a4e4419803a504a063c01d018d103600e8a1c83bb00740ee4243803a090a203c01d238d101600e8e9287cb00741f24401803a2d821ffc01d26b90ff600e85d487f700747e943f9803a35721fbc01d1fed0fd600e8d5a87e700745c643f1803a4daa1f7c01d0eb50fa600e98b487c70074a8c43e1803a5f5a0e0c01d03810f7e00e973c87bb007432a43db803a58ba1eac01d07bd0f1e00e961c878b007469643c1803a42e21dfc01d2b6d0ef600e95b2876b0074a4f43ab803a3a921d4c01d1df10e9600e905e874300744074395803a46121c9c01d1de90e4600e9180871b00748c8436f803a43ba1b6c01d23190d7e00e881286b300744064357803a20421a8c01d232d0d2e00e90f6868700748ce433d803a3bf219ac01d23510cce00e901e865f00747094329803a401a193c01d1f190c9600e913a863b00746b5431b803a43b218ac01d1b5d0c2600e9182860b00747d84303803a391217fc01d1b550bee00e8dc085db00746e142e7803a464a171c01d21e50b4e00e915a859b007487c42cb803a410a162c01d1fd10b0e00e90f0857f007482e42bb803a3bda15cc01d1bf10a6e00e8e50852f00747944285803a414a13fc01d22b109f600e8ec884f7007471b4271803a39b2134c01d213d099600e90a084b300748544257803a41d2129c01d21b9093e00e8e48849b007479f4249803a3c02120c01d233108fe00e919e847b00748324239803a4582116c01d21f5089600e918a81a7089c0694223844a037210ec01d1136526c342868719c226842d94013843a004c720421d843a08a4714421f8112390210dc7a50421086600e80dd0d3a08443848180842f085c00e82190dce3bda10cc2330c51085e06e9113044e3c3a077c01d01dd084600e8ef9045613ea106c01d1dba08ac866420584522582101c01d21f60c6c78041fb9e8a087479841f5803a173c2f581f50ec2203a0fac01d0bd6165c98c41f1803a3f620f3c16d0c82079662e817714d9074e0ba817718c9072e00e94e709462b32000c0010b9e07240cac19505c1072600e94e6838f10d43744001800203c20e2cb5302ea27f20dbd2fb02ee1aba0d7d83b0b29069e0b085b2833f007441041418282067c2208e33041e390a0cfd10f041e42da0a0d119041e42ea06ac5eb0b6e2142068c01d034d02c61d0817502ee0b2497d83ab0229013e06c86dd0db602c4391804f292e0342069c22b01b9034600e81c5018d013e00e80b110561c8c38f80d10db61b7406c86f901ba387c01b80d321e643c42fe80d5009e06dc0e3904303a638da06ac01d20ea43b487881bf1e7e094c48381eb2086192c27885071941034e00e80b10e46037406982130282035484f40d3803a1b6c36e8e1f01621c7c06c8037009e03440db81f881631b7400e80b1292e115a068c01d0dba03640688845016258a422b40d18db61b740cf80d104e206dc069801d035e079471141af803a06bc0e590650e3e417a0d7c01d1cae1c7c72940d3803a43ec8218e370e3e2232068c01d033e1b5436e80d9035e1c7c39180d11e7e034c87840d1839200740e6890701a2356479441c9803a3d6406a9192835f00740cf86d50dba036487d8f61035e467c39080d5233106be00e81e5039a395c6ac9064833f00740cf90fb035e03447b041af803a) (ReplayFast.packedGroup 6 0x6c21b806509c2136c41586e50a36126cbb1803c838716bc2d081c50afa19041ff87450f4e252449b87150d761374b6192f70002430400d419980aa1f3c16880ed10760424008816d038a190408f806b024e0864148831f05fe3ea40cc8949126e1c5c34b80ad16f612220ccc055002208640e2831f05fe02b41488fa905921e2c2be864125a21e9c19687451346108c48b8525028a0d3c2439941241a0d1c767412780aa042408f821900d603b441d816d059207a40e2411f80aa03b441d810902da01ac16481c50afa0b4400886410f0e0bfc215811f04e24d1c4a486790555047e02a81090f0e0bfc076883b02da01ac164878b05a200440e281270d76047c4d1832d25a225044a488e50cf224dc684411f85a203b441d806b024e047441483d10f9e19742118199056622740d2811e83331bac0c683d8824f1f3c1e888390f2e0b443c38519021204ec03580772a2e015416482bd05de0f8c4d1406b80aa03b441d810902da071416880110252287c35d806b0f0e04ec0939797039d049e3c382ff26f6234c993406b80aa042410c82d101da20ec50f83cf025207140b680110c8201dc7d48291063e0bfc03586772222134c0b2406b8d760a445738931112e0c7c17f83cf02522abc0cc86bb02ca049c05084d300d6363c130825d06a6101a084c05501da20ec1688077038a05d400e817b10b204240e1837b0252287c35d88f70a122b9c49d88d7047e0b3c97d831f153a059426990fc847f1e1cb488a9d264e09c20e1c8590c8215f41cc833f0f5a24144a6410980aa00740e282d102f62164320857d072e0f3c1e8837b25f60cfc3d68109129904b60ba812c81db015416887cf00ee071492780ed24be17341ad82a113460b040e18175003a0d9411f833d0859070e02a82c9002205b41548641229503b614587cf249e0b4403b81c50f4603b40ba82510c8203f423d833f03860f7c8b58a92838701543e783bd114a070c5cd42518f460a841b3823e81db015416887a305421f3c03b85dd038a0044320823f04a214ec43e821901da07fc861425180aa07141ef81812362301c205825085431f3c1da926a8517015416887db00ee0a840b6801126360d3410c413f80aa08643e7924f04e2641c09f828b20990d3661097f4867b0aa407e42d180aa554c9ab883d0f9e1f6c03b82d1054205b410c82c9285a05fc70381ff08e62b9413842d1aaa620f41f083ef07be071419e82d102ee0e341a68a7305aa29321a6c1772aa60f8441e840b0302292416ac33f04710b4619e817700ee071416a82d106ce29ca16ac3e100ee0d9c0c042d186ce015429d883d05a21aec36a86cf0db61d3c17f82d506b10b4641e835d26ae107495a84ad0ada1e6c2ce85bd05a10cf602a81c500ee0f8441e83ef07be0cf453a8c0706e20e3219ec05507de0f842cc883d02ea2a9c2058367071901de02a807685ff01540e98a7083d30154138813f03d1007619b862100aa0a8400e836900ed007602a833702ea05ec52781c5022a0e64140885911ee142419c82ff0586146402a8175066e0a0447b811d0b121e4428d833d003a0c741cd433d8f2220ac17684ce803b015423a817514420a0447b8c5f2eaa007217fc11d0b121e4417f83090a32133c1cd91670b62058a19cc79107a21ebc28c8308866f05d40bd8ab2854305d40bd8ab300aa05d40e28791156a20eca1781150b120474140964102d61994284836504820bb426785188417240c004820a838723640e141c5854205ec0e2433186e60372150c05505410ad602a8330809f0154927940510ae260c02742ab8c8a1424bf5428d8f2220ac37086e509a109c602a827102f6118a140c8a702fd09c602a81ce8433015499a4211805a00c405f41e580aa24fc53d41c580aa0792008c0550021070602a831d0bbe5cc409f82ca837b01540e480bf0d1204ac1e3859f037a027c104800907f21fb454d8850837b02fc0cf81c9017e211c42089ad006b00d41aa41b5817e1d540c341ab866606aca68800910e20b920d5c2e50d7201fa0bfc58910821e442ee805d12aa487436a86cf251250c43df86690e3206ac3df817f055606d40e09557017d06d65a581b50261064602a834d0a0206f20c1c9390daa1b3c2e9418180aa29bc0bb859882ab01541b5413b80aa11b44ba8175150e2a7c2768858825b015453a8a63025a0f441e58ab706f604ec0aa846282770154531812d072e29d41e88ab707960dec937896d118a532c02a8a75066e0cfc3328ab30b121dc2096c05507aa29d2084c8c505020df41f6402580aa3e82006c055004a186400681932c2e04241fe808b0fee215c3db813b00aa001c0458c45037238842778697241e11fc2798b5d038a050c096413b80aa0ff4429808b11361f5c27789bd188a064c0039617241e11fc11d92dd03763884096c055030613cc5ae812d030104260128619001a064c00484fb004a003490781090b9e1fdc827410980aa009430c800d0326002400381912c2e483c42b885329361edc3ae963100aa457c11d86eb041213cc8b385ed081a12ec10c8b5c804b0fe40e480bf0fee04ea006c055244a1864084960105ee062c19c800d01161fdc9e584ef10ae214c3eb87b10f6e1ee48b3802503130f4405cc05505c1009602a88530116311425e8189093e13cc05c84b7079e4e94012801b23ce))) (q (ReplayFast.packedGroup 6 0xe403d8094806b0f8401485b10b4a16ac2d08035241e035405f8187093a01ec8e886cf2c761cbcb4f84132e2a027c2d885f32f0e01441a240d5806a483c01484a90d4647440e44035806a1b3c351916d00aa089201ac0350d5207fa01ac02923a200d41fe84a9089900d601491d1006a00e4254807b030e4afc06a93550dba20ac17e81370163015405841378c660ac206ac02923a200d42548187257e12742d0872f22da194c90b85950ec64c3a01ac5bf005216c404581c90936238c38d803f107200d405c801d028a051c8e69210806b16942d580b9003a0564227402980aa06540de81370c261a8c35580290e361c9401a81cf0362035442888270416263c02a80a3035a07ac12280b0835b015405181f9035a02c20d8c1b1257d082e41388232dfe099cb754035837a04dc01481950416072439296ff10e251f400a912d006900a609b80290472073e02a81cf2c02217a11cc029032a082a014c1370052067a0d4c08322bd00a609b8613093606f40ca81a9242e015433586ab0d462374399823908b25644014421b8896109c11388ce83534afc09b84a5093606f40ca85a30b524c3c3b188652a82027c1fe413780aa086c09b8513032a06f424c81cf2c02123c2d981a900fd08e641783808353485c30d92bf0e561c8c0458691035206c69e781e68353015406a81a925a621420d4c6910362208c0d489de826f065409b807e844b0074170413780aa0b840ca875704364afc01f81bd026e10e43bd8379244a11e490b86cd2ef504de02a81370436186c0de8851003a19ac23741378436186c95f81bd032a19a49e7813703d21f0423b85690966172c8d792168437065405f41bda41e06540de820b878e02fc095885e837b06549078055037a0b820ffc61b036907a633484de80331fac00c41e7826e137a0f2d2250261065602a84a70329073e28f8003242d070e31d86692fd609c20dbc05514fa05dc63c419980aa20020b9c055134505b62e9896282cf11840e2415380aa0e741eb82fc825b015442b83fd00fe526c1fc41098b8e0e82080c7b110c2186c0b340ed80e2071206cc47528aa071201ec74f0909007602a803d00ee0714084810104e2036400e857d0c8e03b41ba837b07324d1c4a6812d118a0a1c97d40ed82f6036602a810104e2042401e81c503ca0b2406c85bb01da047c32383410a0e2ff2076c28101d9036607680d90502047a06cc05500ee00f41ba81e514ea17243e581c50afa0424164810104e2191c9a3894324fa1f9434b8341074631b43c58ddb0e8a054c076930f0a82172c90c80d882a7015408482c9007a0794080827101da01dc0e289a302fe054c08f86470c0e1d2c0b98a748203015408480ed007a01dc0e28101134605fc08f857d065a05b40f282c90f16181ca5e85c914e905b602a810113460424076817f023e00f403b817b02c701540ba8ab525da0dea080c055007a13cc0b6810102c60f4403b81b703322dec0ff828304ad06661e8839705d206620dbc055036d05b602a810102c60f4408481b701420f440b6882b033316f4121416d845a1004125824704b20cd43e2823c82c701541e898a28203047402a803d01da04240b685f502020664b8a8d17038a09bca2181c301622fd411283950722063406a843f02c616fcba08308838717d41378a9a83330154076810902da17d408f8423092a2a6c058418b81ba086c1fd416d8cbe0e0439280d903162a6c0b1c0550162120c17e410981da00f409483cf0eca047c093816d1a0e04240b1416d807a03b43b2812700b6013a0b1c05502520f3c315879d291e4884a0482af04161d940b1936d031a109c00c85b71305058e09483cf056218ac3ce948f24425024157820b039210ec0a1c8650135049e02a84f2823f015419b816c82130ac445140fd8db66392076c055007a03b407e817b06e903f602a803d01da00743d1885730c6015401e80ed003a1e8c42b80fd05aa05d46158a13051e08b207ec055007a03b400e87a3056a016442b81c50afa05d403b83d10f0e089409d839906f6295407e8a4b2b9a03d6be38b8881db015407a81430c7601dc01e80ed04321e1c09d8109023e049c16481631cbe48da07ac055028618ec03b803d01da08643c3813b023e042409382c907a2146419c816304fe0c5c15f80f50f221f543ae88390f8239642ae41638f0e146413f87870a320ce418883248287015403b81c5002200f40f280ed04321e1c09d811f024e050c53a85c90f220bfc21583d102c6016c41c86bb0d361c3a0b1c055007a07940e28077002203b410c87870276047c0848127028629d42e482ff08560f4434d80dd0e1e26f435d91670b3e16a42d887d7081e226c1ec41438f0e509c17f412786e6079208fc05502120b2407682190f0e0bfc09d83d1007a07940088077038a05b40f3857d0f160dcc02a8857056a0bec112823900b20c642a94109825203b49c6821881db00f40f280110d3608ec076807702860042076c03d03ca01ae1b98076807b0154084811f04320714076883b02da0b4400885dd063e0bfc0cc803d1cca01ac2d085ab013d01ae3e7816310564cb4b61403d807a06649e1403d80aa066408482d10022047c10c80ed107605b40e2831f05fe0a447d4812700d601dc05882c90f1615f432085af028a051c0e186970fee4d0419689a30846) (q (ReplayFast.packedGroup 6 0x47043358653038a1654242873d07ea0cec11382d71dd63ba42208df68283050400f403d8d421c94329803c812311840e281a70376024471e41bb887e111471d41a788c207148888e3f0882442a043c6150d12570c043871b034d06c630785f70325067e30782d12c49064600f8005056105f6158801e82a307c41df843f05ba44147f640a382ee091c0514131adfe0ff2097c56322a5038617b922281a7650423a96f08193073c28081e8813b140c137850b01c1010e021809d01a60dba054c45301a60ecc1d44089843e0224097409d8086034c119910c804302742e685cf01520084271809b00fe1fe406496190581032605781c50136138ca10858708c211740388569085e09c42048191023e0d241fd409d8b9a173c05480210b3a1ff4401809b015e0714a1084e307fa570c06487333202586433589b9013a13aa064c3fd29e20322057c50709fa09ba054c5cf02fa1ff40cf40218042173c031c1b104bd00862e7809b0041010e7668f0904520e4a010c5cf00423c4403f83fd07f2200c0a895c30306112c08f4021837a17342e787fd0ff202fc10b80f32842073428d80af03aa0084138804308b6019cb0b8ed10bca3b1c3d281d1023e3a8c4c281ba8087161ca0c92c10c1e5e740c940219d9a09f42c3843d037e01c46fa9419004207b4763813101523a8c16c82f500863b14031831303dd0756143822900e2007a057c7fd015e3b4a0e6c7fd0ff203cc0c1872b023e07344e68eec839b0734114818a837b173c04d82991d9e3b643fc8ed7037a060c395811f039b3b443d28ec6837b173c04d82991db21ff4769817b04c106d67838dfd1e1a1184164405f80be0f020ccc1b502ea06620dacab502f606f20d5c11d315a4754949802f122d063e0e681e3050a0b8a0c4c333136201fa0c1c84703061da40d54183908e0d64199818307fa3d5c3de4183aa5611ccb15417f8b0e07120a6c17f175a060c00e41438cd2132c87088be818b20dc08f4075830e072406285f30bda23fc342807501e206540ff818922cd03162f985ed028500160c380bf00fa0014997848a800b016400f8127030e02fc03e818f000a492467c83cc800b016405f8187018a00140da85ed0bce482c00f822f047200a40fa838316d20534208872b038a110c22b418f80b202fc0c380c5000a482cb13976d04e205f4014841100c207120bec09b017d031603e915f0ed2093c924830c800b00140ac8204800b06d42f985ed0bce02fc0c3962700fa457c3308005049e492467c80c50615001610281b5017e061c03e915f045e08e43fc800502fa19c45cb9247289905f60da85e70be617b405f81872c4e198403e9345006a333c13188390ada061c05f807d02ca31fc91c414d87b608a41ed82212045039622182d5041e08a485a4091a212110c888404180fa457a015c6c302ea095a013c22502ea2a7200fc0e5003e3e94048401f880a024411b848b01c6061c048818f24a60d2c072814d058a01f424580dd27de0674193824d0082007c169845703ba009c1c7401f83aa0394048809b03e6063c316848b030e0674126804100fa4fbc193847f01ba0b14301801f029a0dbc21a82db02fa2474443843d119a00ac1f291cb0f6e106a0f9c72b0459063e0c781f304e1093e2e7835e816302c4051422b84725602046c16b053a09f418d808d056a566c1cf8b9c836305ec15a40918122038c1274091880e09ec15c822b05320a74046809101ba073c0d8849b0e4e1ca417042e98a260712170c51308ca0712169c27b05c20b8a127c0d704f908ae13d822b057107861e385b283b7156c2b4974c83af06b409c41d583ae075413d81db058907560f081d5065d075e127832903ae094a14dc11d0245039614d80e4850b10641d241e383c6074416541cd85a6094c0e6828485c3110c1b740e58586039413d429b81d2038c14d42dd85860b8c21f836e85ab0dbc274910c85a3194c2ca412382461bb2167c3f7070a0b7416242c98886071215bc52511950ab621781c480af00dcb1581930bce1dcc3aa80568307199c42089390f221614b0581830eda0ab42f686d081c30adc54940c997d20b2406480e11e910b262648f648583181410b405580aa11a20e9c05503a5077e02a81de81d70154075423180aa08c2086c05502190afe02a82f084db015413642bd80aa11b215ac055068d0ace02a82c88563015429d411580aa0452157c05507750aae02a895a820b015408242a180aa0baa147c05506e90a2e02a8fa8850f0154c52428380aa4aca137c0550b31099e02a853c84c3015431b425d80aa0dea12cc0552a19095e02a841e84a30154584424b80aa30ea123c055074d091602a8c0684870154792423f80aa0fc211ec0550d9108e602a9600844b0154632420b80aa31b20ffc05510ad07de02a8c6883d3015453a41cf80aa29ba0dec05514f506c602a8a76835b0154428419580aa214a0acc05510a904de02a8a1681ab01544f1409f80aa31e201fc055183100d670781f704e100a601485a10b5616942d8803f095200d4ac081c8806b00fc351861309364afc90780350cd24f3c265886103d21c6c3b785d3242e10c490f81eb0c7100d602a803f0d5612a401a80290b6216942d585a12b02116201fc055006a00a42d88195269a02fc28992bf0c3600fc2128379173e214403f40518052) (ReplayFast.packedGroup 6 0x581400a852519f2232c0808eaa80f75fa403d86bb1a9502168fe8175036e05dc2ed8587000209c41a087a305120ee40cd823b02ea06640d688c90416147cb98904c80ab020c0e28587047605d42ee81d30a2210bcbf38baf122a47f42ce85a704e25cc4011819b03024f241ee808f00aa0eaa041c083087a02e40ba801d036d020e0ba82b30f1a05dc08c8114810300740a688410f2251c2032c0d70605018e05c8063003a161c0328071283501ee0ba80a1014e477c17f4065852202e40bb8175047613940e04063804602e40ba81b700c6047c07f8271313e008c0ba81b700c6047c1dc8aff0389018e011817500c606dc932896524fa05d40db800127660662031c0b9003a64b414880b9003a16140bb823b02ea07041478175107604fa021c389003d01060008198806b1624317402b82ee0aba011c17704b9008605280dc803300ac0b540018002006405f8021241e186c01a821107162772010c0010032022c010904f006a000400c80bf042201040c980710002006405f803500820fec10881970472064c0219619015203bc04580230042071421f821700ca146c239811f0f4a018c3f5922501c209d4b1693a50171018e03180f28083000400c80bf0716000400c80bf0c3200d4b0c80a900f606341388295008202040b58183023e1e941fd408184e20a540008019006a02fcb0c80a90c86047c4c283fb00c605c40e88ea280f7000400c808b00420d7c8af801530921f3c01a80bf2c3202a41088f4b0562044408b80dd011a05ac384826b0125010607982cd0466449200cc035000208440c28019004200041f980352c3201ec1af8041130a054c08e900280f700d400082110ed2488a00cc01900fa4cbc01a4019804600d400082110042061c25096190472025408f80192389014608980dd05c6084c13240238002008401184710899008e03f80018042000401186890412002404180510642080c1fc8615032608ac03d87d10fe20312028c0230d12082404280092dfe482c0288001006a00843f680870c2a064c11582390102158444586ab038e05e2043c12b03c102060428009032607ac11c808680f7008c02880010042123410d87f10455008e00083fd0002008c00581c90c2a00d4018819300f61aac05780ec80f71fdc3f680010046002c0e48615006a00c40c98ad3097a12bc010807b04aa48142d995c108ea01c409d407b8002008c00581c90c2a00d40188193004201ec00d809d071601c49d3407b8002072430a803500af00c40328192804700040e48615006a00c40c98ad3097a12bc010805700f602043fb8729011209540114089a40a25ecae0408180020ff203dc00100f5015e000805700f71fb41fe4057800212f4257805712f6051c05c405780ae00040e48615097a12bc0108cd32b821a1c4d9405780021ca41fe400b896e002c113820f1d71014601a80012c3207241e3812b004256043f683f8807b1c941994001806a3cb401a802d0042026c35580010d5a128c25484972c322b4cb158239000602540d9807b0102130c08f816b053a233a001d6190abe000c66f940f09b6071401e8299041e0af418a403d8b5616a46b98d75087e263201ac035032200f401a8103044500f601a81c9018605ba01ac0b9007a014401a86f102b1014602b8051006a00843e7800d06be1a9405c801d000618542df85dd023a161c2b784310b2a27443a1405780a200d400f80572b860c8c662803d0112015c02880352b8612f401086150d661a1c3f694170a2e2f9405c94050f0e133405840898112015c02880352b8612f401086150d661a1c01e87ed282e007c05c851717ca139405a84cd0145022602b8051006a570c00f8cc50645015e0288035003e022c044805729e2033410b80db01ce3b4c76a86fd02d50336066802100a2022c02b808322be0d7c01e803502b208fc3b492bf2241033601080510116015c041915f06be489401a83f3033a48e41364057981a014604d8037007a00d400f86b9047201443f684a3012a51640d9807b01a6000c09d83c880a31ae400f801301c61ae400f8013006e032ca2c81fa807b00f435c803d006a008402895c306ae457c04180cc80a300f401a8021001a03340d483a0807b0ff4226962b006e12040c6844d0136128c25486a503ea05042f781c50362118201ac03d026a026c35c813501ca00f401a801f0042004c028835f0e8a371c30c876100ae1b4c20181ae826b00d400f800504ce0172072c03d006a04d411c8035007a069c00f80130942008404d8489238a01463e887d3033e044c2d68051082203940e241a78d7200f20cec0bf0042022cc2481e506bd00f60108035011600f41af915f0187020c606403d806a079405f40358d5600f419987250e52026c0e480c3166200d201ec6ab007a0674a959559034e1ca417280cd166207e20d3d2bf0369067601e86ab033a1ca40d381b5071650820dac01f08c2024414c822703be06d20d3c6ab01350676355809b004206ec3f0803d033a609c098419d804206ec3f0803d0d4e1aac90781a708c2076c2188cd30c720ff40ce80cc834f1a9c0c98009007a07140de876904e2047c14a8061136900f635380210e4a069c01e962b10de0ff20dec01f00420e848af827100c20c8a0ddc5ef0ec212120d3c7270e4a1a84353801f004254acaac805d257e)))) (q (q (ReplayFast.packedGroup 6 0x312080c0951e9e040207ac2ff00ca03d4ae7410d80ee1f2c032810d2dbe573a077c0310035027604982c280eb014c077800a807b182401e809d015e01d2085c0af07f9041608e80b880cf019c0b5410384321b1c17f41018012003c14d80b8808f011c05d402f805e053c3868705068503fe3de9237032901ee03d816a81fb0d2414f836904a5039e88c850b051e08b206fd1190e4a444c16181830f6e06643ee911681ab009401f40c980ca43f4883850709ea1c7c06c82fe8023004406440b58022094204fc011048d01a60088aa680cb00440f4404d802229ca01fc01101a900be0a782e70e060d42015c2b70035009e2788026802b00441528291026d00460ba8015007e05fc02682b300d2004200ac02f02ea06dc03b802b002a00040cc88e124de0a9c4b28735060d00be01f8011009a0f440bf80de805700fc0bf800103320044026817702e61fa41e880de802b0134000819900560a0c1c380150ea203ec1878011078601dc9528a9b046a0aa40178064805700fc0bf80110216041c0b4802b034a506c02a829a807f00fc00a857500020664008817502ee05a415780b500ee0a3c112927b0f9613c414180e7023e1d24a6b895312ba256494288d711fa4b1c13882931162027c075825881cf047494998ad0216069201fc015000206642e1801102ea05dc026811d02ca53cc9e18077051e0e5c1e8803f027a027c93792bb12ca047c43a92e924fa4a4ca8489ab303d01360bb804c81570474055817f01ce5f6c099810b012e069460640e7823a02ac0bf804f00aa039c00d40f38b3a16b41af401582ea05dc105858300220054969810f173e499c0cc811f004a0abc08e80ab02660a3c07e81b701d606b493980f30e8a00b497a809681fb047407e401580220094157811d00ee005407ec3d112122a6a079c4c5060a052c1244011802205d410c40278a0e009a077c615015d01c6038816a81cf041c08d406d80da05aa072c2ad2911034e23a80d281af0eb406b80b50ad25ba200ec0fd0039038e049801e81c310a49c882ac81b70a040b540d7816a4e4a069c2ad09b503460008188819b000410e40c5800204b2061c6970241012600780488183220411640818eca020205ec4930921004e009801e81631cfc19540af80026092053c00109dd0296000889a814700049e5409d80021ac2049c001024d023e00086b4811b00046224089800226f2039c43d00e5021e21e8676810b11740e2408388be071203dc511038901c633581c480db199c0e240678ca20712031c4170389017622881c480ab019c0e2404f80da0712021c433038900ce2c281c48023004405c40198df207fa008c001002100560bb887b02e500460ba8015033200cc0088019023e007425f81b6803b07fcc31401982ea00cc008801902ee009c00a8043022a007464a81b6803b1e54094801d079e10bc2c293830a1a2e2c09795112809010e0bb828f002a1e540ba803300220064013812900860a442c2831d2705010e0ba801d051606541204033833200640bb8027002a08ec0ba80fd036e1f2408a8231318205dc0cc8019004e005407e87e900ba010c147823b046200cc0ba81b70f9223444b285d9057e15242a786bb009e01540c087830ab211d436b94930f2a03f411d806300e20aac9c4943d0cd21a8c0f340718166177c11d827103720494144818f01a20fa448b87250421018e5bd949280ab11fc0e2817503be070c047889305760914210836c809f07140bb812902ea138c28781c311260914224805900c248f44c2827106023d0a021c01902ee009c00a80fd023e06640ba81b70f9208ec021896525d20454118986a80871f2407e804e806706640bb8019004e005407e87e900ba05d40db87c9025208ec20a803312ca010c08f804f84624f52021c51123ae1e542c2866702da0edc9c1403383321f242e4817724fa010c1478032808749f40ba81770416066408f828f29ad00ce3ca8944803300640ba823b036e1b2c0bb811504621f341d840198172006400a87652aa605dc147980d009d006600a823b097205d4150804300321bcc0b58291225208f40ac8033014e05dc04f810518021da420489312739010e01980150f9e05dc021924f009b05a4157404382ee216400a879d006612e411d883b023e0c7c0e28043017a04a41e7941524ae16ac05d8587118d010e00a8bbd017100ce05c84b9002a08ec0ba85df025205dc00886c7051e00cc3ce9863003a0f3ca0a81ff24ae05942d58585009a02ea019c6f3032a0cd2011c66d038900560bb8023002a05d4021809f077201544b488990066096c1384033802a008c0ba8043013e0ee402a896911d600cc11d82070a4206040e2851300e219ac908846703f1010e01282af003a0474c578025055e05d40198023008606040478015014e12e411d824b00c620f4c838eab2a6e3cba031c025055e09c411d8175049600cc01180430302023c00a84b9014e00742c38281023e177c0cc80630416147cb98828f052e54dc1d5406386821e2c031404382ea0a0408f878b003a177c1f082f30332082c02182710682018e7a68114808701c402140558d9664a2019c0630181005603180c10106071402a81d3004602e48fe8271033610bc28891d70b0e08ec0ba81b70f1a0ee4144807b03020214047811f0cce409cc5e847d0066) (q (ReplayFast.packedGroup 6 0x1d1c003402197e2001a00fd68b000d0076a74800680374b3c0034019a59a001a00bc699000d004627f8006801b0064003400b80060602004c017000f000c0078181000e06dc00582ff00120acc3c6846b0022175c03280250b7200fc00d807724de0ebc4b289692a4223ac2a2854711f65e0c09e80a12785002600780070012086404f8003000e003c0db800b05fe1b2c0c0858b09ce0192004c003001e02e444f8129001600440048065181e013c45a80ab02fe04cc9cc804d03b203ec8f5811e8017000c008800900f6003c0c080650016028c00681988017001c00081ad00150046001800f0021006e3e680768013000c04d8008801f00040cc800302f6026c14c837f04be09f2005c0030136002a003c0bf0006003c05c8077023a006c3d1801f079e014400e98e530c6059492b8199008a001c023809706d2101a00fc01b000205ec0cc80b900ee047400d816304ba07643c5833f25324be4034401b8002066400180b90102047c032857b03020044aa7890d24fa5b5c03b400f81722b141e88147028a000c04d80e302de0124077400d89f201da005c00301a20ff2004c0030002002c02989b1042d001e0038008800b00ac05b4003801e00140018029001a059c0768055009e02e414d8f4f096226540e486c523ed003e020800300520034002800f00d60b72007c041053201942838869121a49f403b804100060a6403285bb005200141b987cb01c61f940078697042612c40d18268801f00c4016805280070a7400d801f004600e40d1801f00460014006800300420a74000805f004e003c0cc402780720014a2c80d280470014006800300420a74000802700be030c27b912700460ab403b810f06ce07da013c003000a0a74006809127e6068c00f4003803e001414e800d0952024401681a3003e001414e800d0952024401684ab00fe000c0788151078a0f9c0f883bf042a008c15680bd104a4912011c00d0002001404280330031000e00f8005053a00342548091005a125c255808d0472000c3429244803f003400080050332007c010806f042e022c1bf850929e2034c04a401f8002066400280750a12007c04781c929e2034c00780c6803f14240008199001a001401780d9001f0dfc04a400d81c6003414e800d001e006e28480050139003e00d800f0002003401180188037003c02c800d00ee18ec00d82a5002a03b400080050a1209040cc87cb01720a3c07a80d70b761e1c15980eb1d0e06da007c00d04e20a8c007801b80020014073400f801a0004062800d0036000400782710546007c02e8037004e1ed400c403781260c72013c1050add007e006801b0002003c13882a3000a14240438d7505861ed402581550d0201ca00dc00100f1003e2ee8016801b18ec00080050172177c01e8037003e01b413880610b12003c05d8507004e0a3c02b822d04f60c7400d93f30019003e03080010332003c14f807d004e03d201ec07104e20a5403b80010332047c038827101fa18ec032857b00ce16ec2f0890f11fa4d1c15980b9000a446401e98e50359019e03280b9023a177c000800509ea141c17f8067014a0ab40bf807d01b206b404f8e05001e361c05780c1016215ba038c071023e02e403b800103321f2c06480cb0b7605ecae7890d24fa4c040ec92eb016a5f12065c001000a0a3c032827f07d60b0a064c11f0002141c074828f00ca094c1ea81d7067e0f3c12e40c58f6e006205fc0db023d02f637c86de80eb1be403a40bb81be05aa057c0c902d50206040816a81531be4a1b40038df2000a053c6f90a2d0296072816a810f1be404340a3830605aa014c02902d5025637c82a0811f1be4053408d8df20292044c6f9011d01fe37c808c80fb52540b540798df2090a02bc75f02d50146aa9816a808b1c8c0b5403d8e3e05aa01bc66902d5007e32d816a80371c940b540178df20652009c5dd2d05003e144829f0431002600480ba801b012c0394005801e126c24f80130a56038c009800f093e001407f80170c2a00c4ad581eb0036047c00f8729019a02bc053827904ee584c0ad800d0291007e1fe810b0d121c740a1401b802e003cad581eb0c2a586424f8001000a1e8c00d86a30e3a1ca40b083fd04365bd439d822a80371e8c00280c4802f003c24f800501fe072c1fc812b007a1a2439480a30112005c3d180c4802f047c11c80012f6e48dc0ab4013801e00140be82b115a605cc0e583f90d121ca4051816b053a0b3a007c0010332001405f80e30422586400782b102e6065c91180dd002e0fec0c582df0ea20b1c08f820d129e03dc0268299064d003e0718005000201fc0cc80ff09c601dc05e810f02d60ba40148723103212d42e580bf2c3202a4108809301ba00040cc8077021e022c0fe823b0026033c00d800f040201cc0df81eb06c60e5c00f93c30219007e2fe800103320a640bd824d05960d2c034804531f662c40d0401b8412006c2f38056802702fc08380f9123609cc034817b00990016251801300fa3cb404a817d006e0012009c4a3039600dc0808095003e004c03c80510196131a080c4a304220402087c69b06610146045849d053a083c114816b216a0ba4221844d0e56014207fc0e3021e00c407f810f83963cb4b7f80be81ff586408080ff01720474087813100fd043e39485bd011503fe000800d01fe) (ReplayFast.packedGroup 4 0x8c49b8026801b002c2d485ad0f9e13640cc8003006e00cc08e8012800f002c06a82b3001206dc2ac8569085201dc0038787055a00e426a84d7002a00ec00687cf00b606640d58036801b002c03285b90032244449b890f26b623f4486927d23d2004400481b71062006c0cc802b0019006e0058011001206dc2ee883b1b36047c026878b088e006a01dc5b102b620e201cc00b00ca16e406a8007055a0064487935b121a47a42bc84370ad600440af81230b42002c156856b12a2013407091f300b24cc2003c00b00ee0074214806500220bfc003846b274500760058065002216e400481b711ce239493e890b0c2e433c026811f24be06645cf81550039001e00582ff085215ac0328011001206dc0b2815f07a21684003929100762394021890b0246185c4a8804c8057305c013801c8013000440b80090016066401b800b0332005c03b881700ca004401582b301d61e344b3881502aa15cc5cf804c8057002c0cc80770f9a4a2c6a482f90e8a385c0168397009a00ac9b381548017003c0054037807200dc032403980ee1714008811f219e257c48640378fb6003409c40078206001a001c0030152001a018c0070006029a00ac015000d00be0018089000d00b61b080068057230c00340298132001a013c81b000d00969b180068047))) (q (ReplayFast.packedGroup 3 0xc00380d50f2204742c48b8b0026166c097882b051a0bb40848154801b001c00184e10b5e4f0c06a4003800e019406a8009036e000c002c787002a02cc05686bb09a60474006817f00361e4400980050a46013c2f880630105006e0058019806e0102006c00b0b7200642bc8911005224dc0cc8025006a047a001c0d5001206dc3c38015000e0194159800d0046006c00184d90b4e007c2c48012803f002c2dc811f006e1e2c00f819900421a5c3a280f2804715b40ae8838803700240db80d5000e1e1c00a800d0002002c0328011001206dc2ee8199006e1e448b3803300ee05743e586c1009a185c2b9802d1222) (q (ReplayFast.packedGroup 1 0x284a8782ff09ae0012000c00101aa001c001802f001600240db8199006e005c0328011023a162400980311bb1000e0058019001206dc00686e50dc2) (ReplayFast.packedGroup 0 0xf01aa002c0328001001206dc03b83cf31ca04a40b2801d0d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37285 : (runProg 6 (evenMask 217) (s37285,get4 s37285 0) p37285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h76 h78 h81 h88 h92 h93 h112
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37285 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,Z7440,(R u1 Z5 1)⟩,⟨Z1084,(R Z5079 u78 78),Z1084,Z1084⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5642,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6730 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,(R Z7575 u88 88),(R u65 Z231 65)⟩,⟨(R u22 Z1203 22),(R Z5158 u78 78),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1944,(R Z5791 u112 112),Z1944,Z1944⟩,⟨(R u49 Z2700 49),Z6908,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z478,Z3733,(R Z7663 u88 88),Z478⟩,⟨Z1353,(R (R Z5263 u93 93) u112 112),Z1353,Z1353⟩,⟨(R u8 Z2064 8),Z6134,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2846,(R Z7008 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4160 u78 78),Z7769,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1535,Z5518,Z1535,Z1535⟩,⟨(R u107 Z2271 107),(R Z6482 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2997,Z7218,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,Z7464,(R u1 Z39 1)⟩,⟨(R u22 Z1106 22),(R (R Z5110 u78 78) u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1779,(R Z5675 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z6796 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3569,Z7600,Z300⟩,⟨Z1219,(R Z5175 u78 78),Z1219,Z1219⟩,⟨Z1984,(R Z5843 u112 112),Z1984,Z1984⟩,⟨Z2762,Z6946,Z2762,Z2762⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3789,(R (R Z7681 u64 64) u88 88),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1382,Z5297,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7041 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z959,Z4376,Z7791,Z959⟩,⟨Z1577,(R Z5554 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2317 109),(R Z6552 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z7246,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3295,(R (R Z7502 u88 88) u92 92),(R u1 Z89 1)⟩,⟨Z1151,(R Z5126 u78 78),Z1151,Z1151⟩,⟨Z1850,(R Z5718 u93 93),Z1850,Z1850⟩,⟨Z2645,(R Z6825 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z352,Z3614,Z7625,Z352⟩,⟨Z1308,(R Z5191 u78 78),Z1308,Z1308⟩,⟨Z2009,(R Z5867 u112 112),Z2009,Z2009⟩,⟨Z2793,Z6969,Z2793,Z2793⟩⟩,⟨⟨(R u45 Z628 45),Z3858,(R Z7704 u64 64),(R u45 Z628 45)⟩,⟨Z1422,Z5343,Z1422,Z1422⟩,⟨Z2205,(R Z6346 u64 64),Z2205,Z2205⟩,⟨(R u113 Z2937 113),(R Z7111 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z990,Z4636,Z990,Z990⟩,⟨Z1604,(R Z5587 u93 93),Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R Z6597 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3102 u92 92),Z7398,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3327,Z7536,(R u8 Z160 8)⟩,⟨Z1173,(R (R Z5142 u78 78) u93 93),Z1173,Z1173⟩,⟨Z1886,Z5761,Z1886,Z1886⟩,⟨Z2668,Z6871,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z369 8),Z3675,(R (R Z7646 u88 88) u92 92),(R u8 Z369 8)⟩,⟨Z1324,Z5244,Z1324,Z1324⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2827,Z6990,Z2827,Z2827⟩⟩,⟨⟨(R Z773 u80 80),Z3880,(R (R Z7740 u64 64) u92 92),(R Z773 u80 80)⟩,⟨Z1492,Z5382,Z1492,Z1492⟩,⟨(R u107 Z2233 107),Z6440,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2979,(R Z7144 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z1006,(R (R Z5062 u78 78) u93 93),Z1006,Z1006⟩,⟨Z1630,(R Z5620 u112 112),Z1630,Z1630⟩,⟨(R Z2456 u64 64),Z6674,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3180 u64 64),Z7421,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3204,(R Z7445 u92 92),(R u65 Z20 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5084 u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1731,(R Z5646 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z6747 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3498,Z7579,Z244⟩,⟨(R u8 Z1207 8),(R Z5162 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1964,(R Z5807 u112 112),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6916 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3756,(R Z7667 u88 88),(R u76 Z489 76)⟩,⟨(R Z1357 u92 92),Z5269,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u8 Z2068 8),Z6156,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2853,Z7018,Z2853,Z2853⟩⟩,⟨⟨Z907,(R Z4176 u78 78),Z7774,Z907⟩,⟨(R u22 Z1539 22),Z5529,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6494 u92 92),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3005 43),(R Z7227 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,Z7479,(R u1 Z44 1)⟩,⟨(R u22 Z1110 22),(R Z5114 u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1784,(R Z5693 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6806 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3575,(R Z7604 u64 64),Z320⟩,⟨Z1255,(R Z5179 u78 78),Z1255,Z1255⟩,⟨Z1988,(R Z5853 u112 112),Z1988,Z1988⟩,⟨Z2772,Z6956,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z557 107),Z3800,(R (R Z7686 u64 64) u88 88),(R u107 Z557 107)⟩,⟨Z1397,(R Z5305 u112 112),Z1397,Z1397⟩,⟨Z2175,(R Z6312 u92 92),Z2175,Z2175⟩,⟨Z2880,Z7086,Z2880,Z2880⟩⟩,⟨⟨Z969,(R Z4404 u112 112),(R Z7795 u64 64),Z969⟩,⟨Z1582,(R Z5567 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z6564 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),(R Z7255 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3303,(R Z7507 u88 88),(R u65 Z117 65)⟩,⟨Z1155,(R Z5130 u78 78),Z1155,Z1155⟩,⟨Z1859,(R (R Z5727 u93 93) u112 112),Z1859,Z1859⟩,⟨Z2650,(R Z6839 u92 92),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z357 8),Z3633,(R Z7632 u64 64),(R u8 Z357 8)⟩,⟨Z1312,Z5204,Z1312,Z1312⟩,⟨Z2020,(R Z5990 u92 92),Z2020,Z2020⟩,⟨Z2804,(R Z6973 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3862,Z7724,(R (R Z665 u78 78) u93 93)⟩,⟨Z1431,Z5353,Z1431,Z1431⟩,⟨(R u43 Z2213 43),(R Z6362 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2958,(R (R Z7117 u64 64) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z994,(R Z4676 u112 112),Z994,Z994⟩,⟨Z1608,(R Z5598 u93 93),Z1608,Z1608⟩,⟨(R u45 Z2339 45),Z6613,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3108 45),Z7405,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z177,Z3357,Z7557,Z177⟩,⟨Z1188,(R (R Z5146 u78 78) u93 93),Z1188,Z1188⟩,⟨Z1890,Z5772,Z1890,Z1890⟩,⟨Z2672,Z6887,Z2672,Z2672⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3683,(R (R Z7650 u88 88) u92 92),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1330,Z5248,Z1330,Z1330⟩,⟨Z2052,(R Z6064 u92 92),Z2052,Z2052⟩,⟨Z2832,(R Z6994 u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3884,(R (R Z7747 u64 64) u92 92),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1523,(R Z5392 u112 112),Z1523,Z1523⟩,⟨(R u107 Z2238 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2985,(R Z7171 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z1014,(R Z5066 u78 78),Z1014,Z1014⟩,⟨(R u16 Z1639 16),Z5625,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3184 u64 64),(R Z7425 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,(R Z7451 u92 92),(R u65 Z25 65)⟩,⟨(R u22 Z1098 22),(R Z5102 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1756,(R (R Z5658 u93 93) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z6781 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3506,(R Z7588 u92 92),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u8 Z1211 8),(R (R Z5167 u78 78) u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1972,Z5814,Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z6936 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3761,(R Z7673 u88 88),(R Z510 u78 78)⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨Z2081,(R Z6186 u88 88),Z2081,Z2081⟩,⟨(R Z2862 u64 64),(R Z7026 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z4208,(R Z7781 u64 64),(R (R Z931 u81 81) u86 86)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5539 u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2309 45),Z6518,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),(R Z7233 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3258,(R Z7487 u64 64),(R u65 Z64 65)⟩,⟨(R u22 Z1114 22),(R Z5118 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z1818 107),(R Z5701 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z6814,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z3585,Z7609,Z343⟩,⟨Z1284,(R (R Z5183 u78 78) u112 112),Z1284,Z1284⟩,⟨Z1992,Z5857,Z1992,Z1992⟩,⟨(R Z2782 u86 86),(R Z6961 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3826,(R Z7691 u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z1409 u92 92),Z5311,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2180,Z6322,Z2180,Z2180⟩,⟨(R Z2890 u88 88),(R Z7095 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z979,(R Z4496 u112 112),(R Z7826 u64 64),Z979⟩,⟨Z1586,(R Z5577 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6580,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3079,(R Z7264 u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3313 u112 112),Z7513,(R u65 Z127 65)⟩,⟨Z1161,(R Z5134 u78 78),Z1161,Z1161⟩,⟨Z1873,(R (R Z5743 u93 93) u112 112),Z1873,Z1873⟩,⟨Z2660,Z6850,Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3653,(R Z7637 u88 88),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1316,(R Z5230 u112 112),Z1316,Z1316⟩,⟨Z2029,Z6010,Z2029,Z2029⟩,⟨Z2816,(R Z6977 u88 88),Z2816,Z2816⟩⟩,⟨⟨Z688,Z3868,(R Z7729 u64 64),Z688⟩,⟨(R Z1439 u12 12),Z5362,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,(R Z7135 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z998,(R Z4708 u112 112),Z998,Z998⟩,⟨Z1618,(R (R Z5603 u93 93) u112 112),Z1618,Z1618⟩,⟨(R (R Z2381 u78 78) u112 112),Z6638,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 Z3137 109),Z7412,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3418,(R Z7567 u88 88),(R u76 Z187 76)⟩,⟨Z1193,(R Z5150 u78 78),Z1193,Z1193⟩,⟨(R u45 Z1905 45),Z5777,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2676,Z6897,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),Z3710,(R Z7654 u88 88),(R u65 Z437 65)⟩,⟨Z1339,(R Z5253 u112 112),Z1339,Z1339⟩,⟨(R u8 Z2056 8),Z6082,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2836,(R (R Z7000 u64 64) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4124 u78 78),(R Z7757 u92 92),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u22 Z1527 22),Z5405,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨Z2242,(R Z6464 u88 88),Z2242,Z2242⟩,⟨Z2989,(R Z7192 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z1031,(R Z5070 u78 78),Z1031,Z1031⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5630,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2513 113),Z6716,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3189,(R Z7429 u88 88),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),Z7457,(R u65 Z32 65)⟩,⟨(R u22 Z1102 22),(R Z5106 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1774,(R Z5667 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2557 113),Z6789,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3540,(R (R Z7596 u64 64) u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5171 u78 78),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z1980,(R Z5829 u112 112),Z1980,Z1980⟩,⟨Z2748,Z6941,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z532 43),Z3767,(R (R Z7677 u64 64) u88 88),(R u43 Z532 43)⟩,⟨Z1366,Z5282,Z1366,Z1366⟩,⟨(R (R Z2100 u72 72) u112 112),Z6226,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2867,Z7032,Z2867,Z2867⟩⟩,⟨⟨Z936,(R Z4236 u112 112),(R Z7786 u64 64),Z936⟩,⟨Z1573,(R Z5546 u112 112),Z1573,Z1573⟩,⟨(R u109 Z2313 109),(R Z6534 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R (R Z7237 u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,Z7492,(R u65 Z68 65)⟩,⟨(R u22 Z1121 22),(R (R Z5122 u78 78) u112 112),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u107 Z1830 107),(R Z5713 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6821 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z348 u72 72),Z3594,Z7619,(R Z348 u72 72)⟩,⟨(R Z1304 u81 81),(R Z5187 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1996,(R Z5863 u112 112),Z1996,Z1996⟩,⟨(R Z2786 u86 86),Z6965,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z3830,Z7697,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1415,Z5333,Z1415,Z1415⟩,⟨Z2201,Z6336,Z2201,Z2201⟩,⟨(R u113 Z2921 113),Z7103,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z985 u81 81),(R Z4571 u112 112),(R Z7839 u64 64),(R Z985 u81 81)⟩,⟨Z1590,Z5582,Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3090,Z7287,Z3090,Z3090⟩⟩⟩,⟨⟨⟨Z141,Z3322,(R Z7527 u92 92),Z141⟩,⟨Z1167,(R (R Z5138 u78 78) u93 93),Z1167,Z1167⟩,⟨Z1879,Z5753,Z1879,Z1879⟩,⟨Z2664,Z6863,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z365 8),Z3665,(R Z7641 u88 88),(R u8 Z365 8)⟩,⟨Z1320,Z5238,Z1320,Z1320⟩,⟨Z2043,Z6042,Z2043,Z2043⟩,⟨Z2820,(R (R Z6981 u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z762,Z3876,(R Z7735 u92 92),Z762⟩,⟨Z1488,Z5373,Z1488,Z1488⟩,⟨(R u107 Z2228 107),(R Z6402 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,Z7140,Z2973,Z2973⟩⟩,⟨⟨Z1002,(R Z5057 u78 78),Z1002,Z1002⟩,⟨(R Z1622 u93 93),Z5615,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6658,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3153 u93 93),Z7417,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3455,(R Z7571 u88 88),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R Z5154 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1925 109),(R Z5782 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2680,Z6904,Z2680,Z2680⟩⟩,⟨⟨Z455,Z3718,(R Z7658 u88 88),Z455⟩,⟨Z1343,(R Z5259 u93 93),Z1343,Z1343⟩,⟨Z2060,Z6110,Z2060,Z2060⟩,⟨Z2840,Z7004,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z793 16),(R Z4144 u78 78),(R Z7763 u92 92),(R u16 Z793 16)⟩,⟨Z1531,Z5512,Z1531,Z1531⟩,⟨(R u43 Z2247 43),(R Z6474 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2993,(R Z7201 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5075 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5634,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6722,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3196,(R (R Z7433 u64 64) u88 88),Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3201,Z7442,(R u1 Z9 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z5080 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5643 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6736 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7576 u88 88),(R u65 Z232 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5159 u78 78),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z1955,Z5792,Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z6911,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3735,(R Z7664 u88 88),(R Z483 u12 12)⟩,⟨(R Z1354 u92 92),(R Z5264 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u8 Z2065 8),Z6138,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2847,Z7012,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4164 u78 78),Z7770,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u22 Z1536 22),Z5519,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6484 u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2998,Z7223,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,Z7470,(R u1 Z40 1)⟩,⟨(R u22 Z1107 22),(R Z5111 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1780,(R Z5682 u112 112),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z6797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3570,Z7601,(R u8 Z308 8)⟩,⟨(R u8 Z1220 8),(R Z5176 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1985,(R Z5844 u112 112),Z1985,Z1985⟩,⟨Z2763,(R Z6947 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z551 107),Z3793,(R Z7682 u88 88),(R u107 Z551 107)⟩,⟨Z1383,(R Z5298 u112 112),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,Z7044,Z2874,Z2874⟩⟩,⟨⟨Z960,(R Z4380 u93 93),Z7792,Z960⟩,⟨Z1578,Z5556,Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z6554 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z7247 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3297,(R Z7503 u88 88),(R u1 Z91 1)⟩,⟨Z1152,(R (R Z5127 u78 78) u93 93),Z1152,Z1152⟩,⟨Z1853,(R (R Z5720 u93 93) u112 112),Z1853,Z1853⟩,⟨Z2646,(R (R Z6828 u64 64) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z354 8),Z3616,(R Z7626 u64 64),(R u8 Z354 8)⟩,⟨Z1309,(R Z5192 u78 78),Z1309,Z1309⟩,⟨Z2012,(R Z5868 u112 112),Z2012,Z2012⟩,⟨Z2795,(R Z6970 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),Z3859,Z7708,(R u45 Z634 45)⟩,⟨Z1424,(R Z5347 u112 112),Z1424,Z1424⟩,⟨Z2206,(R Z6354 u88 88),Z2206,Z2206⟩,⟨Z2942,(R Z7112 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z991,Z4640,Z991,Z991⟩,⟨Z1605,Z5588,Z1605,Z1605⟩,⟨(R u45 Z2336 45),(R Z6598 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3103 u92 92),(R Z7399 u88 88),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3328,Z7537,(R Z165 u12 12)⟩,⟨Z1185,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1185,Z1185⟩,⟨Z1887,(R Z5763 u112 112),Z1887,Z1887⟩,⟨Z2669,Z6872,Z2669,Z2669⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3677,(R (R Z7647 u88 88) u92 92),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1325,Z5245,Z1325,Z1325⟩,⟨Z2049,(R Z6054 u88 88),Z2049,Z2049⟩,⟨Z2828,(R Z6991 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z774 u80 80),Z3881,(R Z7742 u92 92),(R Z774 u80 80)⟩,⟨Z1519,(R Z5385 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2234 107),(R Z6450 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2982,Z7160,Z2982,Z2982⟩⟩,⟨⟨Z1007,(R Z5063 u78 78),Z1007,Z1007⟩,⟨(R u16 Z1631 16),Z5621,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(R Z6686 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R Z7422 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3205,(R Z7447 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5085 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1742,Z5647,Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3500,Z7584,Z247⟩,⟨Z1208,(R Z5163 u78 78),Z1208,Z1208⟩,⟨Z1965,(R Z5808 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z6933,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3758,(R Z7668 u88 88),(R u76 Z499 76)⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u8 Z2069 8),(R Z6166 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2856,(R Z7021 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z923,(R Z4180 u78 78),(R Z7775 u64 64),Z923⟩,⟨Z1558,Z5530,Z1558,Z1558⟩,⟨(R u45 Z2299 45),(R Z6496 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R (R Z7228 u88 88) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z7483,(R u1 Z45 1)⟩,⟨(R u22 Z1111 22),(R Z5115 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u43 Z1789 43),(R Z5698 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z6810,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3578,Z7605,Z340⟩,⟨Z1267,(R Z5180 u78 78),Z1267,Z1267⟩,⟨Z1989,(R Z5854 u112 112),Z1989,Z1989⟩,⟨Z2774,(R Z6958 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z558 107),Z3818,(R (R Z7687 u64 64) u88 88),(R u107 Z558 107)⟩,⟨Z1399,(R Z5306 u112 112),Z1399,Z1399⟩,⟨Z2176,Z6314,Z2176,Z2176⟩,⟨Z2883,Z7091,Z2883,Z2883⟩⟩,⟨⟨Z970,Z4420,(R Z7796 u64 64),Z970⟩,⟨Z1583,Z5568,Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z6570,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),(R (R Z7256 u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3305,(R Z7508 u88 88),(R u65 Z118 65)⟩,⟨Z1158,(R Z5131 u78 78),Z1158,Z1158⟩,⟨Z1862,(R (R Z5733 u93 93) u112 112),Z1862,Z1862⟩,⟨Z2651,(R Z6842 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3637,(R (R Z7633 u88 88) u92 92),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1313,Z5222,Z1313,Z1313⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨Z2807,(R Z6974 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z682 16),Z3863,(R Z7726 u64 64),(R u16 Z682 16)⟩,⟨(R Z1434 u12 12),Z5356,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u43 Z2214 43),(R Z6364 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,Z7119,Z2959,Z2959⟩⟩,⟨⟨Z995,(R Z4696 u112 112),Z995,Z995⟩,⟨Z1615,(R Z5599 u93 93),Z1615,Z1615⟩,⟨(R u109 Z2360 109),Z6614,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),Z7406,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3395,(R Z7560 u64 64),(R u76 Z181 76)⟩,⟨Z1189,(R (R Z5147 u78 78) u93 93),Z1189,Z1189⟩,⟨(R u45 Z1892 45),Z5773,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R Z6889 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z376 8),Z3684,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u8 Z376 8)⟩,⟨Z1332,Z5249,Z1332,Z1332⟩,⟨(R u8 Z2053 8),Z6066,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2833,(R Z6995 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z780 16),Z3885,(R (R Z7753 u64 64) u92 92),(R u16 Z780 16)⟩,⟨(R u22 Z1524 22),Z5402,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2239 107),(R Z6458 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,Z7189,Z2986,Z2986⟩⟩,⟨⟨Z1018,(R Z5067 u78 78),Z1018,Z1018⟩,⟨(R u16 Z1642 16),Z5626,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2509 113),(R Z6710 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3185,(R Z7426 u88 88),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3209,(R (R Z7452 u64 64) u92 92),(R u65 Z27 65)⟩,⟨(R u22 Z1099 22),(R Z5103 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1768,(R Z5661 u93 93),Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z6784,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3512,(R Z7589 u92 92),(R u22 Z267 22)⟩,⟨(R u22 Z1212 22),(R Z5168 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1973,Z5819,Z1973,Z1973⟩,⟨(R u113 Z2726 113),Z6937,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3762,(R Z7674 u88 88),Z512⟩,⟨Z1362,Z5275,Z1362,Z1362⟩,⟨Z2087,(R Z6194 u92 92),Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z7027,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4212 u93 93),Z7782,(R (R Z932 u81 81) u86 86)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5540 u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2310 45),Z6520,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),(R Z7234 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,(R Z7488 u64 64),(R u65 Z65 65)⟩,⟨(R u22 Z1115 22),(R Z5119 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u107 Z1819 107),Z5705,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6817 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z3589,(R Z7611 u64 64),Z344⟩,⟨Z1290,(R (R Z5184 u78 78) u112 112),Z1290,Z1290⟩,⟨Z1993,Z5858,Z1993,Z1993⟩,⟨(R Z2783 u86 86),Z6962,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3827,(R Z7693 u92 92),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1410 u92 92),Z5328,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2195,Z6326,Z2195,Z2195⟩,⟨(R Z2891 u88 88),Z7098,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z980,(R Z4516 u93 93),Z7833,Z980⟩,⟨Z1587,(R Z5578 u112 112),Z1587,Z1587⟩,⟨(R u109 Z2328 109),Z6582,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,Z7283,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3314 u112 112),(R Z7522 u92 92),(R u65 Z128 65)⟩,⟨Z1162,(R Z5135 u78 78),Z1162,Z1162⟩,⟨Z1875,(R (R Z5744 u93 93) u112 112),Z1875,Z1875⟩,⟨Z2661,Z6851,Z2661,Z2661⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3654,(R Z7638 u88 88),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1317,Z5231,Z1317,Z1317⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨Z2817,(R Z6978 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z696,Z3873,(R Z7731 u64 64),Z696⟩,⟨Z1468,(R Z5363 u93 93),Z1468,Z1468⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2968,Z7137,Z2968,Z2968⟩⟩,⟨⟨Z999,Z4716,Z999,Z999⟩,⟨(R Z1619 u93 93),Z5611,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6646,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7413 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3451,(R (R Z7568 u88 88) u92 92),(R Z190 u72 72)⟩,⟨Z1194,(R Z5151 u78 78),Z1194,Z1194⟩,⟨Z1913,(R Z5779 u112 112),Z1913,Z1913⟩,⟨Z2677,Z6898,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z440 65),Z3712,(R Z7655 u88 88),(R u65 Z440 65)⟩,⟨Z1340,Z5255,Z1340,Z1340⟩,⟨Z2057,Z6086,Z2057,Z2057⟩,⟨Z2837,Z7001,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z787 16),(R Z4128 u78 78),(R Z7759 u92 92),(R u16 Z787 16)⟩,⟨(R u22 Z1528 22),(R Z5408 u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2243 43),(R Z6466 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2990,Z7193,Z2990,Z2990⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5071 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1673 u88 88) u92 92),Z5631,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2515 113),Z6718,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3191,(R Z7430 u88 88),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3234 u64 64),Z7458,(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1103 22),(R Z5107 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1775,Z5669,Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z6792 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3553,Z7597,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z1216 22),(R Z5172 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1981,(R Z5830 u112 112),Z1981,Z1981⟩,⟨(R u22 Z2749 22),Z6942,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3769,(R Z7678 u88 88),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1368,Z5284,Z1368,Z1368⟩,⟨(R (R Z2101 u72 72) u112 112),Z6294,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2868,(R Z7033 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z941,Z4248,Z7787,Z941⟩,⟨Z1574,Z5547,Z1574,Z1574⟩,⟨(R u109 Z2314 109),(R Z6538 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R Z7238 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3291,Z7493,(R u65 Z69 65)⟩,⟨Z1148,(R Z5123 u78 78),Z1148,Z1148⟩,⟨Z1833,(R Z5714 u93 93),Z1833,Z1833⟩,⟨Z2628,(R Z6822 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u72 72),Z3595,(R Z7622 u64 64),(R Z349 u72 72)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5188 u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z1999,(R Z5864 u112 112),Z1999,Z1999⟩,⟨Z2787,Z6966,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3831,Z7699,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1417,(R Z5335 u112 112),Z1417,Z1417⟩,⟨Z2202,Z6338,Z2202,Z2202⟩,⟨(R u113 Z2924 113),Z7105,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z986 u81 81),(R Z4572 u112 112),Z7843,(R Z986 u81 81)⟩,⟨Z1591,Z5584,Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z6590,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3099,Z7288,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3324,(R (R Z7530 u64 64) u92 92),(R u8 Z148 8)⟩,⟨Z1170,(R (R Z5139 u78 78) u93 93),Z1170,Z1170⟩,⟨Z1882,Z5754,Z1882,Z1882⟩,⟨Z2665,(R Z6868 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z366 8),Z3670,(R (R Z7642 u64 64) u88 88),(R u8 Z366 8)⟩,⟨Z1321,Z5240,Z1321,Z1321⟩,⟨Z2044,Z6044,Z2044,Z2044⟩,⟨Z2821,(R Z6982 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z764,Z3877,(R Z7736 u92 92),Z764⟩,⟨Z1489,(R Z5377 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2229 107),(R Z6404 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,Z7141,Z2975,Z2975⟩⟩,⟨⟨Z1003,(R Z5059 u78 78),Z1003,Z1003⟩,⟨(R Z1624 u93 93),Z5617,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6660,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,Z7418,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3456,(R Z7572 u88 88),(R u65 Z225 65)⟩,⟨(R Z1198 u88 88),(R Z5155 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1930 109),Z5783,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z6905 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3719,(R (R Z7659 u64 64) u88 88),Z459⟩,⟨Z1350,(R Z5260 u93 93),Z1350,Z1350⟩,⟨Z2061,Z6118,Z2061,Z2061⟩,⟨Z2841,Z7005,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4148 u78 78) u93 93),(R Z7764 u92 92),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1532,Z5513,Z1532,Z1532⟩,⟨(R u43 Z2248 43),(R Z6476 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2994,(R Z7215 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5076 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5638 u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2522,Z6723,Z2522,Z2522⟩,⟨Z3197,(R Z7434 u92 92),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R Z7443 u64 64),(R u1 Z18 1)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5082 u78 78),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5644 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,(R (R Z7577 u64 64) u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1205 22),(R (R Z5160 u78 78) u112 112),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z1956,Z5798,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z6913,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z484,Z3737,(R Z7665 u88 88),Z484⟩,⟨(R Z1355 u92 92),(R Z5265 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2066,Z6148,Z2066,Z2066⟩,⟨Z2850,Z7014,Z2850,Z2850⟩⟩,⟨⟨Z883,(R Z4168 u78 78),Z7771,Z883⟩,⟨(R u22 Z1537 22),(R Z5521 u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u107 Z2276 107),(R Z6486 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7225,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3239,Z7477,(R u1 Z42 1)⟩,⟨(R u22 Z1108 22),(R Z5112 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1781,Z5686,Z1781,Z1781⟩,⟨Z2600,Z6798,Z2600,Z2600⟩⟩,⟨⟨(R u8 Z309 8),Z3572,Z7602,(R u8 Z309 8)⟩,⟨(R u8 Z1221 8),(R Z5177 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1986,(R Z5845 u112 112),Z1986,Z1986⟩,⟨Z2768,Z6950,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z554 107),Z3794,(R Z7683 u88 88),(R u107 Z554 107)⟩,⟨Z1385,(R Z5303 u112 112),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6308,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,(R Z7070 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z967,(R Z4401 u112 112),(R Z7793 u64 64),Z967⟩,⟨Z1579,(R Z5561 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z6556 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z7248 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3299,(R Z7504 u88 88),(R u1 Z100 1)⟩,⟨Z1153,(R Z5128 u78 78),Z1153,Z1153⟩,⟨Z1856,(R Z5721 u93 93),Z1856,Z1856⟩,⟨Z2647,Z6830,Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3619,Z7628,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨Z2017,Z5869,Z2017,Z2017⟩,⟨Z2796,(R Z6971 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u109 Z657 109),Z3860,Z7710,(R u109 Z657 109)⟩,⟨Z1426,Z5348,Z1426,Z1426⟩,⟨(R u43 Z2210 43),(R Z6356 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7114 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨Z1606,(R Z5593 u112 112),Z1606,Z1606⟩,⟨(R u45 Z2337 45),Z6610,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3104 u92 92),(R Z7401 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3337,(R Z7538 u64 64),(R u76 Z175 76)⟩,⟨Z1186,(R (R Z5144 u78 78) u93 93),Z1186,Z1186⟩,⟨Z1888,(R Z5769 u112 112),Z1888,Z1888⟩,⟨Z2670,(R Z6873 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3680,(R (R Z7648 u88 88) u92 92),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1326,Z5246,Z1326,Z1326⟩,⟨Z2050,(R Z6056 u88 88),Z2050,Z2050⟩,⟨Z2830,(R Z6992 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z775 u80 80),Z3882,(R Z7744 u92 92),(R Z775 u80 80)⟩,⟨Z1520,Z5390,Z1520,Z1520⟩,⟨(R u107 Z2236 107),(R Z6452 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R Z7162 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨(R u16 Z1633 16),Z5623,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7423 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3206,(R Z7448 u92 92),(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R Z5086 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1745,Z5648,Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R Z6763 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),Z3503,Z7586,(R u22 (R u8 Z261 8) 22)⟩,⟨(R u8 Z1209 8),(R Z5164 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1967,(R Z5809 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z6934 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3759,(R Z7669 u88 88),(R u76 Z500 76)⟩,⟨(R Z1359 u92 92),(R Z5272 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨Z2859,Z7022,Z2859,Z2859⟩⟩,⟨⟨Z924,(R Z4184 u78 78),Z7776,Z924⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5532 u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2300 45),Z6498,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7229 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3250,Z7484,(R u65 Z62 65)⟩,⟨(R u22 Z1112 22),(R (R Z5116 u78 78) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u43 Z1792 43),(R Z5699 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3581,Z7607,Z341⟩,⟨Z1278,(R Z5181 u78 78),Z1278,Z1278⟩,⟨Z1990,(R Z5855 u112 112),Z1990,Z1990⟩,⟨Z2777,(R Z6959 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z593 76),Z3823,(R Z7688 u92 92),(R u76 Z593 76)⟩,⟨(R Z1407 u92 92),Z5307,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2177,Z6316,Z2177,Z2177⟩,⟨(R Z2888 u88 88),Z7092,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z971,(R Z4452 u112 112),Z7808,Z971⟩,⟨Z1584,Z5571,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),Z7261,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3308,(R (R Z7511 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1159,(R Z5132 u78 78),Z1159,Z1159⟩,⟨Z1863,(R Z5734 u93 93),Z1863,Z1863⟩,⟨Z2652,(R Z6843 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z359 8),Z3639,(R Z7634 u88 88),(R u8 Z359 8)⟩,⟨Z1314,Z5223,Z1314,Z1314⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨Z2809,(R Z6975 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z683 16),Z3864,Z7727,(R u16 Z683 16)⟩,⟨Z1435,(R Z5358 u112 112),Z1435,Z1435⟩,⟨(R u43 Z2216 43),Z6366,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2960,Z7125,Z2960,Z2960⟩⟩,⟨⟨Z996,(R Z4700 u112 112),Z996,Z996⟩,⟨Z1616,(R Z5600 u93 93),Z1616,Z1616⟩,⟨(R u109 Z2361 109),Z6622,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3121 45),(R Z7410 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3397,Z7561,(R u76 Z182 76)⟩,⟨Z1190,(R Z5148 u78 78),Z1190,Z1190⟩,⟨(R u45 Z1898 45),(R Z5774 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2674,Z6892,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z408 1),Z3686,(R Z7652 u88 88),(R u1 Z408 1)⟩,⟨Z1333,Z5250,Z1333,Z1333⟩,⟨Z2054,Z6068,Z2054,Z2054⟩,⟨Z2834,(R Z6997 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z781 16),Z3886,(R Z7754 u92 92),(R u16 Z781 16)⟩,⟨Z1525,(R Z5403 u112 112),Z1525,Z1525⟩,⟨(R u107 Z2240 107),(R Z6460 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2987,(R Z7190 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z1019,(R (R Z5068 u78 78) u112 112),Z1019,Z1019⟩,⟨(R Z1647 u64 64),(R Z5627 u112 112),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2511 113),Z6713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3186,(R Z7427 u88 88),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3210,Z7455,(R u65 Z28 65)⟩,⟨(R u22 Z1100 22),(R (R Z5104 u78 78) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1771,(R Z5662 u93 93),Z1771,Z1771⟩,⟨(R u113 Z2555 113),Z6787,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3531,(R Z7593 u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5169 u78 78),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z1975,(R Z5823 u112 112),Z1975,Z1975⟩,⟨Z2731,Z6938,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z528 43),Z3763,(R Z7675 u88 88),(R u43 Z528 43)⟩,⟨Z1363,Z5276,Z1363,Z1363⟩,⟨(R (R Z2097 u72 72) u112 112),Z6198,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2865 u64 64),(R Z7030 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z933 u81 81),Z4216,Z7783,(R Z933 u81 81)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5542,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2311 45),Z6526,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),(R Z7235 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨(R u22 Z1116 22),(R Z5120 u78 78),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u107 Z1827 107),Z5707,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,Z3591,Z7614,Z346⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5185 u78 78) u112 112),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1994,Z5860,Z1994,Z1994⟩,⟨(R Z2784 u86 86),Z6963,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z3828,(R Z7695 u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R Z1411 u92 92),(R Z5329 u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2197,Z6330,Z2197,Z2197⟩,⟨(R Z2892 u88 88),Z7099,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4536 u93 93) u112 112),Z7834,(R Z983 u81 81)⟩,⟨Z1588,(R Z5579 u112 112),Z1588,Z1588⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z3083,Z7284,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3315 u112 112),(R Z7523 u92 92),(R u65 Z130 65)⟩,⟨Z1164,(R Z5136 u78 78),Z1164,Z1164⟩,⟨Z1876,(R (R Z5745 u93 93) u112 112),Z1876,Z1876⟩,⟨Z2662,Z6852,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z363 8),Z3656,(R Z7639 u88 88),(R u8 Z363 8)⟩,⟨Z1318,Z5234,Z1318,Z1318⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨Z2818,(R Z6979 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z724,Z3874,(R Z7732 u64 64),Z724⟩,⟨Z1471,(R (R Z5368 u93 93) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2226 107),Z6394,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2970,Z7138,Z2970,Z2970⟩⟩,⟨⟨Z1000,Z4720,Z1000,Z1000⟩,⟨(R Z1620 u93 93),(R Z5612 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6654,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),Z7414,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3452,(R Z7569 u88 88),(R u1 Z206 1)⟩,⟨(R Z1195 u88 88),(R (R Z5152 u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1918 109),(R Z5780 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2678,(R Z6900 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R Z7656 u88 88),(R u65 Z446 65)⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨(R u8 Z2058 8),Z6094,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2838,Z7002,Z2838,Z2838⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4136 u78 78),(R Z7760 u92 92),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1529,(R Z5409 u112 112),Z1529,Z1529⟩,⟨(R u43 Z2244 43),(R Z6470 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,Z7198,Z2991,Z2991⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5072 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5632,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),(R Z6719 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3193,(R Z7431 u88 88),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3235 u64 64),Z7459,Z35⟩,⟨(R u22 Z1104 22),(R Z5108 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1777,Z5670,Z1777,Z1777⟩,⟨Z2575,Z6793,Z2575,Z2575⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3555,Z7598,(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5173 u78 78) u112 112),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z1982,(R Z5831 u112 112),Z1982,Z1982⟩,⟨(R u22 Z2750 22),Z6944,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3773,(R Z7679 u88 88),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1371,(R Z5287 u112 112),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6300,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,(R Z7036 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z957,(R Z4296 u112 112),Z7788,Z957⟩,⟨Z1575,Z5549,Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R Z6540 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),Z7239,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3292,Z7497,(R u65 Z70 65)⟩,⟨Z1149,(R Z5124 u78 78),Z1149,Z1149⟩,⟨Z1837,(R Z5715 u93 93),Z1837,Z1837⟩,⟨Z2634,(R Z6823 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R Z350 u72 72),Z3596,Z7623,(R Z350 u72 72)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5189 u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2006,(R Z5865 u112 112),Z2006,Z2006⟩,⟨Z2790,Z6967,Z2790,Z2790⟩⟩,⟨⟨Z618,Z3843,Z7702,Z618⟩,⟨Z1418,Z5339,Z1418,Z1418⟩,⟨Z2203,Z6342,Z2203,Z2203⟩,⟨(R u113 Z2928 113),(R Z7106 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z988 u81 81),(R Z4604 u112 112),(R Z7851 u64 64),(R Z988 u81 81)⟩,⟨Z1592,Z5585,Z1592,Z1592⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3100 u92 92),(R Z7289 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z151,Z3325,Z7533,Z151⟩,⟨Z1171,(R (R Z5140 u78 78) u93 93),Z1171,Z1171⟩,⟨Z1884,(R Z5756 u112 112),Z1884,Z1884⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3671,(R (R Z7643 u88 88) u92 92),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1322,(R Z5242 u112 112),Z1322,Z1322⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨Z2822,Z6983,Z2822,Z2822⟩⟩,⟨⟨Z767,Z3878,(R Z7737 u92 92),Z767⟩,⟨Z1490,Z5378,Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z6416,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2976,Z7142,Z2976,Z2976⟩⟩,⟨⟨Z1004,(R Z5060 u78 78),Z1004,Z1004⟩,⟨Z1625,Z5618,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6662,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3176,Z7419,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3458,(R Z7573 u88 88),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z5156 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1931 109),Z5786,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6906,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3721,(R Z7661 u88 88),Z466⟩,⟨Z1351,(R Z5261 u93 93),Z1351,Z1351⟩,⟨(R u8 Z2062 8),(R Z6122 u88 88),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2843,Z7006,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4152 u78 78),(R (R Z7765 u64 64) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u22 Z1533 22),Z5515,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u43 Z2250 43),(R Z6478 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2995,Z7216,Z2995,Z2995⟩⟩,⟨⟨Z1042,(R (R Z5077 u78 78) u93 93),Z1042,Z1042⟩,⟨Z1678,Z5639,Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6725,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3198,Z7435,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3203,(R Z7444 u92 92),(R u65 Z19 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R Z5083 u78 78) u112 112),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6742,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3495,(R Z7578 u92 92),(R u65 Z239 65)⟩,⟨Z1206,(R Z5161 u78 78),Z1206,Z1206⟩,⟨Z1962,(R Z5802 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6915,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3739,(R (R Z7666 u64 64) u88 88),(R u76 Z488 76)⟩,⟨(R Z1356 u92 92),(R Z5267 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u8 Z2067 8),Z6154,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2852,Z7016,Z2852,Z2852⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4172 u78 78) u112 112),Z7772,(R u22 Z894 22)⟩,⟨Z1538,(R Z5527 u112 112),Z1538,Z1538⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6490 u64 64) u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3002 43),(R Z7226 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3241,(R Z7478 u64 64),(R u1 Z43 1)⟩,⟨(R u22 Z1109 22),(R Z5113 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1782,(R Z5688 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3574,Z7603,(R u8 Z310 8)⟩,⟨Z1254,(R (R Z5178 u78 78) u112 112),Z1254,Z1254⟩,⟨Z1987,(R Z5846 u112 112),Z1987,Z1987⟩,⟨Z2771,Z6955,Z2771,Z2771⟩⟩,⟨⟨(R u107 Z556 107),Z3799,(R (R Z7684 u64 64) u88 88),(R u107 Z556 107)⟩,⟨Z1386,(R Z5304 u112 112),Z1386,Z1386⟩,⟨Z2155,(R Z6310 u92 92),Z2155,Z2155⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨Z968,(R Z4403 u112 112),Z7794,Z968⟩,⟨Z1581,Z5563,Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R Z6562 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),(R Z7253 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3301,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨Z1154,(R Z5129 u78 78),Z1154,Z1154⟩,⟨Z1858,(R Z5722 u93 93),Z1858,Z1858⟩,⟨Z2648,Z6833,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z356 8),Z3620,(R Z7629 u64 64),(R u8 Z356 8)⟩,⟨Z1311,(R Z5203 u112 112),Z1311,Z1311⟩,⟨Z2018,Z5970,Z2018,Z2018⟩,⟨Z2797,(R (R Z6972 u88 88) u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u109 Z659 109),Z3861,Z7723,(R u109 Z659 109)⟩,⟨Z1428,(R Z5352 u93 93),Z1428,Z1428⟩,⟨(R u43 Z2212 43),Z6358,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,(R Z7116 u88 88),Z2949,Z2949⟩⟩,⟨⟨Z993,(R Z4656 u112 112),Z993,Z993⟩,⟨Z1607,Z5597,Z1607,Z1607⟩,⟨(R u45 Z2338 45),Z6612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z7402,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3355,Z7544,(R u76 Z176 76)⟩,⟨Z1187,(R (R Z5145 u78 78) u93 93),Z1187,Z1187⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨Z2671,(R Z6883 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z372 8),Z3682,(R (R Z7649 u88 88) u92 92),(R u8 Z372 8)⟩,⟨Z1327,(R Z5247 u93 93),Z1327,Z1327⟩,⟨Z2051,(R Z6062 u92 92),Z2051,Z2051⟩,⟨Z2831,(R Z6993 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z776,Z3883,(R Z7746 u92 92),Z776⟩,⟨(R u22 Z1521 22),Z5391,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2237 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2984,Z7167,Z2984,Z2984⟩⟩,⟨⟨Z1009,(R Z5065 u78 78),Z1009,Z1009⟩,⟨(R u16 Z1637 16),Z5624,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3183,(R (R Z7424 u88 88) u92 92),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,(R Z7449 u92 92),(R u65 Z24 65)⟩,⟨(R u22 Z1097 22),(R Z5087 u78 78),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1754,(R Z5653 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3505,(R Z7587 u64 64),(R u8 Z262 8)⟩,⟨Z1210,(R Z5166 u78 78),Z1210,Z1210⟩,⟨Z1970,(R Z5810 u112 112),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6935,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3760,(R (R Z7672 u64 64) u88 88),(R u76 Z501 76)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨Z2078,Z6178,Z2078,Z2078⟩,⟨(R Z2861 u64 64),Z7023,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4188 u78 78),Z7778,(R (R Z930 u81 81) u86 86)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5537 u93 93) u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2301 45),Z6502,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7230 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,(R Z7485 u64 64),(R u65 Z63 65)⟩,⟨(R u22 Z1113 22),(R Z5117 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u107 Z1815 107),(R Z5700 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z6813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z342,Z3582,Z7608,Z342⟩,⟨Z1283,(R Z5182 u78 78),Z1283,Z1283⟩,⟨Z1991,(R Z5856 u112 112),Z1991,Z1991⟩,⟨Z2781,Z6960,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z606 76),Z3825,(R Z7689 u92 92),(R u76 Z606 76)⟩,⟨(R Z1408 u92 92),Z5309,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2178,Z6318,Z2178,Z2178⟩,⟨(R Z2889 u88 88),(R Z7094 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z972,Z4476,Z7813,Z972⟩,⟨Z1585,(R Z5572 u112 112),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),Z7263,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3311 u112 112),(R Z7512 u92 92),(R u65 Z126 65)⟩,⟨Z1160,(R (R Z5133 u78 78) u112 112),Z1160,Z1160⟩,⟨Z1867,(R (R Z5738 u93 93) u112 112),Z1867,Z1867⟩,⟨Z2659,(R (R Z6847 u64 64) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z360 8),Z3652,(R Z7635 u88 88),(R u8 Z360 8)⟩,⟨Z1315,(R Z5224 u93 93),Z1315,Z1315⟩,⟨Z2028,Z6008,Z2028,Z2028⟩,⟨Z2815,(R Z6976 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z685 16),Z3866,Z7728,(R u16 Z685 16)⟩,⟨(R Z1437 u12 12),Z5360,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u43 Z2222 43),Z6374,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,(R Z7134 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z997,(R Z4704 u112 112),Z997,Z997⟩,⟨Z1617,(R Z5602 u93 93),Z1617,Z1617⟩,⟨(R u109 Z2363 109),(R Z6626 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3134 109),(R Z7411 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z183,Z3417,(R Z7565 u64 64),Z183⟩,⟨Z1192,(R Z5149 u78 78),Z1192,Z1192⟩,⟨(R u45 Z1899 45),Z5776,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z414 1),Z3708,(R Z7653 u88 88),(R u1 Z414 1)⟩,⟨Z1338,Z5251,Z1338,Z1338⟩,⟨Z2055,Z6074,Z2055,Z2055⟩,⟨Z2835,(R Z6999 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z3954 u112 112),(R Z7755 u92 92),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1526,Z5404,Z1526,Z1526⟩,⟨(R u107 Z2241 107),(R Z6462 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2988,Z7191,Z2988,Z2988⟩⟩,⟨⟨Z1025,(R Z5069 u78 78),Z1025,Z1025⟩,⟨Z1655,Z5628,Z1655,Z1655⟩,⟨(R u113 Z2512 113),Z6714,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3188,(R Z7428 u88 88),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3211,Z7456,(R u65 Z30 65)⟩,⟨(R u22 Z1101 22),(R Z5105 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1773,Z5666,Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z6788,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3536,(R Z7595 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u22 Z1214 22),(R Z5170 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1979,(R Z5828 u112 112),Z1979,Z1979⟩,⟨Z2734,Z6940,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z3765,(R Z7676 u88 88),(R u43 Z531 43)⟩,⟨Z1365,(R Z5280 u112 112),Z1365,Z1365⟩,⟨(R (R Z2099 u72 72) u112 112),Z6218,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2866 u64 64),Z7031,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z4220,Z7784,(R (R Z934 u81 81) u86 86)⟩,⟨Z1572,Z5544,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6528,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),(R Z7236 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3262,Z7490,(R u65 Z67 65)⟩,⟨(R u22 Z1119 22),(R Z5121 u78 78),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u107 Z1828 107),(R (R Z5712 u93 93) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6820 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3593,(R Z7617 u64 64),(R Z347 u72 72)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5186 u78 78) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1995,Z5862,Z1995,Z1995⟩,⟨(R Z2785 u86 86),Z6964,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3829,(R (R Z7696 u64 64) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1414,Z5330,Z1414,Z1414⟩,⟨Z2200,Z6334,Z2200,Z2200⟩,⟨(R u49 Z2902 49),Z7100,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z984 u81 81),(R Z4569 u112 112),Z7837,(R Z984 u81 81)⟩,⟨Z1589,(R Z5580 u112 112),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z6586,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3089,Z7285,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z139,(R Z3316 u112 112),(R Z7526 u92 92),Z139⟩,⟨Z1165,(R Z5137 u78 78),Z1165,Z1165⟩,⟨Z1878,(R (R Z5746 u93 93) u112 112),Z1878,Z1878⟩,⟨Z2663,(R Z6855 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3658,(R Z7640 u88 88),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1319,(R Z5236 u93 93),Z1319,Z1319⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨Z2819,(R Z6980 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z750,Z3875,(R Z7733 u92 92),Z750⟩,⟨Z1487,(R Z5372 u93 93),Z1487,Z1487⟩,⟨(R u107 Z2227 107),(R Z6398 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2971,Z7139,Z2971,Z2971⟩⟩,⟨⟨Z1001,Z4732,Z1001,Z1001⟩,⟨(R Z1621 u93 93),Z5614,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6656,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),Z7415,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3454,(R Z7570 u88 88),(R u1 Z213 1)⟩,⟨(R Z1196 u88 88),(R Z5153 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1924 109),(R Z5781 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2679,Z6902,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z449 65),Z3715,(R Z7657 u88 88),(R u65 Z449 65)⟩,⟨Z1342,(R Z5258 u93 93),Z1342,Z1342⟩,⟨(R u8 Z2059 8),(R Z6098 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2839,Z7003,Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4140 u78 78),(R Z7761 u92 92),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u22 Z1530 22),(R Z5410 u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u43 Z2245 43),(R Z6472 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,Z7200,Z2992,Z2992⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5074 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5633 u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6721 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,(R Z7432 u88 88),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3236 u64 64),(R Z7460 u64 64),(R u1 Z38 1)⟩,⟨(R u22 Z1105 22),(R Z5109 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6794 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3566,Z7599,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u8 Z1218 8),(R Z5174 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1983,(R Z5838 u112 112),Z1983,Z1983⟩,⟨(R u22 Z2754 22),(R Z6945 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3774,(R Z7680 u88 88),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6302 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,Z7040,Z2871,Z2871⟩⟩,⟨⟨Z958,Z4372,(R Z7790 u64 64),Z958⟩,⟨Z1576,Z5550,Z1576,Z1576⟩,⟨(R u109 Z2316 109),(R Z6550 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),Z7244,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3294,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨Z1150,(R Z5125 u78 78),Z1150,Z1150⟩,⟨Z1849,(R Z5716 u93 93),Z1849,Z1849⟩,⟨Z2636,(R Z6824 u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z351 u72 72),Z3613,Z7624,(R Z351 u72 72)⟩,⟨Z1307,(R Z5190 u78 78),Z1307,Z1307⟩,⟨Z2008,(R Z5866 u112 112),Z2008,Z2008⟩,⟨Z2792,Z6968,Z2792,Z2792⟩⟩,⟨⟨(R u45 Z622 45),Z3848,Z7703,(R u45 Z622 45)⟩,⟨Z1420,Z5342,Z1420,Z1420⟩,⟨Z2204,Z6344,Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R Z7109 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z989,(R Z4632 u112 112),Z989,Z989⟩,⟨Z1603,Z5586,Z1603,Z1603⟩,⟨(R u45 Z2334 45),Z6594,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3101 u92 92),(R Z7292 u64 64),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3326,Z7534,(R u8 Z154 8)⟩,⟨Z1172,(R (R Z5141 u78 78) u93 93),Z1172,Z1172⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨Z2667,Z6870,Z2667,Z2667⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3672,(R (R Z7644 u88 88) u92 92),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1323,Z5243,Z1323,Z1323⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨Z2823,Z6988,Z2823,Z2823⟩⟩,⟨⟨(R Z772 u80 80),Z3879,(R Z7739 u92 92),(R Z772 u80 80)⟩,⟨Z1491,Z5379,Z1491,Z1491⟩,⟨(R u107 Z2232 107),Z6428,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,Z7143,Z2978,Z2978⟩⟩,⟨⟨Z1005,(R Z5061 u78 78),Z1005,Z1005⟩,⟨(R u16 Z1628 16),Z5619,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6664,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),Z7420,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3462,(R Z7574 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1202 22),(R Z5157 u78 78),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z1943,Z5789,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z6907 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z477,Z3722,(R Z7662 u88 88),Z477⟩,⟨Z1352,(R Z5262 u93 93),Z1352,Z1352⟩,⟨Z2063,(R Z6130 u92 92),Z2063,Z2063⟩,⟨Z2844,Z7007,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4156 u78 78),(R (R Z7768 u64 64) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u22 Z1534 22),(R Z5516 u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2270 107),(R Z6480 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2996,(R Z7217 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u22 Z1044 22),(R Z5078 u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5641,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3199,Z7438,Z3199,Z3199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37285 ok37285)
