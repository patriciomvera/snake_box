import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1098979471933243404) (lf 57349)) (node (lf 8412490009117514285188) (lf 123158389522528) (lf 9003056050843736145988) (lf 8412490009117514285188)) (node (lf 69823216672799) (lf 7600959365160463040542) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 13422788680) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3440987) (lf 7674647256766074994708) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 7600878292670588829712) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 819749694074175532) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 116009617113100) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 107212048400400) (lf 1044925282094219300) (lf 6420178585566483398790)) (node (lf 3959840787) (lf 6715371531134182948888) (lf 3959840787) (lf 3959840787)) (node (lf 61028331806735) (lf 954858786567913518) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 1098976173398679602) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 9002857882564526833714) (lf 84122774184073)) (node (lf 35737953558569) (lf 8265096191712208519192) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 112158239719482) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672658288700) (lf 801715509052981256) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1099008059235991564) (lf 1335443)) (node (lf 31338833174565) (lf 6346364587667236257808) (lf 31338833174565) (lf 31338833174565)) (node (lf 1144019320927797406) (lf 954849990474891294) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 794719) (lf 13691191372) (lf 794719) (lf 794719))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 9003074038853966594068) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 7600959372857044434988) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 950350790772703252) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 10200834072) (lf 7010609516003201613862) (lf 114908697059465)) (node (lf 7852154917) (lf 774702707113295896) (lf 7852154917) (lf 7852154917)) (node (lf 8781650092016033906830) (lf 100063880101942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679253) (lf 1098994320172548156) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671579283) (lf 105564055535674) (lf 8560136028093227171896) (lf 10671579283)) (node (lf 106115288719529) (lf 756691602709479454) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 17046683706) (lf 2023641) (lf 2023641)) (node (lf 1148553160883421374) (lf 8560172030501967134728) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 6936804512115580141582) (lf 13221568645)) (node (lf 128105521160359) (lf 711647909854298128) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 95668786282536) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1008922873085821012) (lf 843877) (lf 843877))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 6789203550022498926628) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 918813497142902800) (lf 16040452263) (lf 16040452263)) (node (lf 7181295691) (lf 954857687324721196) (lf 7181295691) (lf 7181295691)) (node (lf 128108407095464) (lf 950373881590972452) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5704425477) (lf 900809546275553310) (lf 8707664936990316838954) (lf 5704425477)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 9371864823832450269238) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986896951) (lf 1099008059235991635) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552459926) (lf 105564055994432) (lf 1044936277210497080) (lf 999903581552459926)) (node (lf 94905178124558541550600218) (lf 783713200473751582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 954868682172563520) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 1098959680723648524) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 6272631656766815633428) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 774698304637599760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 918826691014000680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 17046683772) (lf 1990819) (lf 1990819))) (node (node (lf 81605370723245044590043146) (lf 734170311808974864) (lf 9002839860469435924516) (lf 81605370723245044590043146)) (node (lf 11745435793) (lf 1143993478646005776) (lf 11745435793) (lf 11745435793)) (node (lf 100344827939109294114947084) (lf 864786790262194222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 950363986388828202) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268893331) (lf 819749701120606252) (lf 882798994043469866) (lf 10268893331)) (node (lf 105015642841255) (lf 9371810764144247308312) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 900825483422728250) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943288) (lf 666607520231620616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 303139) (lf 1008918479804039244) (lf 936852085176664124) (lf 303139)) (node (lf 35738356244511) (lf 864777994169171998) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 9371864833728054919240) (lf 1007709) (lf 1007709)) (node (lf 3244303) (lf 828755793682972684) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1044938474622779404) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 123158389555296) (lf 1071964472044535876) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 900806794946347038) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1144024264971616328) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370119) (lf 3408225) (lf 6936804515414115024916) (lf 110511187370119)) (node (lf 11611234469) (lf 819734305340571664) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 8264961094718503436332) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 116011093688332) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574514024582) (lf 774708756306296856) (lf 1098968477622763556) (lf 7600842271574514024582)) (node (lf 133053122240674) (lf 7822176175558769311768) (lf 133053122240674) (lf 133053122240674)) (node (lf 100949364644900102929432590) (lf 1008901982364893230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1076488969238724782) (lf 950362887816708152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119309428007049) (lf 1008901984982138926) (lf 855781794325708850) (lf 119309428007049)) (node (lf 66524279136297) (lf 9371900836136794882072) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 113257751363642) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 8560117987306438590472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3359031) (lf 6272631653468280750094) (lf 872488965)) (node (lf 57728185999399) (lf 7084234350616960499728) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806492703664705601592) (lf 1008893186003435550) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 1144026463994839116) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3309933) (lf 6936723459416915230756) (lf 1006739467)) (node (lf 61026049810447) (lf 9371810759746200797200) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 9371846803936382615596) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 1044951121959649300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 83570937061400) (lf 8707709970787567370278) (lf 1204243)) (node (lf 7852236857) (lf 783709906099617816) (lf 7852236857) (lf 7852236857)) (node (lf 44535523155985) (lf 864791192066850870) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 1062972120357503038) (lf 8389566549) (lf 8389566549))) (node (node (lf 12617728148) (lf 123158389325882) (lf 846777893605834808) (lf 12617728148)) (node (lf 105565532897448) (lf 92369580261406) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728663) (lf 7527172407557188288576) (lf 1728663) (lf 1728663)) (node (lf 70927023841345) (lf 9003074032256896827400) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3195205) (lf 7674692289463813898254) (lf 1105927)) (node (lf 15637749925) (lf 8264852992934283558928) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 819747499211669544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 139652204838996) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 7674647265562168016932) (lf 9887797121270128132100)) (node (lf 131403384971431) (lf 927820696397660176) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1008900882853265452) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 116009483632676) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 7231952432688632627242) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 1008889885857628184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 954863184614424630) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880247) (lf 129757338402924) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579601) (lf 1144019869408149568) (lf 8707718990081450033212) (lf 2080579601)) (node (lf 68723839311931) (lf 783713204634501150) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901705) (lf 1008911877701107776) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 828752495148040204) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293831) (lf 3375445) (lf 7674584206371291693076) (lf 22541129293831)) (node (lf 783720904639398026) (lf 774698308798349328) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6912811079) (lf 123156577386536) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 950349690455752712) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 774698303698001936) (lf 8560136017098110894116) (lf 113809185431691)) (node (lf 12953428113) (lf 6715326495137909162008) (lf 12953428113) (lf 12953428113)) (node (lf 130306155323589) (lf 1144009971319914542) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 1062965521945559082) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 1044928580629102634) (lf 10671546515)) (node (lf 105015642742935) (lf 8265042148516679974936) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 105561169854522) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 738665114269679624) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368227) (lf 13825761358) (lf 1044938476233752636) (lf 1368227)) (node (lf 69823350956087) (lf 10603675678) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 927851482454802504) (lf 1007643) (lf 1007643)) (node (lf 3227925) (lf 1044928579017981964) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 103362683437068) (lf 1597573)) (node (lf 127005875314855) (lf 1335420) (lf 1071971069114302544) (lf 127005875314855)) (node (lf 105015642808479) (lf 112160789856286) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 8265096220299510841420) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3514795) (lf 7010609506107596963860) (lf 92919001325701)) (node (lf 130304812884139) (lf 918813493921529872) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485877828) (lf 900814488306401324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 116012436029452) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 89620398686232) (lf 6936777503711955402790) (lf 44531361898509)) (node (lf 4094107699) (lf 6420241640352802766872) (lf 4094107699) (lf 4094107699)) (node (lf 131405666967751) (lf 139649654702126) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1062965522885083192) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 100066497347638) (lf 9003056040948131495986) (lf 7969822186296669536392)) (node (lf 8120705081) (lf 9371954879332323426328) (lf 8120705081) (lf 8120705081)) (node (lf 974931) (lf 116556554731578) (lf 974931) (lf 974931)) (node (lf 115457138711704186097745982) (lf 828737106817253384) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 7674584203072756809742) (lf 1409392645)) (node (lf 57727112224777) (lf 83572547584016) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559225) (lf 10604216350) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 954876378753957966) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3391859) (lf 6789167521225479897124) (lf 10403045515)) (node (lf 61027123585039) (lf 109960827043856) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 918828890037256236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1004393987374891044) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 89620399226904) (lf 882796795020214310) (lf 10403094675)) (node (lf 4093943829) (lf 7084369463003828371480) (lf 4093943829) (lf 4093943829)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654356) (lf 1098994320709419076) (lf 16443654356) (lf 16443654356))) (node (node (lf 120958896783508) (lf 13087244346) (lf 8707746009480191049784) (lf 120958896783508)) (node (lf 105565532782744) (lf 7527046288075924013086) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023623) (lf 900825486644019264) (lf 2023623) (lf 2023623)) (node (lf 70926889590881) (lf 765690004797243404) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 9002857862773317533710) (lf 2617368583)) (node (lf 12416524425) (lf 9371657637358869921808) (lf 12416524425) (lf 12416524425)) (node (lf 125907840344261) (lf 1008898681950650408) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 15033368672) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 3539325) (lf 9002812838871671652388) (lf 43432789811215)) (node (lf 105015105872015) (lf 123154966773776) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388921925) (lf 139649520484396) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 950362886608748582) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 107212987891742) (lf 828755798514925610) (lf 14295408773)) (node (lf 105015777091763) (lf 1143997876692008984) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 1008906380142968886) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144050111280365750) (lf 828737101985054728) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6509813777) (lf 927851487487967304) (lf 7674728343549600366652) (lf 6509813777)) (node (lf 8389140541) (lf 7084369466302363254814) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 139650862661696) (lf 14564368585) (lf 14564368585)) (node (lf 3326217) (lf 1044925280483049484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 6567806583544469602324) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 783705503892357136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15503794375) (lf 11275272232) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 846751502306869256) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 864780748316999696) (lf 846766898489557028) (lf 96217938927759)) (node (lf 95669055717520) (lf 7526983234382605828120) (lf 95669055717520) (lf 95669055717520)) (node (lf 1062963875027697860) (lf 900815591307804718) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307833036972) (lf 122606956052522) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12282159239) (lf 11544059948) (lf 1098971776157646890) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 9371846792941266337816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974708232082422267924) (lf 954873077803057210) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523833403) (lf 747672313524437000) (lf 8523833403) (lf 8523833403))) (node (node (lf 3020234789) (lf 14228414548) (lf 1071960073998024764) (lf 3020234789)) (node (lf 34638576148527) (lf 7379562407478526738462) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810635) (lf 116561655005256) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 1062947375842476044) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1098992666072973324) (lf 1597575)) (node (lf 8486285992611741450374) (lf 139648916504696) (lf 1099005861018108008) (lf 8486285992611741450374)) (node (lf 864796144030826654) (lf 113260301500446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843421) (lf 123158993305676) (lf 1843421) (lf 1843421))) (node (node (lf 110512261243017) (lf 3342691) (lf 855765301651292180) (lf 110512261243017)) (node (lf 130304812884133) (lf 79172890738704) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 94566053527596) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 14161018892) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 900827138058944536) (lf 7010591501604692099110) (lf 44531361882121)) (node (lf 4094058533) (lf 7527046284777389129752) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092566125297862) (lf 918834384642457654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 950367286131720252) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 1008913531129298998) (lf 1071954576439885874) (lf 3959676955)) (node (lf 35737953443865) (lf 83571206193176) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 123153624596538) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204310388927) (lf 8781496930589865377800) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 6789167509130851991566) (lf 4630683653)) (node (lf 128104447402149) (lf 6198817656675055681552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 1144001175227432990) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 13825441870) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624500363) (lf 3424633) (lf 8560054952304818077732) (lf 13624500363)) (node (lf 11745452175) (lf 7600977371862391160848) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769480) (lf 113261241024556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542568) (lf 950360687451242532) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1220629) (lf 878296495940796446) (lf 1098969577134391334) (lf 1220629)) (node (lf 11363716799950966112292) (lf 8264961083723387158552) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12396576851988690042896) (lf 8265060179407863906358) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 1062972121565462608) (lf 2023543) (lf 2023543))) (node (node (lf 4228112399) (lf 1008911880586788928) (lf 936849886153408568) (lf 4228112399)) (node (lf 34638576115755) (lf 774706005379743774) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 918839885153534016) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 738671705165299724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 936826796409225230) (lf 11208302727)) (node (lf 32438747504683) (lf 7600815242275805528080) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747289221) (lf 864783495485456424) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1144037459111116896) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3441023) (lf 7674674287159932289060) (lf 43433863667727)) (node (lf 11745468585) (lf 9664659472) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162573) (lf 819750793585803310) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 116009617850406) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 92369915953192) (lf 8707709972986590625834) (lf 3691192343)) (node (lf 105015777091735) (lf 8265006119719660945432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 12214829110) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528306077753) (lf 6936615357632695353352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6510092313) (lf 1144024267454660680) (lf 882808889648119868) (lf 6510092313)) (node (lf 12886450348) (lf 100066161770526) (lf 12886450348) (lf 12886450348)) (node (lf 14564270233) (lf 7600977402648716738632) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 828753594659684364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 765693309103718420) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 819734300911386640) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 1144006672785539112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 116007604584456) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 8707800041680603316260) (lf 113810124955787)) (node (lf 1466419) (lf 711652312061558808) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 918829989817319470) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1044951123972915250) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3825410069) (lf 94568939749420) (lf 9002839868166017318962) (lf 3825410069)) (node (lf 4362543159) (lf 918817895189413912) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 1144024264971190330) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 6789203534629336137736) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 125905692598437) (lf 116561319788628) (lf 1044939575745380414) (lf 125905692598437)) (node (lf 69823216705583) (lf 105563719991326) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 1008916275747618888) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 855785088431357964) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 101163660148748) (lf 90117)) (node (lf 1026913085091496068) (lf 123153624596515) (lf 1044942874280263748) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 7822320294045380313118) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 139651399532616) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432583) (lf 3490139) (lf 8707664924895688933396) (lf 84122371432583)) (node (lf 59927477723173) (lf 8264961079325340647440) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 7379517379178834346028) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 116009885581324) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842263877932630150) (lf 1144021517400522768) (lf 9003074047650059616292) (lf 7600842263877932630150)) (node (lf 7718002739) (lf 7084306412609045069848) (lf 7718002739) (lf 7718002739)) (node (lf 61028197556239) (lf 954858786836348974) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1099000916571226162) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 101715094446217) (lf 95668450836526) (lf 846774595070951474) (lf 101715094446217)) (node (lf 35737953558553) (lf 116558433779736) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 112158508154938) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672121417788) (lf 6936804508817045258248) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3424565) (lf 129750962896908) (lf 1597587)) (node (lf 22542605918217) (lf 6420151563962208682000) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 954849990743326750) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 13691224140) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399558) (lf 3342697) (lf 1062930884510711828) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 8265042159511796252716) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 950352989795991572) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940559) (lf 10939990040) (lf 7231970444888118886438) (lf 14026940559)) (node (lf 7852154901) (lf 9371720692151699734552) (lf 7852154901) (lf 7852154901)) (node (lf 1712209) (lf 1144014369366425654) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 103362683625532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579275) (lf 112163272884282) (lf 8707709980683172020280) (lf 10671579275)) (node (lf 106115288719513) (lf 7084306415907579953182) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 8322482234) (lf 1777815) (lf 1777815)) (node (lf 9408965512754617893054) (lf 882780302345797640) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8560117990604973473806) (lf 11074183301)) (node (lf 128104447402121) (lf 7084261372214724771856) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042054213) (lf 7084369471799921393704) (lf 55531042054213) (lf 55531042054213)) (node (lf 876647) (lf 9371954912317672259668) (lf 876647) (lf 876647))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 6936777502612443775012) (lf 9887797105876965343236)) (node (lf 12819226767) (lf 9371864802941729341456) (lf 12819226767) (lf 12819226767)) (node (lf 5302214667) (lf 9371900847131911159852) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 1044957720103157796) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981044251920580612) (lf 900827138461597726) (lf 9002812842170206535722) (lf 10182981044251920580612)) (node (lf 34638441930803) (lf 900803493190123544) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 113261912113206) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523800631) (lf 1099008065611399276) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552459918) (lf 107215269593152) (lf 9003074058645175894072) (lf 999903581552459918)) (node (lf 94905178124557991190806554) (lf 7084333437505344225310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 954868682440998976) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 81372450553868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 6567779561946705330196) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 7379472327789397770256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 139646433460344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81605370723245044590043142) (lf 878285499884830736) (lf 828752499980042276) (lf 81605370723245044590043142)) (node (lf 12953444497) (lf 1143993478646038544) (lf 12953444497) (lf 12953444497)) (node (lf 100344827939109294114897932) (lf 954858784151781422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 950367284923760682) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671562903) (lf 878301994438541356) (lf 9002947950159027896362) (lf 10671562903)) (node (lf 105015642841239) (lf 7527172385566955733016) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 918839882200645690) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950812216) (lf 6567779555349635563528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 319523) (lf 13691805772) (lf 8707908141265799938108) (lf 319523)) (node (lf 69823350956091) (lf 900806791725006878) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 7822347338732888768584) (lf 761883) (lf 761883)) (node (lf 3293455) (lf 846770192460890124) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1062952873400696844) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1144037461594194016) (lf 1098986069808808004) (lf 88859811120682653817520134)) (node (lf 106115691307167) (lf 900806795214782494) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321741) (lf 113263388508236) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111943) (lf 3440993) (lf 8707691946493453205524) (lf 110512261111943)) (node (lf 12684992683) (lf 9371765723749927010320) (lf 12684992683) (lf 12684992683)) (node (lf 48933166948361) (lf 100067101294636) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 116011227922444) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 878296495538143256) (lf 6789167522324991524902) (lf 1187857)) (node (lf 1089971177395601554) (lf 8264898033328603856920) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644899552838074382) (lf 9371954891426951331886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696787118) (lf 950367285863284792) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 828746454143238280) (lf 13087653934) (lf 9002893911361545863218) (lf 828746454143238280)) (node (lf 66524279136281) (lf 123155503644696) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 1008922871206674490) (lf 974937) (lf 974937)) (node (lf 70927023726655) (lf 8707691939896383438856) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 6567779558648170446862) (lf 1409359877)) (node (lf 57727112241161) (lf 7379382255796850196496) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421881) (lf 1008893186271871006) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827023) (lf 1144026463994871884) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 3342701) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 34637770711055) (lf 7527172381168909221904) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668971721) (lf 7600977387255553949740) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 1062965520469164052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422724115) (lf 89620399194136) (lf 8781496947082539794470) (lf 3422724115)) (node (lf 3825508373) (lf 783709906368053272) (lf 3825508373) (lf 3825508373)) (node (lf 53331750412361) (lf 7527172402059630149686) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 950373883738456132) (lf 7852564565) (lf 7852564565))) (node (node (lf 14765211796) (lf 1335354) (lf 8707718987882426777656) (lf 14765211796)) (node (lf 105565532897432) (lf 6715389548831227346974) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827015) (lf 7600959383852160712768) (lf 1827015) (lf 1827015)) (node (lf 70927023808609) (lf 1062924287440945160) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8560136005003482988558) (lf 1006706695)) (node (lf 101716168319113) (lf 86871082516496) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 900812289283145768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 116556555026516) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 8560090981101837107236) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 116557896908816) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 9371954890327439704108) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 122606553399332) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 10940039198) (lf 8560118005998136262698) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 10201022488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556881) (lf 954863184882860086) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 134154579607668) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362330137) (lf 918844286085726280) (lf 8781505966376422457404) (lf 4362330137)) (node (lf 4094124077) (lf 783713204902936606) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 1008911877969543232) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 846766893925957644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209159) (lf 3391829) (lf 8707601874500905631764) (lf 40133852209159)) (node (lf 1053937981860438178) (lf 774698309066784784) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4899528711) (lf 1008898683561574440) (lf 4899528711) (lf 4899528711)) (node (lf 7047258181) (lf 950352988990685192) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 774698305241579536) (lf 8707709969688055742500) (lf 87420906365063)) (node (lf 12953395345) (lf 711652307900809240) (lf 12953395345) (lf 12953395345)) (node (lf 130306960662733) (lf 8265006131814288850990) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 1071972721200316458) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 9003074050948594499626) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 109961363914776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1144019866924613690) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 6789149491433807593480) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 13826023502) (lf 8781713131959281877052) (lf 1400995)) (node (lf 35738356146207) (lf 86869472133150) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 927851482723237960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375385) (lf 1062942977795899404) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1062953972912341004) (lf 1138823)) (node (lf 127005875298439) (lf 1597564) (lf 1098992666878574672) (lf 127005875298439)) (node (lf 140200551833775) (lf 918821193455861790) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369933) (lf 116561923440716) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001391241) (lf 3162467) (lf 8707709960891962720276) (lf 92919001391241)) (node (lf 12684992677) (lf 954842291477364752) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485877768) (lf 918828887084318764) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 122609505796108) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973577) (lf 864780748853870616) (lf 9002812839971183280166) (lf 1140973577)) (node (lf 3825623077) (lf 6715389545532692463640) (lf 3825623077) (lf 3825623077)) (node (lf 131405666967695) (lf 95665834098734) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 1098994319904112696) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 864791194952532022) (lf 9003074055346641010738) (lf 972878684850667656)) (node (lf 3825541145) (lf 10201530392) (lf 3825541145) (lf 3825541145)) (node (lf 974919) (lf 1144030862041055290) (lf 974919) (lf 974919)) (node (lf 115457138711701987074490430) (lf 7231970428395444469768) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 738668412804562958) (lf 2483134469)) (node (lf 57728185999369) (lf 684626316250775568) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624304824) (lf 139648580960286) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657838161) (lf 954876379022393422) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476787339) (lf 3252619) (lf 6936741473815424745508) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 900799098364952592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 918828890305691692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757367775272) (lf 950352990869733412) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 107212585271320) (lf 936839990548758566) (lf 12013707411)) (node (lf 7852236837) (lf 7379517368183718068248) (lf 7852236837) (lf 7852236837)) (node (lf 44535388905489) (lf 109963377180726) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615636) (lf 116011631116356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14765490324) (lf 139648916504634) (lf 9002893914660080746552) (lf 14765490324)) (node (lf 34638710399027) (lf 7600833264370896437278) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 9371846814931498893376) (lf 1630359) (lf 1630359)) (node (lf 70926889590849) (lf 846754799297871884) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 846754803861651470) (lf 4764852231)) (node (lf 15637881001) (lf 6420223621556246741008) (lf 15637881001) (lf 15637881001)) (node (lf 125908377215173) (lf 11274764328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 15033401440) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3359103) (lf 801730902215770148) (lf 43433863553039)) (node (lf 131404458746023) (lf 1008885489422041104) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 94566322470956) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 950367284655325222) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 89620801880094) (lf 7010609518202224869418) (lf 954846693886673028)) (node (lf 101717107957927) (lf 7379562404179991855128) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 1008906380411404342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926621139049) (lf 846751500762972168) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 6510092319) (lf 1008916278633300040) (lf 8560172059089269456956) (lf 6510092319)) (node (lf 68723839311917) (lf 7379517371482252951582) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 105561438748736) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 1062939679260966924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 6789167512429386874900) (lf 40134926016521)) (node (lf 1417261) (lf 95667175669776) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 11275305000) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 950367282642059272) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 878307490117713936) (lf 8707718976887310499876) (lf 113810124972175)) (node (lf 105564794618000) (lf 7822131139562495524888) (lf 105564794618000) (lf 105564794618000)) (node (lf 1062970472298815690) (lf 7600977388355065577518) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 950360688390766642) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 13087637548) (lf 6936804531906789441586) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 8265060162915189489688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 1008916274136809530) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114816755) (lf 6789167505832317108232) (lf 17114816755) (lf 17114816755))) (node (node (lf 2751766533) (lf 14228676692) (lf 1098981671762296892) (lf 2751766533)) (node (lf 34638576148511) (lf 7527136360068471586846) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 954873080487510088) (lf 2056413) (lf 2056413)) (node (lf 3522841) (lf 1098976173398310924) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 114357799878668) (lf 1204363)) (node (lf 8486322021408760414342) (lf 139648916504700) (lf 1071986462277091436) (lf 8486322021408760414342)) (node (lf 1144019871287656622) (lf 927828392710619166) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832804045) (lf 1008918474770874444) (lf 14832804045) (lf 14832804045))) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 9002947938064399990804) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 79173159174160) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035271) (lf 1144008871808286764) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 14966325260) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 918841536568459288) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 4094058517) (lf 7600833261072361553944) (lf 4094058517) (lf 4094058517)) (node (lf 8191291231262545068174) (lf 954863182198292534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 1044951124644003900) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 12215148598) (lf 1098976174204158002) (lf 1302683)) (node (lf 66524816023593) (lf 1143997876692516888) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 1144037459110920250) (lf 1777875) (lf 1777875)) (node (lf 1148555360443678942) (lf 9002857859474782650376) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 6936741461720796839950) (lf 4630814725)) (node (lf 12416524455) (lf 6346391609265000529936) (lf 12416524455) (lf 12416524455)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 139651802185806) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 909820593553129611) (lf 3449251) (lf 8707628904894762926116) (lf 909820593553129611)) (node (lf 16040452267) (lf 8265060158517142978576) (lf 16040452267) (lf 16040452267)) (node (lf 8560262142083443753096) (lf 9371873825534146887724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 1004403882979688484) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46730922074131) (lf 89620801339422) (lf 6789203553321033809962) (lf 46730922074131)) (node (lf 11363716799950966112276) (lf 100065759117336) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 114912858317001) (lf 112162400469046) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 1071972723750453328) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664369572064459407374) (lf 1008913531800387648) (lf 8707908139066776682552) (lf 86441664369572064459407374)) (node (lf 94902964506261946789871642) (lf 774706005648179230) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 9371864829330008408128) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 801722100888010764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 9003056021156922195982) (lf 13355786375)) (node (lf 25841543503883) (lf 8264898028930557345808) (lf 25841543503883) (lf 25841543503883)) (node (lf 8412670172896167502018) (lf 7527172394363048755240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1144037459111149664) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 8560118002699601379364) (lf 81604190059559036492267526)) (node (lf 12953444525) (lf 9664692240) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 7084369475098456277038) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 950357389318963242) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691175955) (lf 1008898686447255592) (lf 8781496949281563050026) (lf 3691175955)) (node (lf 135802505339063) (lf 105563317338136) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 139650191573046) (lf 696403) (lf 696403)) (node (lf 70926621024313) (lf 6272559592575707807752) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6510092305) (lf 927853686511222860) (lf 8560226102284798001212) (lf 6510092305)) (node (lf 1564735) (lf 819742001653530654) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 8265060189303468556360) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326221) (lf 846767993437601804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 6789203541226405904404) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 7084369458605781860368) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 1144006672785571880) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 122604674351112) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 9663963152) (lf 9002947946860493013028) (lf 96217938911367)) (node (lf 3959873587) (lf 711652312329994264) (lf 3959873587) (lf 3959873587)) (node (lf 44535523139655) (lf 113261375242286) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503584176538450182190) (lf 1062965522482430002) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 31337759285257) (lf 107213927448620) (lf 828760196561436722) (lf 31337759285257)) (node (lf 3825655849) (lf 9371864807339775852568) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 954875276826345530) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329366077) (lf 7010564463514253410312) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125905424130181) (lf 15033720928) (lf 9003074061943710777406) (lf 125905424130181)) (node (lf 69823216705567) (lf 864777997927317534) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1008916276016054344) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 882806686598234124) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 882808885621522444) (lf 90119)) (node (lf 1026915284114751620) (lf 123156242071648) (lf 9003074065242245660740) (lf 1026915284114751620)) (node (lf 106115691372719) (lf 8265042151815214858270) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956932425629850) (lf 109959485259848) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 3318163) (lf 9002812830075578630164) (lf 110510650499207)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 7527091331768779194412) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 116010422517772) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574581174410) (lf 734173610880778264) (lf 1062939680603734052) (lf 7600842271574581174410)) (node (lf 133602945163411) (lf 7379454317788934766616) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465414) (lf 123156980039726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 116010423156786) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 119307280490633) (lf 95662008385582) (lf 8707718984583891894322) (lf 119307280490633)) (node (lf 66524816023607) (lf 954846691940007960) (lf 66524816023607) (lf 66524816023607)) (node (lf 729171) (lf 1144026463994478650) (lf 729171) (lf 729171)) (node (lf 114852565098911132447113276) (lf 7010591485112017682440) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 130850474541068) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 6715299469142098378768) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575929) (lf 9371900839435329765406) (lf 4362575929) (lf 4362575929)) (node (lf 1040479) (lf 139651667968076) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399556) (lf 3178861) (lf 1098959681529741332) (lf 7379454317793767399556)) (node (lf 34637770743823) (lf 864770301345923088) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455598217) (lf 109962706092076) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 950360686377500692) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940553) (lf 10201096216) (lf 7674692302657953431590) (lf 14026940553)) (node (lf 4094107685) (lf 6715398552731947221016) (lf 4094107685) (lf 4094107685)) (node (lf 44535523156041) (lf 7822284278442500816950) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389599349) (lf 116011094245436) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684845205) (lf 116561319460922) (lf 8781496956978144444472) (lf 12684845205)) (node (lf 101717107875993) (lf 7379454321087469649950) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728711) (lf 139646433427514) (lf 1728711) (lf 1728711)) (node (lf 70927023841401) (lf 936823497874341896) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 828740405352136718) (lf 13221666949)) (node (lf 12416524453) (lf 7379409277394614468624) (lf 12416524453) (lf 12416524453)) (node (lf 46734143692805) (lf 7527091329569755938856) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 14228062292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7010564478907416199204) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 113259361976336) (lf 16040583343) (lf 16040583343)) (node (lf 13893214411) (lf 123156845821996) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 1098994318561935396) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268876947) (lf 918841536971112478) (lf 801734200750653482) (lf 10268876947)) (node (lf 31339772796967) (lf 918817891968040984) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 8265096208204882935862) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986798647) (lf 1099008059235991647) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581552427150) (lf 105564056027200) (lf 1062950675720011832) (lf 999903581552427150)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 9371900858127027437632) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 765702099425329164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 6789140490831622602772) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 7527046280379342618640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 116007603634184) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 734173610343907344) (lf 7010609514903689986084) (lf 87420906365067)) (node (lf 12953428137) (lf 6198817661073102192664) (lf 12953428137) (lf 12953428137)) (node (lf 114912724082885) (lf 1008901980485533742) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 950373881993625642) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 94568939208748) (lf 936842189572014122) (lf 10268893319)) (node (lf 135802505322675) (lf 7600959361861928157208) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728659) (lf 954868679756480570) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 6936714436824497684488) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 352291) (lf 1144026466477916236) (lf 8781695117560772362300) (lf 352291)) (node (lf 35738356211759) (lf 954849988058759198) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007699) (lf 8265069196502723313736) (lf 1007699) (lf 1007699)) (node (lf 3326223) (lf 855777391849848844) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1071960072789655564) (lf 1204357)) (node (lf 100617059377319) (lf 1335416) (lf 1044949471350030416) (lf 100617059377319)) (node (lf 140200686117039) (lf 9371846796239801221150) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389402717) (lf 927853681746493516) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432581) (lf 3473761) (lf 9002839851673342902292) (lf 84122371432581)) (node (lf 15906218155) (lf 864770297587777552) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 819749698234925100) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 122608297689100) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 783709901133471768) (lf 6936741474914936373286) (lf 9346855575561)) (node (lf 133052920774802) (lf 92369177608216) (lf 133052920774802) (lf 133052920774802)) (node (lf 131405666967755) (lf 11677925422) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712428351662) (lf 1044951124375568440) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 972861642219094152) (lf 95668451344430) (lf 882803392089980978) (lf 972861642219094152)) (node (lf 4362543145) (lf 1008889887468552216) (lf 4362543145) (lf 4362543145)) (node (lf 729111) (lf 14227767354) (lf 729111) (lf 729111)) (node (lf 115457138711704186634747998) (lf 8781478916191355863048) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 6789140487533087719438) (lf 2483101701)) (node (lf 31338833158153) (lf 7526956208386795044880) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575613) (lf 9371954882630858309662) (lf 12953575613) (lf 12953575613)) (node (lf 2089183) (lf 8265096221399022469198) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3342703) (lf 747687706687225892) (lf 2885804043)) (node (lf 61027123585063) (lf 7600959357463881646096) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013001) (lf 8265060173910305767468) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004648) (lf 1098959680724262932) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 82814444134824463330082835) (lf 83570937323544) (lf 846767998001184806) (lf 82814444134824463330082835)) (node (lf 7852204069) (lf 9371729699350954491928) (lf 7852204069) (lf 7852204069)) (node (lf 44535523123217) (lf 7600959378354602573878) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706416615636) (lf 1044951125180874820) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 1597498) (lf 855785092860592184) (lf 120958896783508)) (node (lf 101717040758936) (lf 774706001218994206) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023647) (lf 8265042170506912530496) (lf 2023647) (lf 2023647)) (node (lf 70927023808577) (lf 1098953084459974664) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8707709957593427836942) (lf 2617319431)) (node (lf 128105521160357) (lf 711647914015047696) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 918826688061063208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1144030862041350228) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3441021) (lf 8707664933691781955620) (lf 1171471)) (node (lf 131404458746027) (lf 954842293893496848) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634004080183119200394) (lf 11543707692) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 950352991003951142) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 13087522846) (lf 8707691958588081111082) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 83570937249816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 9371900852629469298742) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 134155384914036) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509813785) (lf 918844288233209928) (lf 9002866895261339729980) (lf 6509813785)) (node (lf 8389107771) (lf 9371729702649489375262) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 12885884992) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 855774093314916364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 9002749779680795328532) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 9371720687753653223440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 1008898683830009896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 950357387037261832) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387271) (lf 819744752043212816) (lf 8781496945983028166692) (lf 96216999387271)) (node (lf 864786797510852752) (lf 7084261376612771282968) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 8707854109071898132676) (lf 105564793733166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233580) (lf 1098994318964588586) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 1062942979138617386) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 900803496411463704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 918844280247222330) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 6936723444023752441864) (lf 8523849851) (lf 8523849851))) (node (node (lf 1466531) (lf 113257751363619) (lf 9003074060844199149628) (lf 1466531)) (node (lf 69823350956079) (lf 86869740568606) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827037) (lf 9371873840927309676616) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 93467078639628) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 107760730013708) (lf 1204359)) (node (lf 6715398561535624495238) (lf 10939760760) (lf 9003074085033454960744) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 918821193724297246) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 954875279242330188) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187435657) (lf 3228003) (lf 9002857866071852417044) (lf 110511187435657)) (node (lf 15906218149) (lf 1008885487811117072) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 1008900880973905964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 129756532932620) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 878307490654584856) (lf 801732001727397926) (lf 44531361898505)) (node (lf 3825623061) (lf 774702702684110872) (lf 3825623061) (lf 3825623061)) (node (lf 113813078204559) (lf 864791188308705334) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 122607895576632) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 954870335600754742) (lf 1062947377185128498) (lf 972878684850651272)) (node (lf 8120639529) (lf 10201563160) (lf 8120639529) (lf 8120639529)) (node (lf 581655) (lf 15033172026) (lf 581655) (lf 581655)) (node (lf 115457101795695841518534718) (lf 8560136001704948105224) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 6936723447322287325198) (lf 4630618117)) (node (lf 11342766245) (lf 684626316519211024) (lf 11342766245) (lf 11342766245)) (node (lf 565315) (lf 86869741076510) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 123159127523406) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13624270987) (lf 3375481) (lf 7010528450110397169700) (lf 13624270987)) (node (lf 11745452199) (lf 900799098633388048) (lf 11745452199) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757233557544) (lf 950357388916310052) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12013723795) (lf 1144003925751349272) (lf 1044926381605847078) (lf 12013723795)) (node (lf 7852236821) (lf 7527091320773662916632) (lf 7852236821) (lf 7852236821)) (node (lf 53331750395921) (lf 900819989354315830) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 1044951125986181200) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302559) (lf 954868685058244672) (lf 882806690624864312) (lf 1302559)) (node (lf 34638710399019) (lf 8264916051025648255006) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 8265060184905422045248) (lf 2023575) (lf 2023575)) (node (lf 70926889394241) (lf 936826793187459084) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 882783600880680974) (lf 9597689991)) (node (lf 15637749897) (lf 756683906128085008) (lf 15637749897) (lf 15637749897)) (node (lf 117111478853765) (lf 8265006128515753967656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 139653010145376) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3383707) (lf 6936804524210208047140) (lf 25840603750411)) (node (lf 131403384938639) (lf 1008885489690476560) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1144008871808794668) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 950373881725190182) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 107212987924510) (lf 7674692304856976687146) (lf 1237015)) (node (lf 101717107957911) (lf 7527136356769936703512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322190992) (lf 9371954895824997842998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 70926621122665) (lf 74775380721672) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 4362280977) (lf 13423370312) (lf 8707746011679214305340) (lf 4362280977)) (node (lf 8389107757) (lf 7822239229252087496734) (lf 8389107757) (lf 8389107757)) (node (lf 15101272265) (lf 1144019866925072448) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 1098968476816801804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 6936741465019331723284) (lf 40134926082057)) (node (lf 33538124898341) (lf 783705508053106704) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 139649252048936) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 950373879711924232) (lf 7852564517) (lf 7852564517))) (node (node (lf 113811198713999) (lf 900827137522073616) (lf 855774097744314404) (lf 113811198713999)) (node (lf 105564794585232) (lf 8264852997332330070040) (lf 105564794585232) (lf 105564794585232)) (node (lf 1062970472097464516) (lf 8265060175009817395246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307430383788) (lf 950362887414054962) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1253401) (lf 94568939716652) (lf 8560118010396182773810) (lf 1253401)) (node (lf 9076653868811560468630) (lf 112160387203096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 13422362682) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816747) (lf 6936741458422261956616) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 116559172272212) (lf 9002947961154144174142) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 7822284265248361283614) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 9371900862525073948744) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 97865125216268) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 1062977062656868364) (lf 1335435)) (node (lf 8486322024707295297670) (lf 5829855753602429288464) (lf 1099008060041363564) (lf 8486322024707295297670)) (node (lf 1144019871287656606) (lf 8265096195010743402526) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810645) (lf 1008918475039309900) (lf 1810645) (lf 1810645))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 936830094944108564) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1143993478645497872) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 105564659515436) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 950352989393338382) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 954870333587488792) (lf 8707691956389057855526) (lf 5435957257)) (node (lf 7852236851) (lf 94568200896536) (lf 7852236851) (lf 7852236851)) (node (lf 8781650092566125297806) (lf 1008906378532044854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1062965523153518652) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 13087719478) (lf 7231970454783723536440) (lf 1269907)) (node (lf 66524816023577) (lf 1143997876692549656) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 983098) (lf 1827033) (lf 1827033)) (node (lf 1148555360443547838) (lf 846751505326768136) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 765690010568835086) (lf 10000343173)) (node (lf 11342766217) (lf 6420178585559972954128) (lf 11342766217) (lf 11342766217)) (node (lf 1663171) (lf 7084333443002902364200) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 123159530176596) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42332338626571) (lf 3473785) (lf 9002776810074652622884) (lf 42332338626571)) (node (lf 12819226791) (lf 112159850332176) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1004407181514620964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704425491) (lf 864780749256523806) (lf 6936777505910978658346) (lf 5704425491)) (node (lf 11363716797751540088852) (lf 819738703118647320) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123709085573325) (lf 918834387595395126) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 116012436422736) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014032031887) (lf 12886237248) (lf 8781695115361749106744) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 9371720695450234617886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 113262583201856) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 828743699054886924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 1062927585975828494) (lf 11208351879)) (node (lf 58827026571307) (lf 92368640737296) (lf 58827026571307) (lf 58827026571307)) (node (lf 7822338331541218279556) (lf 109962437656616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1015928) (lf 1925283) (lf 1925283))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 8707691955289546227748) (lf 81605370651179753903570950)) (node (lf 11745468561) (lf 139647641436176) (lf 11745468561) (lf 11745468561)) (node (lf 100344827939109294114947140) (lf 100067235512366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 950360687853895722) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 13087604776) (lf 846770197024440362) (lf 3691241495)) (node (lf 101717107859607) (lf 864774699392434200) (lf 101717107859607) (lf 101717107859607)) (node (lf 942163) (lf 100063880609846) (lf 942163) (lf 942163)) (node (lf 70926620893241) (lf 6936642379230459625480) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 1297071879068254224) (lf 954875284275494988) (lf 8707800054874742849596) (lf 1297071879068254224)) (node (lf 35738356244535) (lf 819742001921966110) (lf 35738356244535) (lf 35738356244535)) (node (lf 778333) (lf 112163608428616) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 91268055351308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 6936777493816350752788) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 7379517363785671557136) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120453701) (lf 6715398563727063498796) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 116008409006092) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 9664225296) (lf 936838891037130788) (lf 113810124955783)) (node (lf 3691405331) (lf 9371657641756916432920) (lf 3691405331) (lf 3691405331)) (node (lf 44535523139599) (lf 927837188803641390) (lf 44535523139599) (lf 44535523139599)) (node (lf 13503516619794991923246) (lf 1098976173398581298) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3825410057) (lf 1144008874291871788) (lf 7010609522600271380530) (lf 3825410057)) (node (lf 3825655833) (lf 113259898847256) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 1008918473160097850) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852675792889672658419804) (lf 8707664918298619166728) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 774711505958748292) (lf 15033983072) (lf 1098982771273924670) (lf 774711505958748292)) (node (lf 34638307647519) (lf 864777998195752990) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 9371954905720602493000) (lf 1728667) (lf 1728667)) (node (lf 3244321) (lf 1044936275599491084) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 936852081955274764) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 123153624596547) (lf 1062957272789778500) (lf 30239724216359)) (node (lf 106115691372703) (lf 109961766567966) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 1144024264971583560) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325703) (lf 3375457) (lf 801722106122747924) (lf 92919001325703)) (node (lf 59927477723149) (lf 819734305072136208) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874309) (lf 7600878308063751618604) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 116010825220108) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574581174406) (lf 878288798956634136) (lf 1071946879858491428) (lf 7600842271574581174406)) (node (lf 100067571941522) (lf 7527028270378879615000) (lf 100067571941522) (lf 100067571941522)) (node (lf 100948774286038799349235726) (lf 1008901982096457774) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 122607492923442) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119309428007061) (lf 864786796906020910) (lf 9002866889763781591090) (lf 119309428007061)) (node (lf 31339772715033) (lf 954846692208443416) (lf 31339772715033) (lf 31339772715033)) (node (lf 778329) (lf 13825065018) (lf 778329) (lf 778329)) (node (lf 114852675792886373586534460) (lf 7231952413996934955016) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 3522869) (lf 134149009473548) (lf 1089541)) (node (lf 31338833174537) (lf 684626312090026000) (lf 31338833174537) (lf 31338833174537)) (node (lf 8657575997) (lf 123155906297886) (lf 8657575997) (lf 8657575997)) (node (lf 778271) (lf 112158508515404) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3244397) (lf 6567788577942053109796) (lf 1138699)) (node (lf 61027123585067) (lf 864770301614358544) (lf 61027123585067) (lf 61027123585067)) (node (lf 119310502109321) (lf 900814491527741484) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 950367283447365652) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237384) (lf 13087473688) (lf 8560136018197622521894) (lf 114358941237384)) (node (lf 4094107669) (lf 95667712540696) (lf 4094107669) (lf 4094107669)) (node (lf 53331750412365) (lf 105565330604086) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 122608164012092) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607381) (lf 123156241842234) (lf 9002857885863061717048) (lf 14832607381)) (node (lf 106115288604825) (lf 8264898036627138740254) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023635) (lf 139646433460282) (lf 2023635) (lf 2023635)) (node (lf 70927023841377) (lf 1044909888931430408) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 7010609502809062080526) (lf 13221798021)) (node (lf 11342749833) (lf 7526983229984559317008) (lf 11342749833) (lf 11342749833)) (node (lf 97926090784102505085681668) (lf 8264961092519480180776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 14228095060) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483274) (lf 3375485) (lf 7231925407792333471780) (lf 9887797121270329483274)) (node (lf 16040452239) (lf 927820696129224720) (lf 16040452239) (lf 16040452239)) (node (lf 15772262603) (lf 1008900882584829996) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 1099000915631702052) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235091) (lf 1008895937332641822) (lf 6936804527508742930474) (lf 117108257235091)) (node (lf 34638307680295) (lf 954846689523875864) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 116560447045686) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 129756533096556) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 107215269625920) (lf 1098979472739041336) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 95668115193886) (lf 4362575931) (lf 4362575931)) (node (lf 6510288921) (lf 123158187999296) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 801730896981164044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3211601) (lf 6936714443421567451156) (lf 1122313)) (node (lf 129204361715851) (lf 94567664025616) (lf 129204361715851) (lf 129204361715851)) (node (lf 5302198343) (lf 954855488033030184) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 950340894362599432) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 7674692301558441803812) (lf 96216999387275)) (node (lf 11611218065) (lf 6346391613663047041048) (lf 11611218065) (lf 11611218065)) (node (lf 121510062301381) (lf 11677417518) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 1044951123436044330) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282175639) (lf 107213926907948) (lf 8707908131370195288106) (lf 12282175639)) (node (lf 100617327796375) (lf 7822320290746845429784) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 12885426234) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 8560027915313891016712) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 9003056046445689634876) (lf 1351843)) (node (lf 35738356211743) (lf 1008893184392511518) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 113263120072776) (lf 1007691) (lf 1007691)) (node (lf 3391763) (lf 936842186350477324) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1098981670956531724) (lf 1335429)) (node (lf 100616656707719) (lf 1597560) (lf 1062963869859545168) (lf 100616656707719)) (node (lf 140200686117023) (lf 8265060166213724373022) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 9371873843126332932172) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454789) (lf 3490145) (lf 828743703887020052) (lf 92918464454789)) (node (lf 130303739125925) (lf 900799095143612432) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 9371765739143089799212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 116011630624780) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 819744752580083736) (lf 765703204708368422) (lf 1140973581)) (node (lf 1089971177395601554) (lf 756688308335345688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858300559) (lf 11677958190) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395719213236274) (lf 1044957721445335096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878684850667668) (lf 1144009973803499566) (lf 9002947954557074407474) (lf 972878684850667668)) (node (lf 4362543129) (lf 1008889887736987672) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 116556286296122) (lf 680007) (lf 680007)) (node (lf 115457138711704186634616894) (lf 9002839845076273135624) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 6936714440123032567822) (lf 4630585349)) (node (lf 57728185999397) (lf 8264825971336519286800) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575609) (lf 10604183582) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 116562057658446) (lf 1826975) (lf 1826975))) (node (node (lf 5033287691) (lf 3482023) (lf 6567806592340562624548) (lf 5033287691)) (node (lf 61026049777679) (lf 8265042144118633463824) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 112161729380396) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 950350791846445092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 107212585238552) (lf 855775197255942182) (lf 10134659219)) (node (lf 7852204053) (lf 819738698957897752) (lf 7852204053) (lf 7852204053)) (node (lf 53331750412305) (lf 7822320307239519846454) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654372) (lf 1062965523690389572) (lf 16443654372) (lf 16443654372))) (node (node (lf 14765490330) (lf 10939760698) (lf 8560172056890246201400) (lf 14765490330)) (node (lf 864792845495894168) (lf 7379472335485979164702) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826967) (lf 109964048269376) (lf 1826967) (lf 1826967)) (node (lf 70927023611969) (lf 738668406630367244) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 8781496933888400261134) (lf 4764803079)) (node (lf 128104447385737) (lf 711647914283483152) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 954855485616898088) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1144030862041382996) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3506557) (lf 8781451909986754379812) (lf 25840603766799)) (node (lf 131403384971407) (lf 954842294161932304) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 11543740460) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 89620801847326) (lf 9002839863767970807850) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 83571205685272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322191048) (lf 123157516910646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 666607512983797768) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330129) (lf 927851485340483656) (lf 855787291883847740) (lf 4362330129)) (node (lf 68723570860077) (lf 819741997492781086) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272277) (lf 12885917760) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 936838887815544844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 738671711339446292) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 6715398548333900709904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 9371954888128416448552) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 950360685572194312) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 89619861815312) (lf 9002857874867945439268) (lf 113809185431687)) (node (lf 105564794618024) (lf 7379409281792660979736) (lf 105564794618024) (lf 105564794618024)) (node (lf 990906280989769924) (lf 864786794288775214) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1067481769849749676) (lf 116009886285866) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282224791) (lf 1008913530458210348) (lf 1071950178393374762) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 900803496679899160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 927851479636181050) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 8560036922513145774088) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 113257751363651) (lf 1062952874743267388) (lf 1351717)) (node (lf 69823350956063) (lf 1144001175226892318) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 8265096218100487585864) (lf 1810643) (lf 1810643)) (node (lf 3473689) (lf 828760191729549324) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1062963868517138444) (lf 1335431)) (node (lf 8486322024707362447522) (lf 13087244408) (lf 1062977063999078504) (lf 8486322024707362447522)) (node (lf 140200551768223) (lf 9371864810638310735902) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101305037) (lf 9371900864724097204300) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261177481) (lf 3309923) (lf 846758102396534804) (lf 110512261177481)) (node (lf 15906349229) (lf 9664151568) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147973) (lf 11543199788) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 134154579509260) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 900809545872900120) (lf 6936804525309719674918) (lf 1140957193)) (node (lf 7852204083) (lf 7379472332187444281368) (lf 7852204083) (lf 7852204083)) (node (lf 131405532717199) (lf 900819985864540214) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 855787288863948860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 9003083062545895768114) (lf 1269787)) (node (lf 8120639513) (lf 139648178307096) (lf 8120639513) (lf 8120639513)) (node (lf 974871) (lf 123153356161082) (lf 974871) (lf 974871)) (node (lf 140204578824383) (lf 8707709954294892953608) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 747675612059320334) (lf 2483200005)) (node (lf 101716168335525) (lf 9371630615761105649680) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 1144001175227400222) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 13825409102) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476885643) (lf 3408249) (lf 7674611236765148987428) (lf 11476885643)) (node (lf 12819226795) (lf 9371846788543219826704) (lf 12819226795) (lf 12819226795)) (node (lf 8560262138234951729288) (lf 8265069181109560524844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 1004400584444756004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013756563) (lf 774708756708950046) (lf 1062940780115361830) (lf 12013756563)) (node (lf 7852040213) (lf 7822239225953552613400) (lf 7852040213) (lf 7852040213)) (node (lf 53331750363153) (lf 7822338321638029361206) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443539668) (lf 1062965524495695952) (lf 16443539668) (lf 16443539668))) (node (node (lf 4228112407) (lf 954870336271843392) (lf 8560226100085774745656) (lf 4228112407)) (node (lf 33539064487979) (lf 94568603549726) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 112163071557696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926620958785) (lf 78073915621388) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 8707800029585975410702) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 7084306408210998558736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377247941) (lf 105564391079976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 123153624793184) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794827) (lf 3408255) (lf 7010591500505180471332) (lf 43432789794827)) (node (lf 8781505959233624260750) (lf 9371954874934276915216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1144008871808827436) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1044957720237375526) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 1144003926154002462) (lf 8560136020396645777450) (lf 2080579607)) (node (lf 105015777091751) (lf 7822284261949826400280) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 12214796342) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 70926621122617) (lf 6789041405042750504968) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6509764625) (lf 109964249989192) (lf 9002893916859104002108) (lf 6509764625)) (node (lf 12953559213) (lf 8264961087021922041886) (lf 12953559213) (lf 12953559213)) (node (lf 15101272217) (lf 1144019866925105216) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 90168543707148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 9002776801278559600660) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 783705508321542160) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 92367299215400) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 1098953083654496264) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 918841536031588368) (lf 882795695508586532) (lf 96217938911371)) (node (lf 105564660367504) (lf 86871619387416) (lf 105564660367504) (lf 105564660367504)) (node (lf 1062970472298815684) (lf 112161863598126) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 950367285460631602) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 107213927415852) (lf 8707691962986127622194) (lf 1677893641)) (node (lf 1515577) (lf 918817894920978456) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 109959484866618) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654823035114) (lf 765686712033951752) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 95119098552453) (lf 116561319755860) (lf 9003056047545201262654) (lf 95119098552453)) (node (lf 34638576082975) (lf 8265006123018195828766) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 123158724870216) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 846777889042399244) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 127551939608588) (lf 1597579)) (node (lf 1384489) (lf 6198790635077291409424) (lf 1099009159552991342) (lf 1384489)) (node (lf 1144019871287591070) (lf 116558836432926) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1810637) (lf 9371954907919625748556) (lf 1810637) (lf 1810637))) (node (node (lf 7379454313395251101828) (lf 3228009) (lf 1044916486001197076) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 7527136352371890192400) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147913) (lf 7527172396562072010796) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 950362884998135822) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 1008913529116033048) (lf 828753599491670054) (lf 9731956873)) (node (lf 3422855189) (lf 774702706844860440) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125265038) (lf 12214288438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131123) (lf 1062972120223285308) (lf 8121131123) (lf 8121131123))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 7674692312553558081592) (lf 1269899)) (node (lf 66524279021593) (lf 6420223629252828135454) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 1015866) (lf 1777863) (lf 1777863)) (node (lf 1148555359906676926) (lf 855758704581525512) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 9002812826777043746830) (lf 11074084997)) (node (lf 15637749927) (lf 6715326490739862650896) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 8264925063722461151272) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 1008922872817385556) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 42334217707533) (lf 3506553) (lf 765702105196740644) (lf 42334217707533)) (node (lf 11745419407) (lf 918813496874467344) (lf 11745419407) (lf 11745419407)) (node (lf 5302231115) (lf 954857687056285740) (lf 5302231115) (lf 5302231115)) (node (lf 128108541313192) (lf 950367284521107492) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5704458261) (lf 878307491057238046) (lf 7010564482205951082538) (lf 5704458261)) (node (lf 11363716799950965997588) (lf 819738703387082776) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 114912858316945) (lf 918834387863830582) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147447) (lf 1099005860212703315) (lf 8121147447) (lf 8121147447))) (node (node (lf 999886538786652302) (lf 13087801408) (lf 9003056044246666379320) (lf 999886538786652302)) (node (lf 94905178124558541550665754) (lf 6715398556030482104350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 116561118134336) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 1062930883167813644) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1098956382994857998) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 6715389541134645952528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 112161460944936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 17046683768) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 8781478931584518651940) (lf 81605370723237347941498886)) (node (lf 12953444521) (lf 79173159682064) (lf 12953444521) (lf 12953444521)) (node (lf 100344237589254090412032012) (lf 9371765740242601426990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 950362886877184042) (lf 1941613) (lf 1941613))) (node (node (lf 3691175943) (lf 783720904101576748) (lf 8707718980185845383210) (lf 3691175943)) (node (lf 135802102669479) (lf 864774699660869656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 1144014369366966326) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445950943320) (lf 8707529810309797806088) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1297089471254298640) (lf 1008918477656555596) (lf 8781587031169715273788) (lf 1297089471254298640)) (node (lf 35738356244527) (lf 9371765731446508404766) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 918844283468480584) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 801734195516096524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 7010564470111323176980) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 7527091316375616405520) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 116009482878988) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198828687) (lf 13087408144) (lf 8707908128071660404772) (lf 113811198828687)) (node (lf 7717969971) (lf 6420223625954293252120) (lf 7717969971) (lf 7717969971)) (node (lf 44535523106831) (lf 116559910174766) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773485231) (lf 1098994319501459506) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252196339615170568) (lf 1144021519279570988) (lf 8707709977384637136946) (lf 84628054252196339615170568)) (node (lf 8120639543) (lf 927825094444171288) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 13690830906) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658419772) (lf 9002812823478508863496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284316102818) (lf 123156242038880) (lf 936856483223175236) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 7527172388865490616350) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 13422755912) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 1062950674377408524) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a29a6d34d03154dee9a288b490eb235443a8598a6f31d1c3a58662a6ef18b49b1840f0b6a1e72948c55f2521210e4228842a6eb236c431c8af10c54dce3928762a4671cfc1bf9232a6e3066c9a7536f8d3e1aea9b6d24d035d4dae07b8024a5eb157c97a46398c2e152c31c53698666434a9b3c34d105b22ec41653658c5a103c3ce860303814d8e316840f24514d863ba87730cc54d7e079851a8aff157c2bf457b889e15ea9aec61f0a7e1314277535b8cf21bb2447c55f0af50296448888e8147028c00480a4a6b31a6433c86baa6af1bfc3808662a6ab1dbc1e48780a6a70bec8be535186fa0d329a7c62f080e05bc0e0534d81060234926534b833606ba92fc16d24bd4d260d180e5037d20c64228830a6430f44990532da65a21aa9a3c6d104d94d1646a88d2a68718943a183e90f1d4d060a681aca67f18943a184010f1d4cf63a183e926614cee0a5814500494ce646588c890db21b43c088bb11994cde17d833aa66b1254429c86b1196214a999c8bb10d94cc6312876d0f524c843c7932f91924cb646588d6a65721ac46587eca653058c0c753278d321e6a922d24511911fee44887faa64b223c44888bea647059c3a6836ea6431ea498fc76d0f011bd631486f483eb00ec0fa531d8ba218742be531b8c36113c2be480980f6202446187c88d4b1a9435185b6a6331b5c38353178cd21d5435652f383d20ea41af85b70d4a4bca938c6590cba49c23f8c8910fe14b5634392d4a62b19e435c531384e61bb2988c6810dd94c3e08780c2a61b19ec35c530b8ca61cba984c6590e5d1bce34086f2a60f02dc30244f78d421b5c27b821ca55b1b4495653058cb21bb2981c67926031a7c11f86b8a5ff07b41b0869f047e0af410b528383da4a0a97ec6c9055202b413052fb857e1a7c11f92bea5f304cc183c1ed060d4bde05682a104c14bd630a857ea5e7018c10c52f18c3a06ba974c0b325d14bbe12982f4a5db10d426d844ca5d74a7c3ff484d910a2132974c2b904d94b9e2f881aea5cb07b4325830aa5c71a0439752e18cf61cba96fc2530d791ba636386e8a5bb10bc16182f4a5b711cc01252d981560322187c1ed002a0c3a958c67b25614b5e2e885b6a5ab15e439b52d386a60ea2929c04524a5227e459889ea5a31b2c37647d5918a1f52967c8d511694b3640b87c124ed4b2e32c87068f731ee400347bd8f7a1f5406047bb8f76001a964c6850dd9488e21a86730ad211323f9c1e724451f1e3e387f2a58f17fc279420383ce19fc10152c583ce080a961c69f0d71118e21c8462a5831a6435d48139026230c42352bf80ba086295ec215042e004c328827091571a240ffc1e703fd1f163e288aaa577230c40452b983ce011c3458202901b1a6435c47c18f82203244cc6450f8a226295bc6cd0d9e181295ac1a70c09084e33180250426198c012874f256705c41b9420583ce1a2438a8205001a0c2a958c7150e5d49fe0f3927ea55f202c40ac8c510294a7611a81e7056a4abc10086470c924a72957c00900160864328826ca55b0ad413552ab83ce002c10252a983ce0812953d29f0fa549ee0f3927aa54b10e4023868b08bd4a8e21c80470d161182950c1e70cfe07fa94fc8c310254a7610c84f7802609b2278c4f70be213c294dc43908c6009430f84c909e54a66374929781924a5645487d9910a1f62949c5d1252318742bf528f8fae212e459884aa51b04dc0d4528b815609fc06441fd83ce07f2944c1e7008e1a2c1005287914e200e4598802a50b1b6c05c826ea50704cc940c715061949fe3448715061a0034102527d902e1b2444ac7c1112a191293dc3070612003432582048deb18542e786388de31bc432486f4a4f30a5c376527783ca014415082088feb23543fa41078c0213ba082c1050026041a93ac7150e6549b693a926d157a14945625275956237742948de687370e6c1c2839d160149ce0f69271833a0c32937cacd0e522b7a936c5330a5a382a933c75524cd49ae0268695041149a66398c710e463192933c7791cb9499628981230209498e2ce859b033e02e43024841917222ec42046c18d82301a45ec8bd10af22bc42b52618c5217542a68638a4bf03ac92d46c197521aac61746bf8d82191c35f525d8c52157c2e785b6a4b7066c0df52418c56490292cc2c91d1b1b5c3844e8b9d163a342db5257861e196413852558db209b225dc1a3004912d625d859f0969494e21c85790d0e118a928c1e70d16081236ac6d50da61812927c7110e5d49360ce819f0049492e2ec8192a493222435ac8cb10d51ace35a86410d65491e0d180baa48b232c44444df897e137a91fc5d50c52150491f85f10c6d490e315846f098a14ec28d524188de147a91fc46f0c52150428d523d8c52151c30b8636a4771c64186470d8dae09c2385c70d0ca21c2a0cac7fb112223720c5c1950b46062a91cc0b704dd219e42488c510cd48de34886c90df948d61bc83dd24670bec1a6523185f60f1c19d522f8b9a0e2c3b1522d829a48ae0c6818f01260ea25fdcbfb245630a40e78ad2a457074c0ed8a4c97f72fec6e481d11549489e9138bfb1b9207345ae5227a44e30a40e58b8c8b0f156c2c385dd0add48a60cd81c09a5348a41c7837d1a5148a65ae83791679489e0ec81d315f1489630586210a6a171c31a522380860812910c1e103e9) (ReplayFast.packedGroup 6 0x51260ac837d02fd511e9e7877ca88b03f492d54438c3206baa20c5b503811b1636287c2a87f01140d553d58c2204fc9ea543d8bfe13d2a1dc74d082a1e8aa1cc055013950de2cb8762a86b01042785433a67e4dec9175431807a0272a17c49510a7214c2b5542d8f721ffa36ac6d50a2e1332a15c46f0a3550a626484eea84f010422e54258c324982465c1711195508e3b6877ca49349242b554218c3e4e6aa0fc4410ada507626e885d90ba21baa0dc8292465500e30487272805506628493750f21505e2b686b5111218d2435c60f088221ac2b65415833606aaa09c619273550460b48024a81f1ceca06c76d0f1d502e3f388d90f295026343845e8e6f4e742b547318e6e192c39854078cda4882a02c6090f621c8ca01c635249215baa00c19b27b318740d553d58e5215ba43dc6d50e111f0e3e1887aa7931dc43c753b58e9a1e729c8c67d08bd4ace1068372841f083c95952eda5da1d7a97bc7b10e4648ba928c04724a14bb62c98490a57b12fc28252ad808a117a94dc6df09e549e6106836aa4d7001c3eb5265900a1f640655257807a01042be523182e248b602d85b691ab1b7c3be48cb82d60092462c0452535230e2e993d4917718a49c848b98ba648b2459c60d279122c63a193b4915f07b492b48ad86f248c2451c33527b107d633b81f4912f07a4956489383d64af2448c1e325ed221633792ec89ef07ac27b48838d9a49e2440c2c724c92116115926a8413078c104426183ca098212fc1e504bd098e0f2826284cb07941324449886a1122225c4350895111e21a8446889b10d422645718ab615c2283c6230a0d15be2ad856e8ad7156c2b546358c4218d23c7c6250f1d06ee31381ba8f2318943c8478d8c4a1e323cac6250f29142e311850a8a13188c28445058c46141241dc8451075209e422882690f3224443c47bf91221efa003c8b3000d1fa645987e88f9b22cc3e647bb918a1eea424c8c510912006462880090bb22bc42e47e791761f9a43fc8bb1171208e45d88228e1f232c387485191962142096c8cb0259216e465885a9043232c410487791aa21da419c8d5106520f641e88ac90fb20f4451484f907a213a3f1c8850fc51f3e44287ce8c8b230c322446d918611b23dcc8c30f711f7646187dc8e1f22c438746459126191243dc8970c8917ae44085ea90f3220c2f5487790fa17aa428c87f0bd5166643d85988fcf21dc2cc47bf90f21662236c85108d904b63f3812c800f1efc003420b83c6082a9ffc26b0cb209a49fec01b061915ee2e8861b0af54fee0cd93f982c607023c9c6250f2548be39f922ea64f18b499346398c5218e29e3c5d9278d4c762af931ca44700e491152fd83ca4bf2974c1eb25d14afe0f492bea4bf18bc92f525b8c5e496a940c1ed250149663509258a4ab07ac92a523b83da48ea386c1eb0e19116e21c845a88c310e4230471b8ac61c6a91cc1eb247108060f38200843707a410d421d83d20872134c1eb04d118f6314863c8c6f18a431b421983d2086210bc1e9042d08560f482148b07157c2c1457d8abe15f22c0c55f0b01133621e84cc88bb10e422e445f8872117a28dc62b0a3518fe314863e88f310ec23c427183d609c2135c1eb04d509be0f5826e84db07ac136451d8c56147228cc62b0a31147e315851e8a4318ac29047a38c5a1e8a3cdc62d0f351e7e316879e861b07b4186430b83da0c2a184c1ed0611071631781c4837f18bc0df41c18c5e07023cec62d0f391e8631687a0a5f707a497d528583d64a1294ec289253948f62ea923ca7ef009499d816103194fd630c863b8c52175431d4107820e4fba9f9c13903554fc60cd816f0822071e31781c6a45318bc914447188e216da9f7c61f03554fb6237854309714fae00a8152a7d3131427941c38c5e070a9f3d37b0ec54f8631693e0a7cb194c35c53e38c1a1db439d93c8a7c305bc20a9228a64f1d2c99353df8c3a05440d553dd8b6a063a9edc62b08de16da9ecc32f066e43529ebc22b21511fde41a87f6a7ab063c0c9814727314d263179348a7a710fc25953d18dbe13c29e7c871119d4f3633f86ba90d7214c24847ed90d6165c46587ed02fd03ae07280eb00494f262e287b127914f2e1b68780a79323243c04841908210a242ac8bb10a94f1e0b18095031932b62928caca78b1d9c45a88d391aa1894469878ea7871dc431283f50e861e3a9afc62f08de150c9af456d8ab615b29e0c6290c754efe3558ca48927119c24947c3800e22143e153bd84663da29ddc18b277306340b383a8a76f12cc2d9818c8fdf215c3f74871912221c29bfc62926fd217e46a885ea68f07ac9a353b587fe4eba2bdc55f0af54c6e2af931aa7671aac2e4807308ce14b424953b1a25213647ed481d908a20729d7c207069d23263b1836d86da23229d6d39d0ec54eae262860486db232c45b436b86d616d41b653a98ede1c949d3c3cd0f014e960a681670ba6063a9d1c55b0e4615ba9d0c51302094e7e04a924aa73b1ad445b539ba49a06aa9ccc08d010600929cbc39108514e561c893938e4e1d8a9c8c1230c794e3e39d9330a527157c949538d869a4e2e1df9389905620d64658834a70f156c220856aa70b1db499f53838ab616fc308856e9053235441453818c3218bc9bfc5d70c754df63928780a68318749a046ff8dfe4de2967c763259e)) (q (ReplayFast.packedGroup 6 0x55845a349eda7860fd446c9565105a2bcc0ae94e0918354cc61248318e4e35123b2c3fb0fd51c3ea8a8b811a3a2d246c58be71b361c9caac9432890b17145c044818ab6120443488730d6a21d43e388b702fe12143b243c383321dc4312923305f620ac4178829105a1c3c41088350ff61efc45a88d9266e0cf41e181bb086e1d943ca92fd03c219b4349927c8fd72f5c5ea872117bd1cae68e8d1b1a461c86393954e8b0f55546a8446b88ce502a234c55b0c4a161c60d8d8913de27b40cc82fb0ee20d34415882f105a55a441a812d0fe21fec3df88d90e561c841e19449037611a423587950d9202b403687c28b0f1894233859910620d3417d8d9c8903156c2c38571090205fc3f587c710ea2304a57448189021234ab355698ab620ac41786b50fe2161c2b8817f09021efaab3c875116a1d92ab2c159039a48cc6129563905a23649e15561839a2f92aafc15d02b22be25c0c5bf0b9a2e0234ec60f0add126e255849b0b6d1a6e34e869b0b6d5576304856ea66f0f2c99b554597165514613555b970a53dc5664c138392304aaacc5e12895555e5cb81cd186555565ed81cd1679554e5dc9551839a2c7aaa7c7ab2a8153e629d84eea6d353e4aa793692305553e18e832121e153e688494f923e555366a682fb1b25552e3a188d391a618d2aa4cb3917ae0724541554797ce2d240e48a94aa8b072456855438e761cfc54555418c12512aa89c1592465542ea89950aaa7f04cc0a9553d9cc6100461a553b8e7653c2a9cc5bf2a6f1c9c307944aaa2f1844a8b551f8c1e547a2b6c4410ad954d69e7931eaa6707345c454ff959e53fc5c355318c22184c70a5517aa2e1cec39f8bdeaa2f16fca8b552f970a38fc0e68c20aa57543ca90952d0b8a54aaa96cb811c8639046a28c1d0eda1c94a19552baa562e1c0e68c22aa5754a40e68b8929b25492a94cc252a4f1c94a92c76d27ce1e3aa91cb37039a2f52a90c73b0e7e3532a87c5bf2a42548ca87873b0e7e54640e68bdeaa4716fca8e55218b7e5454a8b551daa3a547e39f9516aa3b16fc6af87270e76512aa8dc763264b4c9431a55198e761cfc5a055178e4e512aa8ac73b0e7e3552a89d51315f207445c6551383ae54460e48c28aa1f1c94a25550d83a22bdaa85ca33149a073456955099c9e182472d55078f4a1ec472a5505986a073472b55038f56394aa80c1c9186153fe0e48c22a9fb2e6461a81c915bd53ee0e68c34a9f30c648cd54f783923082a7ac61f035d53263988b850e525322a79c83111bd52e62ad85bf1a6a357c5ce8da70e7e056491782fb289622d445f8f012316182430788750fe2396c7159449247a12047044d358b7e1ceca2587630c12183c45a88b7117e4d1435a87f10f1e15c49a286250ab6530c69a93c328920564a728875090235da69ac3db0c4a34846a98d3f07f648f45ee8d3503820554a5c817ea9e316fca77c72329db1844a254ce38e4a1cec09c83a706ee53ac5a3922f116a4d143c783ff05be338aa75d4dd27864d1440f54e9a9d22e246a68d930e4a48bca6e8827118153a62df87230c22512c2b7873f2666348c46693a8a9cf21c441254e38f4a392244cc1590ab61734a71856f0ae2178c6cf84350c4a1cfc1bb82fb07ea53848c3882b105e20a4416842b104220d438787bf116a23648c0833d07861d943ca83cb03c219dc364869303ea226440354e59b3248f46c154e382b221a44148d9f29c30fd491954df8b824f5443988271aae3674a6ec3cd266d5326a648b98a9b71c9c3928d4aa9b31c9c3928b86a9af1c9c3928e46a9ab4f0421585a30381534e2429494a9a348bc9bd93c2a6cf363c9b38b84a99f180c0d554c3967e2e645ce8b4f0e7e16fc39394c2a9932d341e694c8a99b23249d453679a9239349e183f502b20bec3a19366a9972e1c6a58e4f1c9636440ac873f27860fd417d9367a6ce2362a64cb9b167a0fd417d94c7a30e10ac8c054c58c0617cc0d554c3a7ce4f0a98ec099074a059c925445588aa054498e48d391a6221aa60c7230ec552fe005809ca83f16f4a0f54bd81660092a5dc5130aad52e62408874a5931b4496454b78ee20fe43c754b5862a0efaa59c43d0c095136392944ca9631e9c66a54af88fe1d92a56c43f09dd52ae39493a6a953103438187a0a94f1cec3b154a58d96198a9d3c76f274d528e16a8708a9430b04384549f88124d843ce549d880a0862a4dc84f100d52662eb885ca92f1a0c22f54958e7e0dfc3b25493834603e40df485d8c324f02271c56b10ba138a26fc60f09be21742b5539da73a1d7aa48c76f10ed523e3df88bea70b05749c2948d8e861f9c46c548b865a3f5aa44c3bf10762342a43c4c909e95216389872ea9070dfc3b1548188de1462a3fc08728fb05940c6547b8bce1382976c87f10aa4bb2a3cc2cf1d1951de04a818aa8eb12fc43b54738b4216d40c654718c0213caa37c68708c151b623392bca82f18242dd85310882505aa35c61f26ba1314a34c4610d0613caa33c1c701ee03ec012545f8a62110431a88890d6a517aa32c61f2829518e049818aa8c3058c9a4925f2675517e394856aa8bb1d0ca06545b8d16118aa2cc16324b5515e2f781aca8ab16d40c9488d90c622329fbc16527ed514e36586eea8a316c4290544f882a0702a26c3970ec54cd6220860f266a15b2a25d3ad0add) (ReplayFast.packedGroup 6 0x1c3e09f85718862425206aca931e021c3c1d383a1090a0354096857117ba2f3c5748bd70c221ec49ea8721a79e4ea22b8c3a1074e1c3c78080d5025a121409c857105d655222b8c6090e4e15bc99988cd0ae2073459f45718c121ec49d481cd165d04b6a918d4481ab0e9c38784851e021c8439883a125f204e41bb873f1dfa03540968571104307345c345718f6218343f5833d839a2d1a096ce411b1638c439283cd298d03561d38377043e013c1bb873f0e4618442b78873104e53c43d894dd1b29013e2ad815d0c4e1cfca878a03171e281c6cc872705f606641f99233230e20ac417840d10421ad409687f10ff61efc6849337067a15c4a2481bb01aa07d4017804f2859543e304815d0e4e15bc4348829039a2d3ca84c3f324653bf639f84851dfa5392a77c1d7149d53966118c1d17ca538e3d8860d0fd53bf639f8bd3984e30c43d894f095273c04387873107424be41d3813906ee186431e863b278216e4a7187251526152c2a28bd31dfa307c308856f10e62fa441394dc9dfb1c94a6986271b1a38bc709876f05f653740cc84bf0c263bf443b881ea9a70574313873f0e4a18442b78873104e53745a584811ae92f4e5ec8d1f0c4e06645e98d469cef21e44674bd38ede1c942ad86110ade21a443b8d3b097e350a549c70f29c61c941d38619278216e431d8f010e624fac1d092f9027250c45498e77179e2ba451f8bd3079a01c42188f9a9cef1c941bb873f29ca2f8c5758be51482056424080711ced2a4e30c863b0e1e538c39293c10b721cc41d092f902720ddca6994e915260f3417d94c787e6531a549d4ed03922a4aa76c73f02ae189c392848103922a3aa74c1c91509534e1d383a11676189c0ae83a727d6186431d94310e1e538c39293c10b721cc41d092f90272534c7bf82fb1695534e39f872529ca2d1c5a1855b0c2215bc43486b510ea22dca6954e5879a0bec2189180a9c70e9c30c93c10b7218ec780870f0e624fac1d092f902720ddc175943129c653945a78b3f29b20bec1f9842f230d5396a7281c915115396a7281c9159d539639f81570c4e1c9c24081c91569538e5ee8bed18162bec5278c2305f601c43938f7ea99b1cfca784f018e424ddc2f98f00a99315bca73833aa97336446a58d030e570bec39554af859e09a289fc8030fad3c06218934a9c63362c17d8d449c2b53c43f58d8a8e1f0e846ab8d9d05f61c3a6d3c6e50f051c3e72e876f0e620e8497c83a702720ddc387955f079a369c5c28c2103320fcc0e683bf1c7e20dc41c882d069a164430c8c210c4e18f4aad854b0a8a54c470a8e31097e21e26d3c3cd06ee184439494dd230220942158871230e15bc1f985c115f11c3e1728e5d02720e9c1bb8da7163e1c3c65f4da79cba0e9c390840f13de0e8497c813906ee0b7c134872b1a022ca4387c5c10e521c3a671d4e729b91cae1f88259227d1c8639083a1074e397497c813906ee53243958e44913353746cb472b8e52537a390c13907420ddc390872b29ae22643d294e31ab61e9430c93c10b7218442b78873104e53746d048998e420e9c30c93c10baa16e41d0813929ae1cc497c83771a6a338c44c8e4f173a357c704815905f63c042404899874235641d083a70e621c8430c813929ae2e541bb93c10b721754671877125f2087c44c8e4699c734d46908da7169e35dc6c881590c4a1202395c7210c621cc41d092f9074e04e41bb872b299616fc69a8ce31a42369c5a781590e4e1894a2584810c1e53946bb4ce399c634d639f873b1abd338ea6187270b7e512c3b185e1116a22dc41493450d6a15c421f94b90336338c6af8c3905f605641f9834c99c71e3c9e183fb17b91cae3908139074e0e841bb94e90e7653c43958ce30b9a2cdc39294ea99c70ddc09c94e90e7653c43b686190e4a1d8ca7588b5268a1e3c1ed83fb17aa066c0e085a327811fae39294cc8e570ddc09c873b29e20e846718d1a8e431cc41d092f9074e04e41bb821f090a1d943f5872b0e7e1c84a7494ef19c71db46714721890a1cac39f94cb1b4e1c846cc47eb843e0e841d3813925f21cc43b2837702e6066c24287eb299652bc72d87270ee234d2a57c6092a391fae10f83a1074e04e497c87310eca12141bb94e90fd61c941e693e28fd71cec3f593c311b220c643f93728fd720c4a768d448ecb0ddc1e187eb0f4a1ec43b28d548fd70f0c3f58d53171e396c72087710e4e22623f5c7ab1cc10f0e3f58da70f5636620b9c17307861fac5f68b4f039a36623f5c7a50f62366a1e1c3c30fd61e943d88d548fd72cfc6af87eb1aa50f0e2428765295e0f0c72054af8f562e74460c1cd18710f0e393855b0e7e2e3c72d8c2b02b20fd41e14765890a1e943d88e4317221c94387d4dd29ce4f520b9c1730e1e1cfc3b2470f8e1e52bc6c8872511811d960b984850eca5424a6594af18555426a74951707ea54a20b9c4852a1253a40b9952b0c1a1844a965509a996354ca57c6092a1d1d960ae83f32a5617843b288d90f1e53a4a844765905a48ca0b9c73b0eca1caa097c12f02e54fae00493eaa867010ca05c689255149f65f78d899b12100c1fc8bce9b132efc1fd8cd897df2e041fa840117812e061fe83f107fe2fba4f7c00b0036054a4f6cb4d039a2faa3f5c5c50e7607343f5472b9a461cec39548c18b8a1cfcaa088c113da))) (q (q (ReplayFast.packedGroup 6 0xf6c027812d0c12023c1d380af090a03541d083770786014ca8c843701ae2d44a9394c2886f1eac3d88b9c81af54645ea405386ee0e8406a80af009e023c1d38485025a10ac1e18727081e103402980d7165d050632c873281af1cc459f87b1079a47ca029c6090e4e0ddc39f80d700a615bcaa088690f6220a441d40d78e7e2bac06b87eb15f5035e3d88afa80a7087c5a5815d027a050439f86090e4e156c31085dd282220ac41788290d6a1efc45a856b086e014ca4a866b08fe1a4c357889b08da036406b890d0f710f0e1ed83c3081e073409f87270ae2208439890a490431ec45ee45718e4e182409f856f0d6a22dc434882925ee05649198bec87871c9c09f81a10c1215bc35a88b710d220a42b88159245e48cc1e145718e62357c3d890a483431cecaa7412d874e02bc047804f0742068424283771132103c242812d0e7e53942b8882091330ddca9088991c9e1ec430687eb1b252266a9083db06ee1eaca9394ca867b4f0ca7994e08343013c0d0808f074e02bc06a83a106ee0cf4a168571aa461cfc30687b1090a53940e68b37168e1cfc3f5433d809e0684306808f0f620e9c057848507420ddc2b8812d0e7e1fac19e94e48ae30354398808f03421c9402787b106ee0f149f183a1033605a4183919b251a55320d0c04f01aa0e9c1d08b87039a075c6118acf033605a40e180f101ca06a41eb8cc104d20c1ca5c408f8ae20e841d380d51c9635245c289f513ee013c1bb81a10336363c17d81d7159a497c44c840f02d2070c18380f101ca340401283f1011e41fc0bb8f7a913339343d39366834315c41d380af2a5d05a60d08169038115c602780d5074e22643948731172604fc2b881d705d62a6244cc04f01aa0e9c1d08b991aba04fca7d819b1b460beca16842b0382070c0b4830720fe075c1f88adf01e2344a027c0af074e0e841bb804f1aa22e3471f8e570b8204fc39493d529ce2262027c0af01aa0e9c1d08485009e38546a2873f06ee362c720819b27de384430987eb0f4a390c946c70f0355385605783a1009e351460e8d8b289239020b9d49b0891013ea2080d5043e0e841d380af1c2a3654398813f0e4e12141bb8173086242541e68c2b1aa6013c94683069c2b510409f8727015e03541d08e150e62354c68e8571879a15c270ad4c70e7e510409f83a7015e121406a8377086236640cd81ad0c2238542f993770785531ea20813f0e4e03541d082fb0e6242141838135034210bc0e0544983320f343b78b7ea8830e9c0578b8aa8230fcca08542d833606a2a08c15d0bba066441787fb03754e2e3b1836d0f0d4e260cd81aca6cb2cfc17d8b4ea66f1abc03d91878f9e2282780c5130aa93bf62ff879e9d5b05b4a084d4d81e2070a234c61708d120ee41d8b4e96ff0bec1f9938b0bb92a4e2a2863c940f16fc2e48b66925b102c07881c4904b1c3c9e085a10b464d923a2d48f0ecd1b163628adc8e1f17d42f9840f28821662362c7a515b51666207879c88d3152c31e433b81fe070a057c3a1074e035438780af0d8a1d142df873f152618641bb872705f611a409f81590e623ab419d8481103e2094414887124664f541f9863b181511a639387450b7e1cfc549861906ee1cc49e085a10b32183c49684410ad621a435a9333105220cc45b88cd0ec611a441dcafb0bbb0574a84446985f60f343b787a5140e1e141eb86e515ce2c8c0cc83f308d1166630c93c10b4218f417d87270b7e156c39f8a9306ee35342ee8b7f079a1fac50387a50b322bc45bd815d03320fcc2349389246516669e085a10c7a14f457b8b7d172e189c0ae819907e6119c234883b0b312dfe39f8afb16f2189c5bf45dd8b7e156c39f85dd0c222bec5bc8b7f82ba0fcc29e923316fe20bc23387be9a9b18ec5b5492d85f61c9c30c860f0c762dbc49683cd0dca281c1eb8b1697ab1faca61492d85f62dbc57783cd0ede06641f994890f091d16549861906ee1cc43a2892d16961c9c2df873f027e056475684810c7653b45f1492d97da2d3c0e48a9a8e8b2a4c30c837724c2367c2df8b4b17d204fca6946c58e1e02bc06a83a10d8a36343988619152606cc30c8629085618f49e0854b0a8a166c3a28309060e196438c801b033a133430247459c8e0bec3928c1f07e6461a362c0af0e1e0354549861907421d145f282fb278216844968c250e62308c39283cd140e10ac3624a07835a46040ce8306925b0e9c06a8a930e8a2bcc38780af02b22f94a70882d11b24f0c3d28c2292530bec1f983cd22f91d161d38741959607245c14469878a10ac1df876b0f3902be72283a70742035438780af0e523972057c6192782168431d863d06ee2a4c05784690d8b533c3ce4469885606ca057c0af0b8204fcaaf94df29fa3814731953d0a8a1d0c234433ba10a0cec18383c5033a06b2057c55b2abe24b44948b4d15f22e6417d819907e6189c30887290ede0f341df8837107220cc411882d0ff621e446394dd06720d241a681bb0f0a050409e87410e8a02bc02886710d891c3e1d08d57074203543878619036618649e085a115262f5468d842b0e62352c3928a071a9a38c4301879c9c6318640d54a938c32066ca6a81ac940f1e941fd91fc89c7183c22084e28e1f03541d087311ab20e8468f870f074e0e8459d470f879a1c9c3874a038e4e2f745e78ae9079a) (ReplayFast.packedGroup 6 0x1cbc447559b8eee1812a23c64d0cb61bac21c843d0c3e13bca23854b2b3656769bf8926ab37072447f4ed78e463b5aa23d4470cb6193417486ecab3310e421e84f4ab2f17144f989e32806505c291940513a9565639d80d4ab2715242775591a0f64234189906cab1f1c1c290550f848e0802a6fd4df11f2072448f54df839a074447154af887210ec2ec84b6a16f023c9254fe7a16e3f9aa23c8ff270707444fe49dba9be27f20f7c1ef1fd60a0c7e949d18e9a4e0a4e6c9cd0a4e14c44e849cd93b614ac4e64f6f8ba63dbaa02c439087602542ec84b2a707059c2db5343839a24ba377c28d0ddd3ca695482e5258903a607484cb0a351b36a8786eb0d9a1e6a787c5bb0c693b5e30894470add348e30a857c8bd315e423043bd8f524d0a1ddc3bd0bd20eea63dc139029a4e0c60f477f8efe17843c34c798b8a5012637c0b3295d31ae20083fb19012f7e316862918d631ec63c87b118dd2f360e88a28970312a42774b0b8c5a18bc5858bcd17be2e041fb8d229d9f344468287ab1a192f7e316862f179a2e045858bde9b97372c5fe81cd16bd3b0e23084ee98f718b43148c6b18f53aee7288e5d0f4e397a422c1e310893ac675d8eb11d86088476b4eb1845208bc7584ebb9d9e3c3c1128eba9d7b3af4745c5ab0b5a16bc2ce8f291d153bc677882771d3556361ab958b8d3e085aac4c67f049e00fc100557d848655f2ac3c07b2b0b1f3c40255838ca21bba794c2851e51560695392fcaaff2fd42208bf0aafb1a7c02c821aaaf702acabcc6c704c155de350821699d3017410a4cdf8d861b9a5e6c62d0c5e2c2c5e68ce919bd48de2809236aaeb00f404f557380b20862ab8c059042931de34f821898d731dc3d387a518d531de63b87ab18d955be086804b00ed55b673b8784aad744fc06055698fb20302ab3c1b901b549f6026927caacb1a8410c5561854a02b4130555f809a082aaadc7b70f66396aaacc6910d5d555e02882af24f933a61f98ce8aaab05f403b527d8d2e0822585c62d0c5e49f252dc6af10fa204250fca1f174e2b940eb8a38943f296c0e681d1143d296e58581c914b5553e35092be86970c9c19590ee86930d2c2cb8348825f0604097554d806a112494780c2aa9300b4910554780c6017428d553d8da20a3497452878ce254c494386e6aa671a44336812d2a61528e36586a10a26528aa98c033244154be2058d4caa5b175c31c552b8df21e42a94c4670a56141aa91c5d7031d54862e285c31bfd54762da879b0f3a1a8416983690439545ea8b8ddd0a56382aa8cd51906560c548665519a1ba0c7c8bb55178a4e14c46f3550f8d961baa050c05703020282a07c7a5281d5426254867d00821182271c5bd09c504c62e1852b0c6902c609880b1004953f62e194fb8c1a18d22c4c16f080e0712282c8db11ba218c05285050b1218d2a79c5d3011a053c0c654ed829a4f62a73c0410cfa12a422f511baaae3952574ca2503a22ba2580c39506fe0e5c58048998e762262855c2bb04d93dbe0a6857c9ecf3dbc86d90ab044e3d9a7b7d11b044208b47b7511b9f12088c88d50c5a18a06e481554e587e64622a65c4d7090e37729dfcc3b277e3332050c03d0141455628d8708a16f42dc8738277200d42de13d82751f9d3f9e8aa8fe7050242da7f5cfeb29963f8c13c8fcaa99709fca654feba01643ac13b91589fa73f4c13d828121753f4e7f582751fa553860588100a9bf07344935379802e00649bc54dd9fee1d6c80854d592c20bec4b254d38a7a18daa67d01104ee457221bd547086e075c0e68a40a9970a1485954c7809e0eb2a61c2fb06fa2d32a5cc873104e0cfaa4ac321214951ee15d94418dae09aa048c091010e0092a16c24703f94f266cb82fb1aa120ae0cc85dd07e620aa7efcfdf279209e413b8ff0a793433413f8fc69fbf450485782851fbd2c961bf839716492fae0e88beaa0f741ec9e490d1065e418a9e4c32d0656421283dd17920f60cdc860536b8d0a07fa415c82b106a0eea9b3c6150b9e4f0298dc79f0f421d2c9b0528d83364f7c92f80eb08561ce2919c73b279141fe30586349ef7193c70ac6610e5d3846326865f0e5d364e20780ea9b1f182c29886349abf03f407c80249a031a9c0474cc18086011c2be4bd58caa196c3844bd38c921c22566c61d111d280e18487190e2e1e720b6c169280248a40cd81c302a205b49b5490d8e5e1a1c2be48998ec64dec3c6483b89960092410c5d12635120e2418874836718740a881b28ecb18749a540eb82d203aa39cd24d25e103ae07584bb82d207140e1816d097503b69bc87a081cf039c0768024835306a42fa81b28dff1dbc3c04693a6c215c63ce86ff0f3d11fe3be80bf28f511b63258308825b1abc077c87d100d035e0cd861f035903563b888d2811f168c2d984b680a703bc28d404f811e04b439380d7027e0ddc02781cd074e02bc24286090ade1ad445b805301aa0e8410f873108da1cfc97b8bd302d20c1c84282fb1b3d11b6393813f039a280c0b48307214a066c9468764886f2bac0e88a2681af013c04783a701ae1ec45ca40d787420e9c027808f015e1214096873100a6035406b87392a320f0ea62879c81af182439383a707420ddc3b188b51052035c59f93651076466c0b4830681af0ddc1d387eb0862035c1728b1481af1ec41ea91f280a7)) (q (ReplayFast.packedGroup 6 0x734b09805322361cecb0c82e32a4e100c593485b918e0fec07ad345281d014e49389230b8a189c30980f52c3206a409c8b4b03321dbc9d483cd0fd6233c4368591014a2e0c43c907f02a21ce425e84bf0a4614c45be8b6b08de014a07ac5c5078a0f5c2f28b4b163a231c46781990ede20cc052907f0a4614c42938b6b16fa11bc07a882b964e1df61fb961a8bcb0f141eb85e5192e1c94372877e8bcb184c9d444d394ba01c462e449589a61df223fd33910b6184c372847e88cb394c618860b0b8a58c45ca84650746059c9d28e4703a22b6c9cf8e010a62505c22086350272222c0c5946310aa019c63986ab092911962e286211ab21cfc0ae81d115b658d41e283d71b3e333c2ee833d10562dfc4178e6104b2179405287bf1a1e41fc23285230a4e03d471c5635ac6a391cb1bc14d035158d66ac837f0e7e54e4b19c139035158c60e68e52ac5f4a942c1562d950a2a5c967c37f259d547e6ad951f1c9158ae29195daac532a1456595432c4f0dfca9c56258a622ac2b11d61d1b19588638e961f8ba65712b0ec7270add586e12c83c0810b021425c5619872a0bac5865617872e0dfc59d561587f60352b09d545039a58460e88a30abc32e5caf08b82ac1f14c42998ad0ac1b0534af5960ba4ae0632b04c36d0ec14df61e8937cac0f00240058100ac0b05240a88024ac071b946cf5601a75a57fe1bf8d26abfb0db43be51418e4a1c9c6e143b5833e06ba1d9c3b322be46141db91c887670ed48ac83b322810ed61dc83b522fd57ee8a6875922d557e621d85610b6d57de5ad95f597f2072455147378b7e1cdaaf9c6792b0557c660f81d31c7957be61181d31c8157b616082bd0f4557ae7b785d3281257129fbc5a327ed57a681383211fe9579e8da91c509b6400aaf2cdfb26aa35caa5cd4b90d394f762cd85a9031d4ee62d093dca3f3176404a93b928ed3e7e7cf91f9046243d2af1c19f099602eaaf0c73b2759577e0f681e906e1577604a89a5295d576e25c84b30cfa118aaecc5d9031a063c04c83a897af2f5c0e981db147d2f5e54181cf17ad5746ae892d6abab5754aebc1d303b6293aaeacc2b039e2b529c9c5bf2725574e2ec8f6f029a12940c655d18bb23dbc0a684990319214e46b8835077d02062ad860f10a101fe4298490800301fc00080808ec31d842c58768a6631cec309872507a24cc2ae7c8b5268a567aae6c3910b7e39dc9d6873f1ab256dc68f4e778c4e35d40cc8e768e6f1cdc3b4549183325242967c73f259e177273bc60f0ab638046f3876f1cee4ea2ae5cf6f2b8a53cca04409382ce024c1d281929a0316fc391856b0ed210fc6804ed78b7e3b5a959c4130e9a059c1d292b29cef12fc73b495592a6255401255c982ca02240c653ad8b92183c22087272759571e56581cf183d57160a69290ab87301c0e78ab0ab830f8c1e495c0828319240a0542b8a8650aa3a3c74d0e8e0c2aae0c73b0c1e1c8c99855bf8baa150431b55bd8c261104a9755bb8b9a04fca9b55b995f6073c51a55b78c261c8c2209355279e15aaadac54501ea167c31b40f581ea1c0c28f55b1ab622a741f48a78ab6705bc20892288adb183c2b655b187ba0f8c54554c3a986073c0e98a2ea9872bd40ed8a1ca50f0a14943540386fe530a0d0c5c5034120ae17d882a96ff06645bf53358b8a500a6c4c5bd266921ae2de886a8ddf1b44377434b865e0d2a5f7cd890f122fbaacfc7ad2b3d56be30c8a929e1f182478745e98d0e17a21dec76d0779547634c9314a9a7185ca69544f80c25472097c057025d42ae36b90aaa85b00fca164a078b9a281aa14c61f28514f560b7944e912f17049ea41f583c207d2442c28d112d13de01a888485930b2427b4d238b9e348aacfc77107c61e3aa91c3a302ce548a3c7c73b0f1d20ee28f851d08ee20ea96bc55f25ad54be39193ada75a15aa36ac605016a1b52464c73b11924c7aa4ec05b093211e28ebc4390cbe193430e959e938f271c3da87b11385271e4e387b7142d35360cd8d4c9363066ca97496d936225b4194833321b925b68d191ed065a43aa3c3c2e908723dbc32f864d0e6a1e1c4b6496f8be606ba3c3c2e908723dbc32f864d0e6a059c4b787870b42063a4ebd5a9142526c68e19103064a47b24d2c6550c9a1ae24d1c7270e4a27e24b7c65f00460c343c386550032518c4b68371293a0dba4b6c7870c9a0044954865f00460c344d6899d05f641ea4b3c65b0c9a1bb4ad3478792ce04e421c8f6f2b5e1e1c4fc89b1079625ba3c3c13908723dbc1ea91d7134a25b44eb87290ade4ccc46687870dbe1b94ad389a2ab5f5264ad6c9fd141e56ae3d88a12a3af04e44b784391ede27ca4b7c9d712de1dbc50949d78c22284a4b7c96d142621b6394886c92db16ec2df85bd140212c44eb486d90da15ba4b3c2e9293204e421c8f6f12da259c4b7897b0c1216ec394856f266623349d387b112ed403e8eb91ed09b6403aad4c9e30dca25caad3c61f2b31569632f864d0e69567646b93390ef93dbe30e8f6e815f02bc47f81c90c325672900c5cf0c2a223a4aec4390cbe19342e786152b3d12c621c843b0caa19342ea854d096212cc04b86b8815f4d9c23494250c9a195435b865f0e5a10e450789e313aa284c4f984410e46480490586ab0eb6257405791b2ab47185c9e055a18872197c32685d32b3f) (q (ReplayFast.packedGroup 6 0x58c9b89363245e1cfc9928139029a27a4b138e3c93d3053409c873f27f60f6c0b1925b099e182c2e293d32a3e14d429396292b2e03cc4f49460aa3f171431a88d311121dc435a9622a7a70dfca8f5325a45e1cfc0b1936327f60f6c9928d951caa394c1bf833d0b1a549a992c16326c648bc39f937127f60f6c0cd959529da580499293d3035158062e2860b1c02391c1079417065e4eb2992c73f06fe4c92acac5c50c16058c9b193fb07b617649e3932906ee4c946cf8e6115b654de3b8853511a54c962e287250ec622d445f9345014a503c83f853515b948be0b1936326e24fec1ed8d4f1336267468f8d5b0c16171439d877111a614c429a8d33150a4896a3093c6906320c46b341a180a606846e385c50c162d6c9128d270e7e0e2c6e787eb1acd489602981a11b8e2d6c0b7860b03ae48a492d8aa31ace03cc41885271b7920c62e283db082a56546e841a1a6e206844188b8b1a9e0e2c39f95bb2a6d20c691293252c0220c47238b9514262844917815103ae103c0758adaa45f2e547308d9f02b20cf2418d6010e7e48942e293712c2e48bc2f28831119948be392819b25e21714305922eac0348942e2860b26e2351c699861d0a6218d444493392c323562a41c73b1ab54c96912960f0e4a4894a4185c50c16580430e922f970637c491785312649520e9b88d471ab218743929600a44b171430592250e4e083a912d37129061cfc9128b6aa907159c2e2860b2c261c8c6ac41a183422e2ca4195379c7a1874a9b87251ca554de9b88d4f245e22dc99c96191ca5520e9b895371a9d48961c595ba8343068491294830e4a391c5ca8a131422367c22a815903ae0cf456d8d931cc1520e9b887251ab1489639381a18b8a4dc40d092252c2e5804a41873f0ec622dc45f9339014a41fc29a85272c3258c456d563581e6496ab18d25f142628447238e392c0a132c9af56198bca4d2aa41d3712c2e266c4ce8d4708aa520c92f80eb0e72103c1e28d5b27c63562b00d3712c2e17140cd81ad2c021cfc3b188b726721794b07d4011c8d58069b894011a8d48962e285f10c3a2e0c6a3922f117e029483f92250a4e2b2c9af8e2e83434dc40d08b951ab254de1c5873f2b7506862e29371033654dc09c8c790a6a149cb0b954103421cfc6ad8a851a86574620780f3038554de2b385c526e2585c39894c7211a54dc09f8b3aaa6f1cfc3b188b7267217940d45483967611960eb8a8480a7014c2328dcea5db4c748fc4c7b9b5e1cfcb004b7f819a1482232c46500a6371c2e2860b17f2133c63d8b7f1a4e059ca418daf0a62083c31a8dbf11163dbc30e85d3029a57ac21f925725da064435583a518ad520ea418dd12a6e36fc0a681d1263a47e455155378e7631ec2e281d1263a2a8c8fc8c5702720e54aa0548382ce18b43a695d11ace1dbc0cc874d0bb2059c63d85c50c4236fc040888920fe149c3988dbd1e964f6a63dc72318f6174c6df4c7b8e3a1c8cae28dbe96ff014c5fc877da892359a232c0531b8e2fe40e68b5a80a7119430980530efa309c2e28c7b16fe2f641d18167274a307c391820f180e17649cf818f149604e49f6c535266931ee45b86b5267217943928c7b03512dfe39f85c50e4a520a3bec6130efa0e8c0b393a50e4a2dfc71e85bf27da4e7c6fb8441249215aa9f6cb7f0efa0e8c9d287250e62133c8e3839518d24c742ac8df72c1e484a924d333119a4ea46ca4b7f8efa0e8c9d287250e62059c30984cf0b8a471c0e88b7f05d24e7c378924924392dfe2e28b7f263a0e5452e52498dca58625bfc1d11596083c558477d8efa2dfc6a7477d8c26133c2e2877d0bca233c052887120fe148c29a852724924f4c09c8145029a052cacb96230e4a5124b1853d38b8a179446780a520fe149c29188cd10fe21c49e98f6f0c3a174cae295a10d0e1cbc33094ed033a067c9cc843103154f4e2e286130e4a12546a396131a8615ac2ec809508de4f4a924c7252c591df62e28613099e4fb40d48139028a05340a595970efa1c9483f85230a62149cb18873f2492176404a95db0b6611bc9258e2f06ee54dab18d6131a8658c4074c46f01d1492639f85c5249237c2b18c4cf1336584c6a193990bb211bcaed5619997a083c65256139a8e083c69953ed8b8a184c0d48139029a1df483f8535150a2b2c39f924986fe54da3bec7251112222c35a887f2746351c24ac73f2905020699c86b50c2616fc391856b092a0202107c5310882492431a405388ca184c0298af7184e17343be8bd9072e4fb4619873b041d4fb657b85cd129a252c3a681d714964fb42f288cf014a21c483f88970a4614c42938c1f180e30642af84550ba211bc9ed80e911954fb657b81d714961d3431683970e4a17344a6894b0c262fa49d488cf119a0294438887f20fe225c3b085310a4e307c3538c071832157c0d985d10e7248c49f6477d95ee11941c5873f0b9a184c107c7eb17d1014e232861300a62e2c2e68397041e395439d87eb1b29083e2328b8b2c26083c1e283d70bca365466288c703321dbc41982e30efa3412107cb7f1a9e1d34204862d072e1c942e689fb13fa189c3098d9503321dbc9d487eb118e233c466859110ee21c443f84bf112e1d8471a8e3d03661ce40b8847725ae37dc3558c690742083a5bfd4491b2921e628e852108de1562029c4650b8a) (ReplayFast.packedGroup 6 0x1576b5881cf0aba5a7ca128a308abb5ac40e7855c912b0fbca0746e390aa1242370c87f286d1aa68e884db200d163e1e8877e8abb5ac4b4f8a3116d65acc5c186f50a4615145be8b4b0e4a12fc2e4892512425ad437286e10dc61dbc1e483e10332119c25f85c90c26189c9aa88c7119a20cc42f94910b1e21fc1e085070b22157497e875f102e1aa444a56b58ede0f243098783118e52442c883910fd55ace2e495b716955ac6b4f8b5aad5f173c97a56ad8b264af296dc43b25b55aae39d9372ad53094c1d856a78faa1f2ab4fc1cb2d3d5a962208d90ad471c94b1756a18e9a1e6ab4fcdcf036a57dc30985cd1ace0e5c9d487eb118e233c2c8949110e212fc44b8dbd1b7e151437a569d808a525ab4dc13f10d935ae3b6876f1ad51d8e39f83850ec520c63098830901321140268808ad331c8c3c056978a864902b4ac70d2bc2067c302569390c621ba2c7c4bf10be21dc2c792bcad235244463568f8bca371c0e58b8aad1b49cc0d5530b8c8e4c2a465c8cb08e55a2e0e58b90ad13469c19890e0ad0f1dbca44d489274d17962f294992ca1598e8df86ab1be1577eb318e468ea3195432f87512bf1566e32f865b087a566a265c43d09964cea918c19f0bfa059caef95f924624ceaac7c6550876196c21e958ead0b193c32b86b8a89716fca25568382ce0dca040c62703321dbc040567f851a1bc26a2cd8b28923512b32c37306d61d24186539b88aa572430e939aac73053430e95a127371cbc330939a8bcb1794b3296392ca1516e023945aacfb117402281a8ac732e54b3f9639099e5094b3e8e4718e61afc700839f0d5601d42209681a35e509c7c4567f85d658e22f5c7e70bd559f6027942506ee391c6398e010c1e110435587270e6d4f1639d877107f64f12b3ac6490ca21ae2b39c043258959c625786beacd3010c954565382660c32b1ec215042e0184352563983922b6ab18c4a524ae117aafdc5cd02ae05faaf0c0b904e111ce23992d6ab2b4a14302505ba3ee06e482d553b87ae1bc27afcf5f2ca553a6afd8b8ea7a7180c0d7539189464e429d1c68b0fe5459e2df93a2a0bf1dbc76b47418cf21d0498a45e58bca59ca287c50f0c0922ee1cb837f16811da643f8768910319e435b87418ca21baa2f2c7250bca599421181b500a659a41bb8619027227bca6387410c7a4f0431d85a1117610243d091fd1102417a45dd53b039257845b547418bca5994a63842300a659a430c8741081222ecaca47418846014ca1285e52cca013c1bb813905d21d023f8c04302a51d06b1c93d30eda1fc22f2d6652cd217941eb916708660ba417284090e8253a48e3553b959654ec56e51678bca0ba4b1845e5acca59a409c84cf2ce21bc42f2916708661024b1e96750e4632f45c186e507164712b3ac4cf0de2471c90e838b0dca2c728b3c1392cca459a9e9cb970eda59d28b3c61327a61c8c65e8d8d22ce39222f2c4cf0de2184c2f28725119e21c49d1921d2cc71b9465e56618ede21b2b18c6132c625982b1ed63d0ede347aacec5a10b460dba9e9c6130c4e598cace86e519a2325c0cc93d2ab3b598c76b8e491b1a0fecace563d9a8e58f4645567597062c74b1ec6e51dad22fe38987768fe3055c2e686132c721cec3b1963d117e1b943f88ca5187601d40bf563999a258e463a53098c924c22b18d6752c6259e60e48a96acab5954971567780aa026a7d4d0a102ee3ea2acec76d2b3959ceb3496512cca59cc30c9677035a180c0278377075a59e4b3dc409276959e6392967127da184c26786f12cf21b9464b885b19a159e6b31963d23da1cec1e68da0acef013c30c84cf07ae4f0439286f10baa487435f86e5277e4862b39d6692ce606a29e9c3fb27a51d063918740a7a733449e98cbcaceb072456e5673899e0f5c39286f1243a42948e386e502f22c72b38c5bf0b9a2e0aa41c73f29053d7e0bc817d1ebd59be0e48b1cacdb0a54378566b86d60dcc0b5830cacd359943985667acaa584ab32d3672ca153a6a748b0d07122ceaa74c38b29d1598e3b7876d1b4159865a5885b172d597e1899082acbb1d343d0565b8ede1db46cd559dab3a503ab2cc59d0c09595e34086830b05595632586590dd5594e84581771f1559462118052a923189ca48564f8b7e17246f7564d83e20e54870564b897e149c37c85050f2559260fe9368ac8f1b44135564583ae28fab21c1cd26495906293907eac7f1fd40dd52a98d0a4aa2b1ed5fd0ec558e61ea96392c5d58ee99985eaac7307c44668823067d58c6309885aac5f1b941ea877eac531a249625627861a4da2b11d62307f6100c67256239b360fdc68555278e76549ab0cc61d25274a4cb1756138d021cb2b07c725238d580630e8604abf7072456a55bb8c5611bc96b516787f6459aacbc3972b754a4630e890d921a4a42acad1fd20bf06e482f551f8d56183c2208736a84716443b153ed87ae06a242dc72510b64e9a07ac0f5118d4f4e04088d7281d1a7609f87270d394c960e88a34a45f20cc1e048318ede20c253ec5310a6a29f28b3d40f0eda4cbc4184da7abf6459a4f4c3fb246520c61e78da683431c8c372942280a7014c0d089e9137a371c4df883102720534a308dbf27da2a8a418c5c50c164fec0cd922f0c6a222c43f88311a4e1cfc1bf939329da36fa917c5310a6a36bc9e38aa293d3))))) (q (q (q (ReplayFast.packedGroup 6 0x114ca128a0703962dec3a2c3ef2a4d11de0e9874508ee394a45cc3c71b312086a7685d3029a3dbc0cf819d08b200949cc947c8e8b11dc0e78adb08a6072c23b8e232a5a2e5223bc74503a6073c568839107a211dc45c84230e4a1cc48e383a9104247ca45cc74508ee074c0e781b511722f5ca248a949173114c0e781d303961d144ef842308ee47e445c8f6f2c3e059422b84592c7147e60e581d3167251245a449df8846277c55d8b730e6e0534b5a51f7a9320eaa3a2c47708a61d148fb85d724ba48f430b952d0c6e14f41c881cf0c4e06d454295c3158a47e4565525d8bae073c30c8637157a0e44a1285450c4e34ec6ee8e0b1c2647e639f815d0b92119c2ad948f272547de3a284770e4a47dc91e952d271547de0e7845323ee29fca248a90a3ef1854211926125da57ac1d481b310430b9c1ec474588ee072c59d8585a8922d2a23ed52f08fa1d1227ec44f104250a4465447789fa11dc1e8839103a606d4af88d950c220f84a3f447789fa1d340e981cf0c5a157c8fb81670ba616dc2e989fb15a2546ca7984770b0947de0e581d3171513f692e873125ea185c91e84fd0bae54b431b853d23ee0fac1c881cf036a571c54b8ac50b7e18440cc80d90fd64ea42cb963f118d47de39291f68a0f47e428351f7839e06d453995c3152e104c95983e10d7e297435591f689fb49740e5951f09f956d63089354aa3f0fac1e8839117062d2c308947fa75223448fac843085113f692e873125ea072c0e7923d140e185c3928391164e2e0c5188b4b082656d42ad86110a9606641f08b7d0fd64ea48fa8597118e1fd4a4884fd0375497697a874d0dea173c2a5853d28fe059c92e951bac3e05347b7930b293a0632a3fc1cb039e28c297ac1cf08a64bd4a3f83910396073c5ba85d70e4a35fc55e8e1301261844a119609275151fea128abca84737743558c5ea5eb072c0e784530c2a173c55e8b7524c2059cae5522b8a9a1bd2465c455119658128fcc5e70bbe4df279fc60d18db1714a8d477d84a61afa370d41302ca49722f2c5110b6d15762c686e088a7074c229408f8aba023c2eb8c6d029a133c7b786190c6e4bd43439631031a059c22985e51a4e1df46e74c6d88a631b42f28dbe88a70e4479f808f0aba175c2f2922b08a647e40a692f503521c741ec82e7271706d40e795c30b9258b28fccf3f18da391c6a394491b19114e915855d011e175c30c91f908aa3dbc0a692f52b42114ca3f872f0cc2504a8fccc6d011e186493091f8a4573cfc636855d0bca133c1d4922b0d7e4bb43988c6529ae598a976cf6f2bd60534020818aa457179479f83a90aba023c2eb86190c6e49849158f6f029a12940c54f3f899e023c30c855d0bae059c976960d18da073c79f809315953cfe0e784cf011e18642ae85d702ce4bb4b068c6d0c6e3cfc2a28aca9e7f4bb42ae808f0bae186435f84cf02ce583463687311b1a31947238e2f29ae37c4a1b86ab0c2612fc4638f3f29214bb62ae808f0bae186431b81672ba64984915cc6d23f3073c5654e77ad26318a63dc44118c531b673b808f0aba175c2f28c6d2bfe0ddc2b391410c1e16fc0b391f898db1794047855d1cee31b42eb86190c6e48ac551854d18f6349a915c5e50ace023c2ae8e77228231b42eb86190c6e2a8c2a680931b5e547c62b4e778e4e023c2ae85d70c3218dc73b922b0a9a1514ae6522b98da39dc2df962c9cef1c9c1c892ed0aba023c30c8c6d245616fc2eb86371cee547cadb8c5301262a5a73bcab10a8a39da976c55d011e1864636922b0c1e156c93095bf158a12fc54b9691286d48ae2eb86370bae2b6c2a6809307223804a8f8c7298db31b40e7922b0bca1df4693522b839e17946e74c6d839e023c2ae860f0b7e159c2eb85e502ce4504636837723f3063c09c856f266623346e78e2da752359a636c5e50aba023c30c81cf1b9e159c8a081670c1e16fc2ad85d70c6e359c3b793a9079a231c4369491027212fc0c783a518ae36f4a8f85411b5d023e04781cf1249318e2df860f0ad511c63a7847096ff1fd40ae819907e652440dd84bd16fd24962f28dc6811f023c56847698d06116a39bc5d9029a1154ae485859ede10e4ae241f990522492047c08f00a507de39f938a811f1574267808f027205340a581f70bb20254b5891d1072207e42df860f0ade21cc42185851b320f841e384288b0b183c2df856f26662334a1b8d9483f3189c7208d8b1c5a184c3b78199286e12fc46388cd10ee21fc2c2942283ef133c2ae808f0296053422e964f0e62474409c8e3d0c1e15bc99988cd2d665792047c55d0bca133c39b85d9012a51dc9cd91f925da48ac8e8873102c24294183919b06360c7c8f9910907b209340fc81f708c6023a39bc5e50aba133cb5a964f23a21da46ca83912d6e318cb478df70c1e56dc220873718d95ade39f9449275a37ea631cd532b6e34c23b4d64f23a20e447208def1a8a362cb47943718c623343558768ad6b18742e995cb2bd6059c92b81b303160f6417383a8ad67110490556b188de150caed568f874a518aae2d24d29d950de3099354a7373dbc30e85d3029a5714ad086872735462600087cd0ff91cde3558736a133462484c831f21e9474639287271c81249645a939290a312f4428455d8bca1574b4749218f821f5a435c46710d515762ae969f1729) (ReplayFast.packedGroup 6 0x1d3420487a0856709641594c5b958214bc7064c57a73a15ba627c601035506560ca81ba989b182cb254c4b829a062a622c5a128a926de38e94a692531a0c2314925872e0e5458145e9801a192c18643eb808a17a21f3c3e707d5216e41e88108afb15f4a04857e8bbb010c0fe41f98e7e07e42ee48238b7e1c9c96747ef811e2d8a390c73b27ce567a19cc0432c5102062298dcf0e42020419c9470810354b404047e98cfa1ae2390c4531b6e0204318808e8d0305741fe93ae8c731a0c340888e8673114c19c8dce8c4f05fc3f7849286730ce422986110b9a359c3b783cd2d350ce604083390c72173c3f444578d061bb219cc453039a0ce21e0c6b5112d0ce60478db682871aac62b4081878202040a1833908ae1cc4313882328ee4e7c175813902ce3514390837f072a311a411c3c101020ce40a184570e62189c3928e3d0c22208c09c924908ed208e22b873128c6208a313c725074e189c2a488228e43184423b872128d1208e35f92191bee1aac634433988a602044928e18828702042298dc681030f040a1808108ae1cc439283390bb202542a4862705d20baca3b939f028a16cc0b284b309721144b4286b9118a11f632886ec8673050c04083c108ae1cc4411885b0f0e11f499a81390316049419c447d8f0e187c29183390272052c23e946b1aea14ac6c3485b8e4a18342e283770746189c291863518da222439f93392752347a313c3a70746189c0a592f905d210c4b2448238e4a050c04083c108ae18342e2882310b618d4444888b267221fc9d48d71112a0bac627485b8f0e148c19c814b28d637c42958e2e8673187c9f7818b06721804046864f1d85208e39284570e6218342e28377074638b41d185230c4e4be4218842f1b1a24a46a34627874e0e8c30f93ef0c0206742778307214a466c95c831f221111f623b88690ab618343b79491097a3b5a19cd34d27dd02060a183c108a602042ec809527360ce4029847d28ee4e7c09c814b0b6658ac99a447d8bb21c9430685c506ee0e8c23e873f1a321dbc1e693a910da233c466813910e221fc680818c88fb176430685c529e254bc6368139087e148c9db433986720e8c0298d36867302542ec87250c1a1714a3b939f029616cc0b395db0a4618d4444888b267221fc9d484951a3502060a1860d0b8a0f044db85670e62020423e83390e4a18342e28d7f0ede0f349d4886d119a04e443f9463112a317a19cc7251ada312c3b783cd2752216c43688cd1bc204e4411840927da518c9918c9f18b60be40f88395067111f6392860d06ee0e8c1d38c4b0c4e346423e948e8c4f1c94a2493a918c6311223ec55b0c1a17143138d19189a1cfc0ae86ab08f9312e6b694491a550206392860d0b8a083c0408d7b05d21c94648962f119e21c423b81390316518c0468c4b03fa59326bdc377074635ec68b40818ab61c9430685c5010135ee392873f28921254a9c88b702724ce49f6962f192126de0a183c1253626dc9768e12936f0e8c4db8d379a6e51246bd4e2d8c6a31b4444873f26724ea468d49b7886258da3afc8d910fe1d7a0a1c3c129e6050c09c860d08a626dc23b9333119a38b24dbc4570fd3114c6df4143878253cc22b87310c3e133c392860d0b8a042c22993ef298a06a4300819f033a0f6413990a5204e00c406587d70fd2050c70a88cf136d385605288710c6a15ac29194ac936f183471641438e4a42940ba89b7136a35940a193992892216c180818b28e634946e2919b06a21e7222bc61f1ede587cad0882108ae3852a79c45300a636da44ac3951129318e35583952c1102069d48081118e233c444949110e218d42688c62a9831b4491c548f8e7e31b2996d40f265a11da415c05316e90f061e0882b17154b6e308886c90574b6c1e0860d05c60ba45a5876f079a4ea44638833033220ac58e547d8c0206ba1e0c1cd25b60f04a3e547fa57213d21e0c1390e4a0e5c6ca81990ede0f3417182e905d634146628c6907ee09640f883c1067e208c41b547da5b607341cb85cd298a3654a24947d1a9e59ec72a547d87f6549a96dd2db28e3114c5ad546d8c225a6a96dc453039a371a94dc45300a53b5e63c8ed70a464a6a917c25907ee48bc4344085a5b60212a34cd1d299a362aa14d47129e94f462df94c0a7171724ade4d779aee5a946c14acf959e2ad42208ac0a6ab51a427752f58a961bd2959c72326a933663a684130f390fae1f58cd8a4bb131429f84f2a3f31b946455167827253c273bc05d0201277e2208e770e8b1494a364485841a1d34209837288ef18448b3445388ee114c0da839113be12143a281d32baa396c5028a091c3a208439d95ef272622d49a2959f1b31225635587608e8b0e441e8874507de22548fad1f511bd2f5e2278f6e8e8b074c23b89df1ca912164ef848503a6072c5c7448588ee277c5eb84850e8a074cb454bd797ae0f4439289df08ee06d40e981cb29862e4444a874511ae172499c8b690efe113c2a493d097af277c22981d303962dca4efcbd70c2e4dfc8fc89df036a072cadc51f993be11dc5eb861726fe4d9c91e8a070e8a073c0e58a3697af277c229861926fe073c0e58a2c93bf0e4423b936713be2f5ca9681cb173a2e1c39d9393116a4d14acf8b4e97af277c22981cb29322de24efc46913bd1d161c8874493bf526423b93670722)) (q (ReplayFast.packedGroup 6 0x506e36380ab0192504e9538260a71b11048d948bd87e6522222cc5d708b11b8645e93b288b33dbc0a686e108b2504c0c6455d82724b6a1dfc76f0e4a0f441c882fb0e7e0efc2f1937d0fd6231c2c6941a877f1cfc1df938d0aba20dab6dca13129a114c5075265999e33342298bb699c32b645258c2388a62b6a610c41727f5268e4d18ce0979f02d40814bc1978230d43948c2097831c943938c22977f0a1493296bc87cf0f9c5e08bcf07be2efa5e0c3dd07ca2f02947d28f01915b66246954c93a318b44e856d79b8211046d856d582ca48b2a11d4231c410f9e1f083e68dc3186468485d7029a587c94892572bd64c2c388853d0dc1450626d954c88fb191c23e449da282374c3948dc088f3127402d84788dc318642eb8f6f23ae4a4492b949d0cc21b82a09c165282533864fb8729142d336ea6b8e5d0e5239125e1cce117860fcc66d56d382ce058c20c526f95961c9c937450f837a143ab68d5bd28821e6ab67d3cf08ed5b368d490f1044244b23afc73b0ebe27a2b65d6cb0eb61d5c8f356cba3e61d648f45689845a089c854508da24a088487348a3a11a228cb4456c986664302b63c31d2ba545ce8b98317065a430a8b9d0d5064245cab62c249254148ee204874d264648ec3ce56c38c5a10243a685b70bf61e72a17c441285d34660158669091a15a42258d190d615afe0c196be99df091467756c1852650b2b5fc03d04a2047cb3b52f3ac7a0d7497956bd8ce20a14a9856bb8c324d2ab5cc23f18ed586e2d093c0a48b170c2988831248a41fa429c2fb10a64f0aa8fc76f079e586a8d6c42d086246b2282c6f9097e1414a9540b18162547ab5bc063043102c605881c0ad6b1cfca5654898ede0bec1e69488aac305bc914408982ca0224925457da4ae15f2aadc16f038151d6293907f28ea221a966d2cd1121375636395609a27135424484489a13175c31f449b89361afa683d55b1ba933be14981fe941302ac131c6c704c5271e4e389bb14121ecc5004ced99de33b468387b319d533b63da8cec99df344c68487b719dd460621782f4a1df0a5c17b44538f66114a842c0130016027a198c18303510c66877833123020ccc18c9084a1df5ad4b5b90ef0646430ab5bc31b066a4342b5ad06320ce0c748365181866241f4190909486630cdc198831f23015ace6148c2b0f4a30b2b58cb91171e1e945c64feb95a21eac3d88ae29fa7004c005809a9f8b3fac7e9828704fa3f12b56c4ab0d7d5616017958500f55a9605692fd01be1f8c40c569b84120014130569387ae4d2a19dc40b067559863089660ad2303e42ec861f2d1f4cec994568b8272548aae5c5d30e6e2084ae55663829a5002b27c42b0755530e1a88306979b2a7c52381d315752d665ac832b063e45ea5acd08f0626421a576d4c315da2f345ac564dac9a593c837831b21a5593e1988319210d59368789097063e460ab25cf9d091a4762b24c0150036040a6eacdd51ca21ebc72f555baab637443d58dc6aab71eb4aad4dd59baa3722a08d63118d13146a088c50ac7f136c943563982964fb2b18cc710f6231cab15c3cd275d30de61b87a7186926a63d8962a933326a44cc8a01141251244a45585ab0a07d2b17d2b9258a19fc25b562d816609c2b15c7251e7d58763d88d4eac1b007c00e80130e71582e46780a51e1d58260b193628163064c0c78055007a02c2affc03f040557c60598268829f174c0a7960aabdf1c541845247833205741f981ba81cb18742af862f0336497c9a589b127de58141eb80e50992491cade8604abcb012c014810d00f5578633588450892212440555d58db209baae9d5d321a246041929178aba7574c8778313234d574e188831921c14a6e0c58193029616a42d7816525353ca60e88a848cc7079c3318f28a59f18bc0cd92ceab9b0e8c9d25329a7f64e242159328a6e74d1442f86f926e61e32ae4c6a105d20bac85580130431571e05480c4a0cb419419190e0ab8b066c0e155c388460e4469455bd8db209aaa3ac6230c1651d2852d0a5238e0cac88455b98abe158c39a55b788461eb404046818e7e0e24340555d8e9a1e8aaa0c3a3273d547e0b181c4aa3719ec98586bca98f0d5ca6340bd886a202c40788490f761f3c22480bd00f553ce014866709b6538e2468448a98f0b4411b8214a9670c1c18480150ca60872761cec31b8d4236844908d0666419236dc6db04d952b62e294e2a8d30dfca34549f8e4e51a2a47c17106dd0ace06782b2a903531c1d554778b7655726a2c5bb1a8951ce2e2964e8adb16f42b654718bb25722a35c6db2bc112062e584808e7306cc39c54698b7e55029c2c625270950be2de942ea8a31d34a4f445788ae13ba36ed4510f41131e26386dc99fb03440678cfca8ab08fc17a54098aca054a9f3c6a10e114ebe30685bb10d9198e00886628f071db43c14dd59baa1e9c6e9447588ea146a9d5cb970f4e2e529cec38711614e6e30686091c9535ee2e28d7aa6e7149cb564b31872e0dfc59840e98a8603a268ac3f71a294d36201940ea66b18349d452cf8ac252ca94dd24d0c093b0e7618daea49313d427884c50aad3b5e85f910504fe3f5a761c537154538b6306931e9b0f131428e44958e4e12526bdc6092c393516304856a9a6f0e449b94d1b8c564eaa68cc84911393406262853b29010ace1fb82b298c7) (q (ReplayFast.packedGroup 6 0x5b2417c82f0ff6491a4bccccf12f233343d88cc48b3307140e185b50c06166225dc21719d2085432a800909751af632986bc92f325ec4bc8bbba9320eb2590c4411f4125ee4bd8ccc94d70724534497b992a32741d1897b163a333c3d28cd1104a2edc535942526ce25e461d8377197a329403a813f112e4cacafd417fa65605fa535c1c914cd25ee64a8c9d0746331c3a684090f3a180c4bd8cc50e9a10243ce860327aa0e8c3d8955292f7332459093d512f525e66448979074232745359561177529ae4bc83a1074a327466687b303962c824bcca6b293225e25ddcbb90f662eea64acccf0f6633325dac3dd26a529ae4bc9367290125e66628bb5194632741d38b2112f225ee0e68bba92f30e9c590804f12f225ec94681d714d52ed63d887b5193a0e9c58f83a1009e25dc4ba8c951769322665683a707424dbc6448cc7998e334c66587a51991334e3d887ab19ad331e66394b119a5325694681d714d132262078bb5976a554c6634bb5a5e232245da8c9528923322978c7b11776073459051f7999a33143d88cce995b32b48fb8c9d074a4bc43d987ad164232740e58cd7082a2eea9b9c6190c794bc664e8b1f25e233543d48cd2a5e310549784cad993a328c3da87b3198d328e66487b719a5327e64f852b1959327e6518527193d4dbe9b3804ea5e3072c5dc52458542014493b91f981b61f8c40750efacba1d34160966a9e530b04ab24efd8d221abc44d92bb054621123f2c6970a02037c37e883d0fc939de0f280ad00961ee2718c5d3111d296e1158695091a19bc52d88449c2f013434a822b0415383e11f936e9bc31f4443e86ae9ab709440c183b09aaf00fca874d4faca65a326a3c041292d2aae01484d729c5279e26b811915552796218825321dd217e358918700f9141e7158453182e141c70f8d590272353a283cd571a8e385c2298c1702c6496c06686110f66279c4f281db158648940798de11c1e04c4233852b110e222442f93390a0d35660cd8e309aaf114c60b819b16f6076470f861927e6353e6a38e170e461ecc23b9333119a56d46c24d479a8e4d9c70f4d4788a6305c0cd81d929da2dea6a1d5eb08b934ee15f8e769a6719dc225949b03e9349ea1881aa9a3f4f54301943a99bb3ab42db4c8b87461d341b9450988ce14b428448d38df250622f3c7712a95177e3d585c50a56177ca94885f10c6221c46d86350bc21e3a2efc5c50e76179c2ef88d2989b18740a685d326512f661e4876f0e7e0e14459871d2c3e49ba59dc7230e765492542c39d23511b7677e86dc933b185c29e84ee933700fc0c5486d8f5e0fb4626446581ae356222cc6110b7a21b206bcd1f01ae349c1e4876f1336267422c84651a9e355c392845307222f640cd9499167607542e68a8528da351c9ef92f501d634eca1b88d110860f6c21445c7a6ce1cc48e3446588b2035c693899b133a18340e981d903b62f6459d8a8503364894b7894ed1a6634ec6a385c328bd116606b8d270f66355a06bc0d716760f045ec8459039a353a22ccd5908b22a1430c92611a66355c1e08bd926ce347c6a384692b5e156c30887231a76350c63d84bf292221a222cc3c117b2035c0e48b3a878311646a783c11ab21ec46ab43c181ae2cec22c8d4f08ca337464595c501ae2cec22c8d4f0b8e066ca7a80f325e234ec6a18d470c16149c31a8d590782222266ecc8b08b2353c0cd80d71676266c4ce83c51a3e35643b781d7150a03ac9ef8d47027e4eba645c0d7167611646a78465081e356c22c8d4f2d26066c22c8d4f0816103c6ad8f2919164bc46a38d3b1a3e1dc466e83db0a0a350c9a581a90be204e49af94171a65141630585270a09322e69d8d1f0ee233741eb953b1ab2322c3d391f91062491412c916d118e34ccaf8928526e650ac6a14f29881e356c68f877108b2353c0cd899b133a3ca454280e529ea4fbc6a383c5027235643d393ae9e5311646a780d703ae2cea22cc99d1336347c06b8b3b1aae173441294831ab63564b0b87a52a4e1fac1ed83f90c2233740b68d4681af5bcc31880d71a76108c7948bd902c64d8c6ad8d590f4e014c6ab40d7aa5a2a1430f80d7029a174c9948bd92dea1164b0f4f29aa5a3ca206bcd4701ae2f64a968a850c3e4dfcb7ac1d11a9d035e0b193632702356c6a780d72d271e9c6ac40d7ac3a035c6ac561d8c3e5a4a06bd3fb1a3e058c9b18d5b0ee24e046a78c8b079e4ebc09c842d01ad54b6a96899b133a34ecb0e8bd9244a058c9b1938128c2347c6998d5b1ab2353c9f687a7248a322a9fbd3f703255876b0e96f3a932353aa96c99b133a5bc4a968bd8ade3187c0cd9461035554b6a968d4f2c3b355c2e28631133626740e881d3039a2a1459d8d590c1a58740298d3b0c3e208468f8d4719b6156ca5588c7119e524425e8e14addf208439b95eaaddb0fe437c87710f2930fe289870a973f187ca3e84f4893f16dc24f819295ff294c61f81d103ae2e7c9fd8afeadd707b40f4836aadd31eac63454e38cd6538ab73c11701815a6e34b86c905465a6ab72d2bb253e49dc32188908d3716ac2cf85b30b4a1a6c12a849f0d755b8e8f8915d054644b29c7c6110e464e3ab70cae10f4e2b4a04cc09924955b7e6e687b11b9d51160b29444a8971c9c1cb944aadbb0c4c8c944599a12151c2eb87311c22053422c86612521) (ReplayFast.packedGroup 6 0x18bc21c80110c9a3dbc9fd816310b2103c3c38751009e10ac0c392c509631ccc18c4093937e275404987610962042c0ea888b1292247ca7185d92bb9222e9fa89d48963275404984b08ec3073c258c8ff096227f2049c9d5137e024c3b087670bb25774aa5476783b2238a3b0c093141e17144df87b713aa27aca8787610ece59044f147678ece549c48e476791124ce43db8609256656423b0d50f0b8a1edc21c8f6f012a2734a5786a70722249c445887f0ec21d9c393873f1329249e83f8f0f13b9024e4df89d503b257fc0498926abff538caa548e383b6238aa58d4b1123d577600f80190c5e058c9fd925b2bba1d42ad0d5a125652b362e88accabbb105c08140938bb2024caee55eb82c64e7aad0c36d27a12756ad089bf13d6275450789fd142614ac3db876f0c1a53f4444933926f956864df95a12db556d6882902304ee45b2ad0d49912ba186496780110046054ca62559383b224ba48ec1d9123956460ec8932aa97074c0ed88e6aa5b03c4a2c55298c36568283dd07b11e5549e2e891d69a47348ca199200a907075c4dd507b83ae24521e0d3710781083e2dd820ea0cb520c83d831706424192a87c439087a187cac954478c5e1584a874a6ba45229ac92d4fc5a88e569a6c4cd8911ad07be0f78fc490b3058c42c5525aba6517cb649172a8bf574c1949172a56b069495a4859803e0064a2f44dd8c26156c22085bd2922216443484dd0ef215aaa87c61f2b354cf6394933c904f209c46854e382de007c00c95b30206496aa58c1d511f152360ac948d2785526e2e083d128d9520e83d9591062a0c7c8705469849e57faa2fd3fb24b6102c0815405881210ca4e6c523280a2732a1dcadd1866034471d54379f923f8413c8ffea857342c1ef8d9aa7cf0a4c455539d857e4afa41ed14d077245da40dc83d10354e4614582b505dd1f9636187e4a6a34adc9ad5135823a123c0004d4d89b64042688c2891aad339e12596288adb1bc436586ed0c8e1a0c9ae8708880f44d42b6860d080e102c20783db08ca339c68887a71a9a517459388d7189a4ce4a558cfea4d71834b0594aa8adb15b42058d04a26b102c687512f852a5b1224ac5bf0929138631184bf10ee13822b6c40b081e3444205856d1a1a1e94687456d880e11942058d0f0ada4f0c2b6912f21131844844512fa6ce102c67f456d8816339a0bfc5bd02fe15b288cc97b0355422699794aa9ebb5624b664d89a6724e9a63fc7a52a4d2cee3d28b3a88db11b4962495f833653d245ad519211512ee17d90c0869f0d3c844817d1eb90d3e0bc81771f050d261a482e318fd0d264af913518760d0414e8207069212ec1bd834f075a44621a7c3f1192d0d2661d913507b6103c1a7837b06910d3e2d88b15193605649ce882d11b251746674349881e0f6c61d8207226a16c41a48ccf164605646c48cd5069e173441488b528990d261ed8c3b040e16c49e188d9105a0bec1a4495f85c6257c61d913512120e1c0f581e903da16c44b2820707e2447c88a910f225e0edc215912ca26b25cc61d8163125a31fc10385b1068249ac89a93c725f24454a6a9224a26b16c435f93bf226949ae0b1892d068233a4a2c51f787ea35363a18d4ca0b7236c43187449b131d0c39f8cd4995f33340478cae9a9b4f0c46c882d19a3056417d935099671c9c39f9468992b01149c84b7f827e1c9c2404a93a4d60302270c85909c129ae078841a81af526406b8ca490eb105c6a641f78b7e1c8c0fb433d858e0b14ae240d781ae327458e942503aa299a06bcca510ea209491e85b126e2035c6588c85163232d40ac833d1925035e43a8ccf26e220942d8861301ae3334a418b1d071617343f58c9690eb2edc91e887514d650940e48a6494d748f443a86310b6250940478a6a90eb18c42d88b19011e2c7a2d8c5b119a233343d28cce8b6316c464a8c9c8ebb21d44348c7a8b6347dc4128bb70b62299ca15966e8b6347dc234942526ce32bc6528cbd08821d7458e85b112f30bac35f45b192f247dc234942526ce2a4c2d891af05d64efa549c97b284e062a3aed1f7284a32949b38cbd08d232bc22085b112f20bac61d86bf277e01d4b4045b1a3ee20942d88bb90eba175c58f8a93039256bc5344a938b6247dc3ae85d7163e20945dc8979152632341c38c3b05d629aa549c5a30b4259ec204965d06e61dd416093e68ebb21748fb45b1a3ee21743ae85b123ee25e42d085a30bae2c741c5839f08ca30ecb3d8409090a0dcc3ba82110e111d762d891f7104a2edc3ab875b26ce25e4381875d08ca1d34b3d84090be62a4c9e0863d05e2168c2898373047e1cc482d475da3ee0e2ca4c8b1c8b6347dc4128bb70eba1d5c3ad9367197a156c4bc8c6308ca0e2c1c48b1d18764dfc68482eb0be6181c30b85230f3616d42d893b9188a026409c8067194a154c2b78d8910d232cc5bf8c92a86316843cd542ba93247daa0cd5af0e11505e660940a80ff16f4220852508ce01fa9f9c2b92be1142e37c850aa6a705940c9532b880a55ca978c62b0b6d4a3617d91789f4320a491a4f8d81525b9a7abc30d06dd338e0ec8b1e8dc721843aa86e299af00bca714cd38e5204fc44b837d19c5332e7c68f7305523d5a664d6891ed915262a484f2998f180c0e04cad85a655da651c3572aed322601e815292f7011422e416d8816)))) (q (q (ReplayFast.packedGroup 6 0x3a7408a804b005a1e2c23d868f2b0e5722347c68f048257fc76e82530fd11e2eaff8edd0efa1a3a199c2411dca1a3c735802d25f63b34111804d2b9220143e78333021601dc03d817708f612247518ee3008a574a199ce6b0d1e4bec7668223066600b4ae487ff257659bcaff92ef1db90cce1208ee52bfe3b7434782531cd60ccc174811d14b9090634795ff1dba39ac016833304e617f42d4894d1d3a1e2c08582dd05d23a0c0df80a904823b34111956b2b9109061208ee103722fe45f483df178d1e2e74e8e6b2bfe3b742fe85a91dd61e2c217968c8f1739acaff8edd0d1e094c17a878b1ddd3bae74e95ff1dba1a3c1298e6b022629724a6c68f2bfe3b741298e6b005a17f42fd85f90bde048c97d92dd1d9a3b8411195c90ffe4aecb378c41055a25349d08eea8d1f3b9c34795ed1cd51a3e735802d04625724403887d100a1f3c3ec866d2d020ccc13995ff1dba1a3c77293171dd652ec03d804b009a3a74766823b05a952ee23d8e832d26133c06280a91d3a048ca5d56939cd61234771847b0abe25ecb0053179cd600b433682312b92201c43e8691262d1a3e247807b0096013474e8ecd04764e7434786aea62f3bbc2b1855f0d5e4c5c2468eed1dc61a1c399568d837e3b8408981b91495572619982732b924882b37c29d058e0afc775927d1d9957b608b8e82a94b1a64a52478b8bfa17ec2fc85a50b4e16a411882231dce3b3497d95ed05820af474e8eeb0a423b840e3878b28751fa673585a50b3608c41118ee71d9a1afc34f87e9096515862b0856503d2016401285fd0bf2026c08f80ba9dd3157c2b28c8983063222199c3331dde5a04683966f2bfe3b742fd85a70f3a1e6c1628eef06665a3417782531dce499c2b68ee8ad1b17ec2d3879b0f3a0b1417956818bde166c9e054af891a52ba199d66f2bfe3b7421883331dbd59be776855f0e6159663948725197d52962b185610cf25292b20c6cb0e1158560be94aaac171d6463856018bfa17bc0d555ff8ac60cac1898ea32ca63b6aaf0c5fd0bde06baaeec5630aca0c32ae9c5f90abe17bc9aa845cab93199433a95b91dd9219e2cd96588a7311244338538ab571f5406147e582221f9237ec85b0df9569628095a3aaae203c3f180deab374a9419c888e825b1a440168231091e04b49105067865a5b726ddd0671b75564626d8f2aab1f191c3248706ab1b1364797557d8a6e3772ab7c55f2c01553e00c801f02014e1e2de9386aa97397ca97c7a91cb9549630f9354a0db41b480a91ff09b2481a4f3c48913cd145631585a50a2a181284ad1b923c20ca4909506da0da483c26b9022a0db135426d901aa0cf141c71448a395be1ea4570434b914641b41a59067065a42528b9d52522e6574aa92d6c72a4941b6451834b064a0ca483655278a663862957c6c9054649f49578260a96700a408c807a8fcb01443f249eb847a27aa3f2c2af01521f92168c36105a252ca63dc72318f5543e20393faa9c7123422554c185525a925e1c3e717850efe3d983bea95f00bcaf041a18f4a06829bac61126e905ce01d8172a95700a4ab7407f8c1e01fa2ccc40f0b3134ce01d8d329917059c64554758e9a5b42689c66f1a254cd63d89334a5930dfcb5a50e185c65722107c60b041d328e33b90e0851f0a3c96442d385a6328aa26c6cb26b5511e14b86f0a83f0d441844241848256329f2c71125c14e0eac7809299cf00fc67346db8522530205cc0b90db538562dd8e1484275bac10946278b96189a918c5f724614df636b969498af16fc62b41a18c2606829bac5bf2a5d4cf62e6944c9a6f1ecc69b532b8f664df295ec60f283d38b63d38e2ca4771844a55492587222492870c03b08991e363c6907fa6ea1422121c69f04864cacabe4fbb82f601f279fc61f0c3a118a5eac0ab251d05ce33b817303e927ae02c8f288aeb04cc2ba804502a5278620d840708410b5616a954e93bb19c491049db93ae44fcb5e49d78066136408880c493ab04dc94049cda1c6436c3aa90e093330c7c19191088aaf154cad18556932b45dc1a391aa929b18bc30285a9038124fe2938ac4924f05a4186491f83fe07f4324800b04dd24767de8fc1062e3eea481c6712a9123e680d920f050a43f247bc7dd0fa5238e0b79664911b192c9f24417882e1c0c07f86dc8ebb16fc2ad862308ce1d723c9c08f13c1024e04989ac8f0f1be41f68792867b0cf449f45938c220f4499e44ed8a4e182c2c585930c6a223495e433d83b2241a0fcc1cd12a1024e0498a0e815f103c9fc409383f20cf44ed833d015e024a0fcc33d012602bc21c8f6f012613b43c383a306ee0cf40da899911c656ac0fc48e393f25ad44ca41f983f21192276c4391ede0cf404989eb11c602bc9c184ed1205238ea4c88e3036a26640e888fe91c7197c01183a308120c3499148d5874648ea276c73b0ee2066421c843d11f22b2c2e286090f56156cb0a947513d2148c47b88d71202187c27693390e462352445c1d712911d8629387231e7d1d461269672867b25343a880930ec24d8c2da840f0f420cf45ea4859add231d23b0c0930c9a18bc42c865f03361584acd91d70e5a187c3b048598126168c9b1819b0c5e158442c861d2b352166ad2819b288e1d86011801102a619349b8865b27da1bac4eb94811346585c8e147518046197c04993710616) (ReplayFast.packedGroup 6 0xe8c5844795885e1e549fd842f05d20b94584479585ca2ea417282e9075a31c421782db29322bfc62480cf03a21e52624c2e505d22972584cb0d14ba07240eb8ba918d221742d1922881db191c32880ec960f2c1c2208b08988f02340c54c438bfe1e5c2904be18c36521a3cacc4718a22e9a0cac5190a361bdc06681950f292f460cd93de8bc3178444c4091874e02440c54bc382c6572a5dfc40727f12cf629e86170c792c0e308876d0f520e74576c73b0e464f2c9e849db86260c5c884463795da18dc4ed81d703922fda4edcaed03aa18da1fed2392b290f9e14289da87370f9c5e1839b07e20ff45f0439b9a2a2f421c1c383073642d413f8fcc87370a1413c8fe48707404c879827722bd0e061c1839b07010e66a1b827f050a42c21c0c39907022cf24e5c38d0851256e0b7841128cd24a690092ad2d5d18de576863703b2072c52446379542073452142cf859e01542898121096512e63378035089112ce059810287070e0c581839b161d0e0e1c18c43071631621c1c38307363122073c5b70bf2157c2f795f90246047c259892901ce39fca2d8ddb09e5039e07384b9008a580225cc5fd0bde39d40d540e7823e39940918e910bde18dc2fc8565031a064c02295d3139612e427992fb04a654f4740802b04462efc61d8e9904ea18cc744895b0862039c1774bbf8bfa17bc7344929896616dc2f78123023e17f42fc855f177e133c279953d0056376cb0080452ba611ec25c8e7502ea24a4734c297035d24a697d811f021624a47348e7904ee16c2494c0ab005224a4757d5ab0f9524a6014800100f224a402685b104ee3aba73ac55f2811376e14a92a32512092425c4da98cda08c49104bbf896616dc2f78123023e17f4a1f89cb8abe576cae94979809a088c03d45618d920a8c13044b3823e048c08585b70bf217bc25984ef1bb636a47958e7513960b8c17582e912f23cd42468bbf0ac237725dfd53d005639cc95f8ed504562efc61d8f3b04ee514c3428ec09ce7191cac14bbf84560a8c40449798246047c25989789397047c09185b71b5239d479595f91bb617e42f784ef096618dc73989cb091a3cd408f81231cea4bec76a8f2b006a17e42f784ef0966042c75f8f3b1dda3cdc35f821f04922efc7604eeda5f63b54a9e802b1dd63b0414a95f31dc53bae055822304ee4aba75fc10b0d323b8c7608223177e3cdc33c945305ce1aea739c1230b6e376c2fc85ef09de15842fe85ef288e06ba6d4c5b71bb6048c2fc85ef09de047c25986371d7e36a47768e73091e3cb477585610a62149471a89fb294a1462775c1230bf217bc2778eea9ddb048c2fc85ef09de135c775cdb71c32074ca8b80f318213afe17482eb0b6e376c09185f90bde13bc08f84b30c6e3bac79985b10c6638642b0953d005609dc9b58ebe9dd7047c26b8eeb1cf218cc70c4eeb891237726edc1230bf217bc277811f096618dc7488e651d1e12246d482e90de23a5426a8ddc9b5337dca8b80f31b5e074c60349cb9b52376c4e581d903a62d8c5ff946103193ba6316862b0e15202601488089dcf4cec0d44ee58c364fa2771c67f04921aea382d01b022e3e92349c0930e121a4c38242998d0a0a643f94ee1a5922c7a76fc7730eea4d5c07641718ee61d34b358c630d42086400a81711ead3b761a5965322e53b6e8ae829f22593b668e7918307724572766d0e3062a434a759ce5108ca5124613494d929a3db2751d33926693a0e2048e8318c53a760388f88890b0e842424e838746322c46a9323026627ac0c54e4b8b8a16ec7254e6b801a027a68cc1672a8125364a6912699df174c4864c6785420aa4895445788ae1bc24a6c2312151071e0b780f1038d15862b095911e6d24a676c8ec9044639e2165c2cb2be1226e6e88dcf0f4a373242fc4a5284d1fa63d6952e8cd308dc1694563a5d655e22b0c4d72b190ca63ec96e6863b55a440c431b849a080a08ac19302a500ae08a8eb30ac6159401582931dbe0c6c1228edd061a0c4476d431b8ac6159418681151d6600ac1498edf1db60454759831b063a3a8c19c8eec84171a7c33f86b880570454759856111560ca473581151d661584a198ea30056087c11a824504923b3476e8ee7009a1a543348ee3091a3eec3e492bb04160d041a282051db519a608a92511d65158619481151d663bb42b087e9043e08d412282491d9a3b7477386690eb24e8c77386951cd60134771802f091a1ac444d88a125761f3c105837d00f91fa608a85dd1d65158608a8eb30bfa17bc2b08edd0fd23b9c33f8cef03611fa675181151d66158476e824525123b8c2b483290b52166c0c685a50b360ca435384b71cd63b8c246855f02ee2d9a2b0c3291cd63a8c01581151d66157c2d4859b06ee05ec0c88561043e08d41248ecd1dce013434a86690eb2346477192a308f6217a2b0c3291cd605ec08a8eb30abe4a24771856917050ca608a8eb3285a045475982470ac20ce477687e91dba0a4c1948ede8ac3045475985fd0bde24a475187e91dba0454759803f048e157c6ab958925121a247738ee31dda15a43ac8c6704523b349ee85608fd30454759942d022a3acc3f485fd0bde24a614981b08fd300fc2af85650306054a3c5c04112511a3e336822506671a5435742418bfa515a08ad5ff1dba04547749600822b09047728e6b0666)) (q (ReplayFast.packedGroup 6 0x3702a36c3e31481519e6b491d8a8c7517ca1f936728c6519c5fc8c33186230bc5f495c1183d519e0478dcd03962e4a734d1e901461b047ab8e68a847508c8f4545fa87e517ca29d42526ce0ba417586f128a647baa2fd43f28ae47bc37882e52cda179c9fa888101463d5aa2bd36727ea59f48ec945728c6577c220945f1c01518e5ba8c1103922af2a2fc6e52bbe110406b5457a6ce0b949fa9453acfa1afc8ec91e91a9a508aa1fd43f28a6551417486f0a8a750fc8f7944705d25512a25d1a921e25b3411689eb1f39511ea158e52a87f371c5c581cb184d50aea158cc4a86f2ddc57889e916894c163728e249ba7192c98246d98db21dda5fecdd301022ff26b4d57f17e52bb63b68d6515da35a2a18d0d504ee451aa15c6e51c31505e31c898ea8131db42e04e9d9d3a07f4021818a867f07c41ca833e9c63174c92894171c614fe65ca86e516e906860d093e9a79e31ea9efc72929b22e629eed0eb062645fa60dcdaf088236da2bfc5d3183615fa9ebc4f3024e13249cc53d38e5230b29e5c175072e34a29dac3f907fe347244ac76d0ede3692370c6e11129216ea348f9c903f024c079938287cb0f9440f46fb8d92013434b82a30412216c37d49df8d5637da21dd3b515050716317843b087a024cafc80f30a421e640e247458f66394a371c9df0dc61d129daca95077e2b529d1cb3308822cd29d0c467158949162df8723247121061c288410ec548c639f83850c224912429c77110a520ee0c192308a33146441d4b0f88462c3a9c3c66719bd068e20a81a28ac709e42b1438188460e029abc66b29c50f9e05483e693af0a144eb4f0182463c028d2c61123494cde1bb945e967716fc59d4da9805a36a225cc4db0971071e20881c69a2700bc689532380ba531a959c2c702464e8205ec0290179127e2ec849e9c2b182470a52458f6656820fbc61103ed3bf61158efc8a1f18ac287485387ea214a91bc1752d3d48c60c2923093af02a44eb4ce599ca50aa8d2c7b32565416e0569244a0370aa491b45c18b8251b2691c13f289533f651a84531439306e38a8cee87cb0f741f28a709793494469140d399fa2f240698c1a8f0f1be482d87869dbf10ec21e901a8ae33b7c2b85041a34a451c1549040a62f4d9c56544998932027a977c3152d0d21b637c905b2a5513b637c84ed10d9461e0f785b0932b265488e498fa56e1bb24c5c98f13160092359c6b3230e00028edd1db21ce08948924ce587da0f8c67252eb979e16da965c01304394afe0b2808303254aae2db86a52d6d4a4e30b829b09ea13cc2a392a2a4f31044aad5239aa6a15ba8fdc6791c1d46163948e569f4309b4005820085230a44b234a6f8b42168c5374cc78f3e1dd4b164a6f998e1e72221c4430f8522b63299184903f29e41ef8a6e8b1b0bec45694c9103e16342c58fa0a3730494278452b8a562daa8c2c6590e11457e2478c9ea1ff524c07e8024a1e717ccb0d50dda16a1c2c90d50b59c9238bc37c8cfea14b21e42aa5095959607445f2419583321dc41fd8194a0ff5bb437c80d320fd423e3b8876f1c9d0cd61938335294d406e29080929f9b0fec0cc87711f99404e0e88aca9fcb42548f091b9064a0c9c87e833921390efe1ee83be9f9b0f344294b0783aa2b2a582cb0716093eee7dd8fcd21d20a1c7e84fcd85060a148044fbba03a43fc14091e291a7023c6194403880603644694cc19982566cb1492929f4b173cb2a863912512f3e02f85a50c0a14545e74f8ba7ae3d927adc1ed03ce0c627abcf9d21e208c48f44f3b84fe3e2a587c925071e0e34587439987324534a1b827721b9276e4ed917b21a60cb48cd46bd8c961af265bc3a728c5276e4ed90e30642471a64fc04d0d2a4cda2fac5f10bea02ea28cc43b087a14640494c2d8c1e4e1a5e2cc9f196e32ac2988ca086e70dccb118bc507f230b238dd5bb02a50c163308749004a0c1438d4be784d209ac009801b0ca2196410c830d06d50dceb118be6841b059c93c820d2cca0dcc09993b89e6f3cdc0bb81791ee53cde7ad817d20e53bb67768c9a9e6b3cd4839914f064644ea79acf3520ee0c548a14f35865e0c5c8384f2b8fe6192cb294eef84d609a432492aa911f505c4474ecda30a46ac18b91fa8ac702ac2b196bc916b597c45a4b5996b23b348374eed8b622ef464782fb29c93ad618b8eb49dab4294760cec1065a0cbc8374ec1a11e0cdc8714ebf8c92192c9fe826e9d3b00fc0fe4e9186120c1c32c801b04dd39fe25f92bc9ccb179c61d4c518d3e55cc6284c8b8812322a68fd4312c79345625183ea98a3059c92586be974b0dac3508c5083471d340b781a306e52b962fd955c8347347c16a81c482070154082810303464fe47e94795a7ea154a2f3c2e905ca297417282e90bce1e545728ba503a231a25d2c2e50bce2ea2572cd1529322b949fa8c710d821afc5d280a3072e3a7268ac1c929322c32584d3672932054a2f3cb090bce10b4b5d45e785d20b9473282e905ca2974584840f05ca179c42cc85918e1179e626961d1612103c1ed82e518a631a41e08c5f18ca31d468a860b0b76179a73ac653259539a60478c709ccb297463481d71619376e30085f528fd345629a8c5e98a3085c10c874d291d312602196530c964b12584c79507ae10ca0b8c17127692bfe2f993d28f2b0b94174842f0f2a) (q (ReplayFast.packedGroup 6 0x2ac054915d20a62dcc08d91e096e712bc16791e9270e47c20b9c1732cda05cc7ce9011006a028423d91ef0cde136c25c884d109e22843ed87dd04e609fc8ae929d225a2dcc8f4833384560cca5b9c67f04922a161008875808606a23eec117019505ce7ce9011006a028423d90f10cee05cc8f784170f72478423a8329882e1f748f48da9065220123eec417012e18c433c86ef22ba1f7406087d710065524111930322591f76085810d0aaa414c28992fb10e91ee608c84d72a9905ce8788f9d006a136c25c828502e6213c7ab82230fb644b47c692fb20a5093e34c824e8ed31ca4667424f849e4f322a7d62515791486123803f013e016c02a85210a6717c4a3e444d8662028a223c487088d0376065929519bd028606e9011012e18c412191e12a2e2a14050957d23de2af420b811f035259b401e90f1292e476433b954d090e47a412a867926b21a6c28f4243824a1562050c0dd202206a405091e92996476495287dd284d028604b84d92afa2af408f905301520954a7391d9006a19bc050925b01861f5c4258c5f182211340e981b91836473c174842f04863d72223c4d70cd6553209dc66709b65b6206ecf9d2022025c31880dd027647a422391e10ab2048c08581a920a6012c299969d23b114ceb368f9d091a3e7487887ef2b0a11d613986f0888f404406e813b23d23e745fb84d70a66111c8ec4417815602a420b915c82773e7401480970c6219e43778e0f22ba44b4055804d027647842ac854f0246042c27c90530542037c3ef87d51f1a09cc13b8e731dc643c209dc6790dde45747ce8097023204ec29884d71562476495290f10fde09dc62e82e7194904ee7ce81190cf2383c896804d0dde457405581e50052030c3eb87d310961f3409d91d90ed2111e0d9949682773e7421a8489088e1ee4224807b00f204ec33987ef212e47cc14a943281bb3e7480880970c6247bc5b9810b08ea47842a7812309f206a48298c4301ba136c8ec92a52cfa1f7692992ad0292192cb1340dda3d202a47ce804b0052025c06187d70fa6212c3e687dd19ae03748ec81cd254a3d5ca554c43812e3e745b9812320a618c42a784f91886136c64a91d8988702a47ce804b021600a404b80c30fae1f4c3e687dd01ba0734a55821f0d7d11d68f784d908ea47a45fbc48f1bb911d604b95170a4647bc5fb8273050a09fc878915d1dc64fcc942847497ef136404b8b73021600a406587d71006212c68991d9254a19f48788e0f0ce2508ca984b738c6215648f0811909b22af2542c4d909ae47bc6a391d89313043c82948f789b2136c8f088df894a476243ad1f11dd644b23f7cf9d21e23d5c11186791c1e44b2366d15d04fe40422d9c35326d10ebe1d78aee8a870db4995453389b2135c6e0451b8bba06a2286c22b23d1105ea9e90528823144ca3c4381ab3e237c421939685ef07acb16865b1dcd077e829810f2021071e13982f6812f1b340cd94430d9a1fbc208943f03be0e048f0819b287e071c0498875082e371c70c8e350a4a37dc91281b5012d105e32b81e903d619744c487092dc5077e366819b082250fc0ef81c7838e4f54a1543818a1a50aa0efc411287e048c208943f0d9a153c3f781b528b249c404bc47b02160e0410f80971f3a077c0be8dc883bf46240ef44118d9a1fbc0cd81b5082258d407981c30b6605bc973851b082e2fdc286c2dd16e5105e2a190530b6a16cc08584f91e4e310ca27879b225a1434028956f2cfa2dcc8ec8273202200d405480c111ee0372208c7ef082e371c70c8d951caa2b441f191cf1a16104417a82f304e62a148f085331bee514c98e91a91ca20e745c54a858fde371c6ca84171caa0f8c8e78ad11a161044179827305ea1564675847b1716514c5428e509a17371c5fb80ff28b207545c54ceb8fde105c5fb8559263a0bd25fbc41b239e339468593b519d5105e3f784171b8e38646ca8ad11a0a0f7c8e782f505e61054139846506f246a4a29847b0a662fdaa29c21f04a60944122823b23d23e74878912d0cda5524077868ea87f15548f08e1915a214a471a542b9c6a395438591f10df23412685cd9b1aaa0fc46855423844644b2938ce191cd3014c72847ef9c32594472843af8fde2db21c0c381075e46a272cca33011e28b26e4c3ab235136d613b90109b63023c5614d6993d644b26a6cb8d1cb2365c8fb8d5096ab0ed41384abba4e21812366c6cd15761b34a4c8d4d1c312aeea4c8c2691031ca48f946cda87e2d5444086cd184d22065aa943f0d9a220455d8d4d811e39425b9c6f1288e47ba55dce1d05d21bc4a1591ee91032204047950a91032aec0e48b728d9b4fd442e85a128a6515c8f786f111021b346a682e50d0a39a26a6c6f111020b94a114bf78ab247825aacb5517ee309ca1293672cfa47646088d691a9a47ba6b4d3672cce2f048f94bf797ee2d5404081cb1b62489a5fbcb551b6a35a45fb4db596aa35a46da808f1b912d565aa8cfd99fa33840ea8af699fb072c0e78cfd14652d5631b936716aa4fd4b3e946696ab2a7c9b393f52cfa476404796d6953f2d540e48a9ea87f50fca2f946326ce35a4a3f8c33183e30bc6188b0315ed51fe04081cb1b6350949b3967d23b22db45bb8441170935a6a1293672cfa36c48ec80811ad137068f7876923b136c6a1293672cfa47646d88db90882) (ReplayFast.packedGroup 6 0x12cc1948c5d1f3a16cc8f4885b225a08ac8088417005223dc829953d2dc652bc93e91d9101613a43ea91e10232030a47bc029021a248242dc5b323d212cc1948c5d1f3a0a5404b84cf046a4a2480891d92c96105c335954d0216043482982bf05e116ce259912f065312cc87883290b66414ca9e94ce8b6743c442d91e90b6644b411284b323e2025c267955710161f54808841700664c3a2d9d0f10652533c87885b30966025c15a9347016e53d2452d1e9012e133c7ce8f57021a23dc247964b09d2478242dc32921e2216ca674329a1e2025c26788a523d219b44bc915d065244b4112901113131b0c89f9530865312cc3f28f9d23e21b242d98097099e08f461d822f2352404420b86c30fa64a7c97e826120a60a74153832919d11f9604b84cf1b521f944024979a1e222948f4866d096647c4a9e9053110a44b4112955710162004a989010914b43c425991f1012e133c42d915d0d922294b719011082e504c36148a5a3e2025c26792fb20a64bf440c87e58fb21f9242dc4b321e216cc368935a8d9b212c0f084351946001c2b38129027a322484b45b3896647c404b84cf04e60a34808915d082e1b2436187d70fa6200c94f826125fa5b8c1539053239e4bec8f4866d1b5254c47ce821f045e047c96e91a8896712cc3668273285a16ca366c4b304e647c48f7885b114a1b32454c48f1df922967ce8097099e4a7489696c523d208ac808802919d6414c08680a91241216e25985b3a3de43c42b0c285202112ce8f891ef012e133c25991e9270e2294453929f109616cc42d8f9d115244b44bc915d0ac202ac8084979848e344414486890d1647cc8ec92230bba425a454c03f048e3c94793929d00b2457497e9053023e4e7415f9677013e55c40b385d90d49216e2d991f1012e133c9c388a90fb2229495d885b225a08ac4229557053a5b8c82982892be1216e04b84cf253a457480880ab005203222d9d1f1012e133c9c388a90fb243c42d9915d0fcb4044361c03325b116ce04b84cf270e229c40190f111521f6436185b3225a0894b5e90108b6743c46d48f9d012e133c11e82b52ae240440199287019208bc05491a920a60d4cb5f964c896747bc259885b202247c404b84cf005216cc1248289254112ce8f791f1012e133c8789011006612cc2d9d15d015603243e9929f25fa55e482992fb2dc512ce04b91f123de16cc7ce901104aa1a7c89684b320a61f94b3891e08967095408f8055057212cc680809f2ce250d234fc2550d3e0ad4ab947dd84aa59c22d9d0f10ce247c401690110fba44b497d85b320a64574ac08f8c8fbb00b404b84cf0446552440287d90fb916ce878802d25f608fc15a869f20a6562c7c687d710065af411686b9235219ec2d94921aaae2484061493fa57247620fec27303f9093e257824e91ef00a40548eaf2bc91e2e016956b1b511bbe04f80551311153e337914086530d5c8e7424386be16da0efc4af048505ce2a780dd8a6a55f2050c93f1579025e0b991d901ba1a0c0ef8c4302e6476406e8683202243c4377817323b2077ca7391e9014212948f080dd0f1618740208439012e19b48088033082e0ca43eb88032442089489681e900b24db2194c0c10a6a03220efc17323b2077c06e829524a1077e0b991d901ba028487890111f3a00a4341847b11ee077c08c91e10652128c33691e891ef43c4377c2770dde4572253cde12bc9077e808841721e200a406087d70fa6200c3e6929f1b5247a40ef905325f625e489641df8dde457480895e525fa087c40691f081bb05cc8ec80a108f640448f781df094e129402094e711ee037412392b897ef02ac36390970dce00c494b40dda3d247bc8f0901121e21a3c8968f251e4e0374829811f047a0afc9ce8ce92cee059c352468f844a1a3c07796bc81bb0a14019866702220f9c06e82251ad247c20efd1ef014205cc8ec901103be2fdc637c27324a12fde0b991d9202202840ef8f9d08f6025c3188bf723c2128c8f4866718de414c78091f119d6457477e912d046a4ae2675c28927e531be0b991d90d16011c8088029014211ec7c687d70f9a579410f92c497ef05cc8ec90110142077c34580471f3a00a423d811909b2032c3eb87cd258a087c11a94b3009a44b20efd0f1050a3e74014847b012e18c40ef91e1094647a47ab8da9100a1f647c690531e0254cc8f841dfa1e20a143388f9d0052046426c80dd019647c43eb88032442087c7ab867d101905ce0ef817317ee47bc62ec68518870a546ab4bf783be05cc050847b202223dc5fb91e1095e47a462182732859310e25c884d115219bc04b863108924e1c05491f11e02414a5fbcbf704e609fc6ab958922ba19248f492e920a60da6054836897ef12e442688a90cde112466f80ab015247c48ae905316e70a2463741dfa02202840b98b7323de43c40ef82772cfe45721b4c111088d077e80880a102e62dcc8f7841721e219dc01a847b012e18c422484d723c212bc25691e92cfe45745fb91f106d2414c0ef831d25f90da67928f2700aa0da410f822f044a46a4896939d057e08541ae86a486d31b247928f2703ea1ffc95d929f2d360984896829d054e08f49ce8ce9239e0da43524bf79e0227ac829912d044a5b943ff81f4889300d4947844896e743c401a847b11ee12e4142884d109e22a43ed80cb0192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337427488a52251310e35491dd1886402a4b7c4d7201513a666e84e90456478c26d90088d5b1e7c05b896e81df1a5433686ad01de54c24a6cceb12990bde0598055007a0bdcb3b4d13aade1cd261fcba3187e0a148f582af20993436ade879a97ef56f43cf421b97ee44a2076c669057a03b410d4ceb99d608941158f649a170a8c7b64ceba1d23e54111912699bb474c7c9822b22450ab666e82ad22560a7c8ad4cdda2a6472c1519120994713ac316965d0f421684b1e468d8e621a32644d127215208bc88b42ad855a0a9c8864c67abaa1e7a621c4d723a930fe87682af205d2fde7ed828521512e8e80682af1f652dce14d918696ab47748738285200d1aa635484d909aa40124bcc97922564434154903492f325e463382a3209d25e68ad82af207524fe8ef82af20911d163a288a391461ecc3d68ae2827702a4086813a91bf04ac00348a7a54a3b9495148a589b63f6a36bc6d70c3e2d5244fc27304d51e563ca9372913719fc4064885a4a22e7a40cc62f19b91fbe756925a8fd331540e88ba28fcb4fac10c47d9802609b2164d47505911d165548aa70f4a2a92251c4a30ddf1bbc72887b51cb9032e7108e190f62388a063c0c70006032a387d36725462e7a386c95f02091bf630194f48ddf1edc3a244eb8b4e17ec3cd424d849a13aa366d2b9173d1b0e3d58c388d7700a403d4669882659722d9c89b0fd2552c3d98e608a772a8c56c87b315b513aeb3981a889d33d4c7cb84db1f2513967f596e115bd12cea4c93f50145105e20b8d0e89475b7c6e344179a0a1ec468643299d76541ca818e60849f4a7cb4d411995a22b6c3d88ad8815b1a4434b9126813f448c7b684a51a8650e204bc6970dfa49f201dc3290076027c62e82950d0a3e74b6291e9012e087c1158201225a00247944097865200ec04f82952d8a47a462e8f9d012e133c80884170052093c896804d015a13a48f08119091e030cb53807a815b025c267803b013e0a5462e8f9d2d8a47a4808841723b2592c33581172a99027e194803b012e43c404f821f015a3e744f5912d044a54748f440ada1e21b2c03382231eae1fbc896869925f6490ca50409fa1e200ec1948097099e027c7ce80ad22ba404401982770d861f5c401922103ea19b48ec91e904aa12a49ac40ad80760ca4053c28d0576591a04fd0f1065200ec04b84cf00ce00b404f912d009a029c8f080ad22ba404413b86c30fca1f5c8f487cd0cf21a64a59847b0b664b7c8d440ad80760ca4146953d20a64044a2688a4814f019c878803b012e133c27491d9202219dc053915d04ee1b0c89f9548814f00ec04b901109d60ca47928f27051a54f415d934720a602dc9a888a4813f43c403383290076025c16086a12c82131404f9547043208fc8f4888522ba36d43f2409f80760ca435082c12c82025ca51853b2022414c8fd88a48077025c26791ef007647a43339011014e027c10f80ad1f3a128c278868b25123444b39827317ee4572251c329015a3e744f5912d014e00fc04f821f012e47bc80884cf024a0324081905322ba02a4150827f2af220643ec928b018e00d446f86ee815b027c10f80a7012e0ca48f7803b23d240442678029045608cc89691a905aa4a74334905322ba473c13f928b254e375204fc0a7012e0ca48f7803b23d2404433384cf015a3e744f58247007e44b434a84a309e21a2c9448d1104e6457436392cd0dce414c453811f00aa227c04f847b0d5d128e4f5912d048e0494064905302064574208c6c704fe4b32081c28905760bc2064c125058e144c9598c3f05ea103c08140ada3de00ec8f490110cce00a4056912d0192478408c915e819300ec8f480ad225a1a5404b8329202200a405384cf0192414c054810d01861f5c3e0884524ee0a748ae81bd85125102064c329012e47bc01d91e9202200a405384cf1e4a3c9c16392b3187e2dcc8ae928b0fae1f04425884519ae0a7c8ec91cf09ca139c0de87970c0902b619491ef007647a480880a7046a0b5494e905322ba02b4086813b127d029e01d91e9065243c40538f57044a35a2053c097065247bc8088033050a133cb5e88050fb21b0c064915d014e0aec386424f80ce0b04350823504324a2402491d92c96335c017884f0fa201ec08582f0807747bc19480970d324044251803b1dc6093c194821f0cfe25e48ae86991dc611ec04b84cf00524a2c3eb884b097224fa01dc4a3043e025c259912d202247bc26790f1050a088c7ce803b22ba0a6c36380ab0d861f4c94f88912af2414c14e811f05e100ee259912d094643c41118f9d012e0ca4808803323de0a14a25821f0d32133c15d8e8d0822414c921805101521aec064867d0fae00ec8ec441185763a342629319023e015420880b305ea040438784f28947025c19484b3225a404434c91ef0d9a43c433f82491dc625e48ae84a3049f3e7412784a909e1128e04b84cf009a00a425187d7251525e614482bb0dae3e82251c47b10961f3425c94b323b2128c8f046cd812e0ca4808869923de133c14280332d7a20143ec86c3019603248ae80a905763a3482985131dca478427881192a123e7201dc03b0d9924860169549100a1f3c2d9485b84a6399417a45b3809a0474aaa44b386521a6404b82c1047e086400986b90c9219fc38484c52a8e1c3429f829b05e10ca604b84cf23e2) (ReplayFast.packedGroup 6 0x27ac62e957118ee077c176828d282233b468386a11a8e328c11783572081077e1ae80a701da08f40ef832881db128c05382c11dbe07a416f835d00b203b4194435d86be0bdc08c424386ba090a346c4cf018513ae0508ad086bf1a4c1af80a700c20ca425184eb0c5a0ba41718c630d1a085c2f986030c8e263a350d0ed205e0aa48594693814e01841af84a30d421b2c16087072c820ba4369853f0de1144e81d8277205d13160179356857b306c6df40a7814e128a156c7bd0f95029e3808693055a018405382f1051a0a54a08951d082e046415e894d1d761bea053c06105ca1bc415686930d961bb43239641098a16c434284170e02046405384ad8c3e115a053c513014e12b2380c69300c20ab4174856c8d4718b43cb937c8d270ca403082db055a513416382e305be103438187010d26504435181188d271b2c0f386850d251c3609a8306895b12b46e48277021e40ea256cfdb1f66029c25646fb9baa032408d91da8d471a8c08782bc8d9b00fc962441d83361072156c061055a1b44146826f016e53d4b3f46ad802652fa16bc00d060d0ab603082ad052a0b5c25182eb26d50b5e1568061052a1ab416b84a305be0ca41228433081e581c95446ad85ae128c16f86fa85af018415682950d0a2a12156c2d706be0b5c03086ad0652128c172870d0de2105c156840f082e229408c811719121b34a7a470d8d5a1bee4bc84168d9b0154a7041918b52064235dc00f0042054a356c2d705be128a16bc2d728211aa6874900904ee455a16bc4a30d5a25344b7842f055a0b5c57f879e85af10bc76786a905ad1ab625180610cf25a1435f9315134a1944194935b0e824c6c9938e0f0be617fcb388b808d535afc0d446a39d3e40d22ccc81309711486a6e900889d3191c32487d90431131e40d901a895f240c0269586895b0a847f14473aaae203c3e7961480af015c9164319809a1aea17bccdd1f66044c7a942cb844e468a164c4a521090af67398fda843717cc963412f8be650f2065c4af2109027e30f925c80c300ec04f8061046a2dcc15a84a305ca0ca416494751a1a1a8c965826880c300ec03080cb09460ba428d40cb80c2027c01d8b73056a128c87082cb06510186097809f03d200ec251832900c2187cacc80cb05961a84abb821928a2005434586890352492456688d527d5032e160821a80c304bc01d83290946027c06582bd05961a84abb86d304321d342aa85590012005403081a902e20e8c38d4171881205c2165c62d09d62bfc34642bd85820af415f82db0dba0b2a097c09f00762dcc15a82f5025e18b40ef8ee724b21a8436982190a22002436b83190ab1077e4f58c632ae104be194803a820719fc960409f9a16077c04f82e905d6146a04fcd0b03be00ec04f82e5049209142d88119020622140654103817e402c80494dd0dca397204fc1df0d9a00ec0ef8329013e226ca088d0b01960bdc20b81a902064ae462184e90ab2155478084ad1cca16646ea8799081204ba17bc70305b60b2e2aa92891885027e68581df0076027c10f82e5048e0b7c2d883290232105c3c482cb017e032c30f959903ce06a4a7a8b9f0086180c0cf924d0d161e6c13484c726f10b2e8068fdb17463d4c37d93f31fc5027e68581df00765044194811918c6119404f861f04360bc420b8289040e1c347ed8d01022e1484644421b881a0b6c3cf92892879027e685803b03be0ca4631846502325044065821b05e2105c1448979055a081c20791291fb64ec4b0384db022e027c892421b85b6146a0efc03b16e6086c15d86d70076128c16582e505d20ca4a0881190196077c0d482f72d7e060c2cc847285ef00ec25182cb05ca086ca0880cb129a203435f888d25c219f45668cdb201d077e4b78cc903be539c3548ee2859700ec5b9947b043700ec5b984a30d5a086c17282e906520464a08841718c651ac232820705ee10bc75d82cb1992187cb3884f285ef44ac6639121056240d2165cfdb05d210bc75d8cc90352077c17b811b127d086e356803b16e616c410d8329082e2fdc1658c3e8d5b00ec251832900760b6c5b982b70d5a319a399d50d146111ce23984a1972a2e2c3d88b9288e705d40eb954486bf0bac25143198d42086403080192aee27ac0f4803b09421a8410c8061002a55dc73a958f10b21ae46b483a306a60d7c239873302a60c62346cc631a3d12863a694512d8611cc25084ab0d191b4e35082d52aee0864204874d00c61e742ff86d322a93b9e194941118c6328cac5842f1ad13b9611091a29dc742348cf4e0f885e383a097c12f27b53aee217896f0bcd383e66485e69a17128c01d4cc99a16332488b4d0b9a16088cb4490d49a173d941108f828fcb191c3f2470d8e1a25e2675c61f285132267ba8d0b1f3125be6448ceb23420884874445d88ba116c0048647043124fe49f91248d531aa48ea86a912dd37567078dd49d5b02ac2244e9fa09608948174e739f9608948044e6580563a7c1508ed09c1f383c81a829f2075383e15582a522193786189832b20f9375682391210542454a6e4d0b321520a848174ceb99d632226b4cd691b8343a47b2823321a935a66b4822d045e3e521c9c925161e0e4c5ae4d69a34208c47c14d47a3ca455c154904a99d708a411290d499bb043c08b8f5897472e8c7ed48a5a01a3f6c1518fe289d3)) (q (ReplayFast.packedGroup 6 0xc0c3d282ec860706d470982ed0eda1a943918781118e07249a2943685db07245bc42d580d6384c03682d5182e38ac5bd93711a82334c6c242d580d6384c03683c505aa186442e863d0b36168c17c82ed15e2502460a42eda6e248a492d83db0a1e1dac17642f98f4a388a176c73b0f1e235c46c9339105a0d745bc8d8319a234fa16ac10b00d61e52159c6e5204e408c0a086f280db52640368dcd00da2d6c2d99367021601b415983c527ea0b546eb87d91b890b56085806d056648dc03583c505aa370c1768bf485ab1cec085806d2b2e0ace03586311b76358c39d889b10ba066c2d185cf0382384c1ed923311b221fc65f939280db01b40ea806b0216351c16a80ed96ee186442e819b0b9e175488c8731170a2db422093df241501b60ea861900d6351c9b3863b00da141c38d8b9c80db18649b3863b140e351c03583c50e0218649b3863b1a8e01ac1c88b9d0e761bea035c61726fe11a430b923d01da18f4291853d056628c442e85b9078a0be456d8ad926ce49bc56586110ab62b1454b8ab111f623f45258397027e225c31184670ede055ca64848110d221bc2e0830306021cf43a9949110ae189c26184c1092201b4035844285f34d9c565885d0b464dc40cd88250382496cb27840b2c920c1c17c84851532334c54344859596184436295431a450be656f8397127d0ace30b80ed0c7a14f4291885d0b460f5c91e8813104a0be45ca8b9316fa2dac5a58b1d15ee0344a24846518c61bdc284886110ca215440e93b305662c342428b2685f30f14412885d0b724d9c66d950118ce07246038c1f18322fa403883970c2204fc66988972992119443782f90812215cace849326de1b02409c6170c7a14f49b3923d078a204c5ca8b93172e2df45b58b4b1706347c67c80a7164e310cad98c3e902707249b383c51a4a30bc60f8c3118660d7c4094d2581da2c0e42e85a30a77066c21681c086bf30bc61887a5186503b60768aa301da28c429d80ed051b0d7c1468453149514ee076853b10ba173c58193e101da1cc49378d24960703b45814b7f956a2acc9c78ab6960721742e78acb078a2b7456c8b0315b503b65bf8b5b01da2dfc6b5cb950f662e4a076c0ed16fe0f146b581cf15ed35ae42e93e10b9e11945ca8b9316962e0c39f838506d9351e6a38b9b0f662e726a3c7ad0f522e62076cb7f039e0f1457b885d0336168c2e781c1172a2e5c5c180ed172515c6209857086db1c8c30893d106da1bfa69bcc310f6630ba692c3ab2b86471a5bfcb7f03aa57d25f9c7ad1c092dfe91e937310ba14f42e78d2527c211940ac81d51b9a36bc6de8dbf17e61cfc3118b7e9a4b21742d1819b03820f6c2dc81d51b9a37445f98c7f1b9d347e5ca87a5172d342e71c87a51c75340e3d2924499f31cec83f46a58c221a923f6c5cd0c221fb244dc17511352d5e9f08b5708c933b63b7949a99872a7c5ca47ed827e225c3f68d22931f263c5c9496f8dca3042436c167074a063a2f0c73b0f120e444b786fb0bc236448478e331a0621b470945e18e76330cacb85e10df23832661d59719f11ab60cd86ad0032349a356c19b1a4e1ab4004801700aa1fba2f0c5cd0e76348c39385e088ef1194b4592da820f184423b856b027210fc08347419646326c3a08cc299bb00f4a9f4cc7a3ee364260dc397183532fe1cb8db897fb2ff45144caf8c4a5232542ce291cc6381c6d28cd51c9a2a144184ca38b8232fa644cad918cf07246174c43a9ae2bdc5cb8b4b170616fc1fd81990c224bba61fd6171725306e1bf8b3e96632cc46944bfd872e2a925f9c3971b991dfeb67877e97e318446914ba3893a1cc47c781172001226e6dc889b17e5290e5548aa70eda290a12bc2b504ad2e062af941694872b2c2e08a289037206c521483d907a46aa5b9c3ef28d92d861df8a7e96bf37fc6ce82fb1ef201d41738c7096af2d2c1df8b9292f325e45c94aff995e2eda576c423159b09cc1ec4a9f95ee114c5c94a85919e21c49e949a58df22df24c7c1cb185d1a762e6869c86b30d641d5497995ee023c5ba496f9bbe54e46f9482987222e5431883c5129a4f84232873f02b2367c1ee9235105220fc214494d9862023c711493f8e622a24937928d1535235639894d926ca45e23ecc7d91b6523264388c7a914b10041bf8c7e8fb331ec99988cd1ad60d72369c08117fa2fc45fa8bf30eda1b4a176c2ed093a0f6cab087d9071653445768d630c1e359244dc08f153d206e1fd8a8c90270e5c05347d9a796029c692451785da145a2a1c76d0e76150c69b47bda71e4cc47094799953a1d063b785c08e372d445b88b8927d248ea380c3910e761c0430980a70fd62d1a380c0a71c251bee5b78b87275a2de2369d3e906b91a963098e128d43072c52745bf8b7e1c8c30892388d271a949ce42ed8e760bb4a07451796c22d7c5ab876d281e4cbc1ae44579ea23cec7b942d585aa28ca1afca4f039628d21aec6112d310bb646c887f26790a3614682d583aa073c57c428d9466072c526421d839629445818a4e83bf396450e40ed87b64e3a053c6110e4616fc46440618da20a3415a84e90dd900ee01d805d8946029c07682bf00ba0b546748c630651017605380ed057e017403082e5065211f410e8c6308121d3436594a30e12145c3ce85f308ad03b6053806106be03b41ae8059047a) (ReplayFast.packedGroup 6 0x547a090c3f72a3d01fe9af8b1a80db01b4035863102420f5c412807f0b622bfa03fc12107ae01ac378806d26ce1cc41e282bd090a01fc24886e5243a21742d09373104a4d9c9fa861929320bb4ad794a914e62a5c205849285db3d047a286a509820bb457b8b4b16d60b545be42ed9e823d14352852309ba0bb490244c1983e3634717876f033212fcab642ed85da110426044dd92f6217c7d444c19bce35d425f88970ede0664b1d42ed98320bb4603407fa9322e5472e9367057a130403f8e46898356bc56d449384b245aa03fc12127ea18c40368825090a30c404781570922380403f8e3889234d9c66d4485857a0484035806d29320f14242849309222dd2249d5af1579124641293671822384c2488d7f19ee225c3b78199245d12469fa937305c6154a242c06b1c450af609083d700d61bc49b9852300da4d9c41293f529320af405f84850dca12440e484931706138c5b544938e5253645c244918e622f048104485857a02fc090806d00d64fd49b9852326ce2094a4c8e5d186212140e493f916de138c5c344858392536215ec06b29320af40e48b74881709a4ade9262857b01ac090806d104a304203fc48500fd077e38186688243077c6e6812103be52644c741df82424d9c20593730a4656bca12949900d60af424e8bf9010236dc5ad8daf03be36fc6de815710d612163a9875c857b04849b39499057a1ecc2298af717d233b460f42bd824252645ca8485293201b4035882882430af46e6936708165094036819b0c324dcc42e85a324b606ac15e949927c234a497c812107560f642488d6b16be1192248d36719b6171a15ed367081601b4a4c93e1075650940358619033644643988491093a2cc415e91b2892352649b3806d27c20eac398839109260e44a4c9367081601b49f083ab284a01ac30c819b22321cc466d8e231c8e4e34700440b88165264afb949919f912160e58d3688171864a4c806d00d64f849fa86ad07561244694840b17462a92205c19b27ea186488c94990d5a102c5c984c1090a37fa260cd3d1b02334c709440b88162b7a248c61900d601b49f0937327ea154c42e8a6f0b36168c92d850f0ee60c24a4c83ab0d5a12445988ba31545124639883910922124e39287b3238d1246a4c88d503aa24fa242c48508822c1a242c7311f0e46cc038926e88871fdc923440b83aa2e621aec4410b7a119c3714303974a318a159c6e509c108762a68d0883bf36fc09f8b5a82ff3ccc7a384db1d3103b67d18f5509b63eaa036c06d078a01ac0bf82b307ae4d9c2d88e5f2932388472e876d0c261b947228cdb17261e149e7889680db0f14035817f00da4d9ca12949901da0f5c5428e4503be2e4a076ce5f01da077c72240eda9322d745cc80ed153d077ea048e5c80db0f14036817f15c22b7ca4c8a3328124c5a0bfc06d00d60f140bf94990c324fd41eb863d26ce281c291821d0b621b14ad78d1f1a16077c7248e611b4238947018cd305aa0f0461941df8f4a0be47008e4719b6077a176c13f1cfd08769b3873110ba168c1eb93f5293201b40358631078a0874ad7953b06060bb473087250e824c1490e43039c26023caef921d178224b486e42eda6ce1cc417680a70b7e1c8c90e817927f22c72176c73b199e388cacb872727f2487210ed26f159608745718799146d087639d821d0c1e0bb405385bf263e05e446788c914550bb6acb8a34843b2b04a048a2c83bf110425f84df027e0e5c95e8285297105fe2d9936705da01ac318817f11a636ea0bfc2ed293201b40358631078a077ca1286d3140e05fc352854283bf077c565821d14850bb60cd861910ba168c0df82ed035604e407895af0baa01ac2e79119078a1cc41818dbb0b66398438587252416487c81390b509b61dfa181c5b3033621742d181c107b6173ca4c83c50606145c6e74303833621742d182ed03820f6c2e7806b078a1ef40cd861910ba168c0df81ab027203c4ad781c107b617542e7949900d61782176c85d0b46066c0e083db0baa01ac30c85cf2232526403683c515961cc43a28a4324de482c5bf8acf08824e3c6dd42d5897e149426e42b3aa9637320bfc5b3010230c2036d36729320acc0bf806d00d60f141eb889505aa0bb41818b85160653da181c0bf0dca186431e852327ea0c0c58181c918122f042714303a7be138c5b642ed963e16c465142d596ee384c6c08cd31a7a4dc460942b39cba05fea4c82ed1c9205fc17682d500da0acc391861927ea0f5c31e85b10a4602fc37284e31c050ace03682d505da2e749fa885d072e04fc34e8e090b4621cc038853b0f8e57ec61c417f85da0b54085863102fe2e24727861927ea023c3928df50e62309403886ad1f5905fe17682d500da0f140bf872307ae0acc3a0417f973a4fd4acb8397027e38242cb807102fd0bb617683030392347a181c06d10ba168c29d835e85db1cec16a806d0c620f14181885d07ae023c2d182ed06ba231c466934510fe503c1ed9229267a2bca1aec6130eda1e0c3c086e52cb10bb642e85a302160bb4a7f430385aa18c404782d50c1e1cec03683c506061db405387231a061e0446388cf268a21c4a078c7b07b64fd442e85a302f248a4577430390ba168c176959715f50bb69b8922918360f6c8d642b380d602fc15942d580d60b5417681c916f50bb616a806b078a))) (q (q (ReplayFast.packedGroup 6 0x225459d8d8a85af1fe47258e6315be368c6ae8e270e8654da101d26f0de6362454c4119ac720f5c05782db0bce0464194843308422784b0e8c4d28b2058c3988ce90696079c95c829505124b140d4934b0c9a563c09c81450c0e5b8c87f85551fca41b4709820311a6387c70e87d91c35080e3988c5b079a080c6c041198bce0b6c1eb80af127e115439896090232234c2698d950dfa38fc72b93c906961ca416b91788dfb234c39891d11a0a471c23287b9019e30aa08cd609015e0f5c49f84550bce58e43fc811910de1bf43fb81d111e11fde5268a8710ca2a6208cc7f710ae0464381485791f6074442b8bec8fef1fe439887b904070d2c392839525720a2410187f72366453c80091bf023602ac223493f87ae02bca7a81a90a2e0534398834a925b47448c28e3e88ab587c97693411ef6384422a48fb95362b2c56f8a4f10462a22478c7311782471c1ca837b17b5234e1ca837b1aa10d2e8b992f90695021e0439352912b34741bf8d9681eb03d499a488184423da242ac3952d5520be88091c1045a3e9a362c6c515b11d761ca8c7e8113322c04485d92aca2b943ae481d893e1afa40dd045206e088481947f98c161824709407396ea2e0c5b580730d562c823f5c05315791dfe29a926a875b1dfc5f68afb18562f7436183ac8eff590ca7446818392134a067c681019e20ba292c5cd0efe1cec63f87eb07f6184c52344d38ff22b4a22ac14d08aa21521d6d1f718710db617d83cd230502be40d83d7015e00ec2928e5c815f206c05785e6861f34fc6c191f71c5502be1b6830f2c3a087c0cd937108460eb4057832909a50db61b6881ba93222021b6c3d7061e58741b6881b103922061eb830f103b4dc43b294809037108c1d387b90f790db61879371043e2eec10f830f2c3a4dc41eb83ad084631343dc87310e4a47cc1e6881c861f0c3c1b682e9074632245c946fd80ba14961e68d9c861f0ba418744d380a6388a187c36d061e134ca808ada89a70e8c5ca430f90360db41d083d711020c3c9b393f50966336c39888950a4a1bf403784d28dfb0f347cd45258c3218f429193f526ce0f5c5658a5d0d8a149437e967a861f206c9b3830e91930fec63f48978c62023c44d83cd112d226e3558abd247a2ac244bc5cd0c624f143bf923d01461afc55b80751f29225654b81c917d10c3e1b683a111020c3c44a81c90b0e307a44ac58715950c3eb3c8be514820c3c5d04881903618641b683a107460f5c9b393c10c7a4fd466d8b0d16961cc4b568b6b079a1aac8f3481b86da225440d47b98f72220244ac3a310d755143e3c1cd0f8d20760298d7e90370db41d18b8b06da0e8c57b836d074658423dcc3cd00b9161e3b7881c86db0f5c1b6886b0f724fb49b38139112e161c44a881b2a09225e4f68d96912b2e645a6881b85f60f3440d47b985d21ee2440c7b11b291ee6232886b26ce1ee2439d449168a2d4491e88a50b922d0a3dcc7b9184e1ee444081c90ff11ee6440836d06ee1ee439f887291030db41bb882911022bac9648afa905320a45a448818e7e4c94439d4ad086d21ae1b6948090c32b4ca888b8c8a4b2af455886ab00ea14921b6c3d72c6e0db242ad47124990fce0e8926e86db52641b682e90f290db61eb8d9506da395c6a893c9185238fc1e6819907e61844394805d2d0d0db61b6805d079a394a1b6c37708ca0db461588231c810db639f83cd28920db460e479587ae215408c879510d62b6402e83cd10c121ae435886f986a074456f486ba73630bc432c19907e6074493794888233215c08c87b110c30744618485788ca4b24618882320252156381885517d62a6242ac46507ae06a409c8cb3212920a65c78af5167251245c6481d879a1702236d56306990b5e16b846c903701748c192f9212d204e0eb8b4c90130f3444047f9952a2b54524944915051fde636873f08c91fb69d596b08fb31cec3d294f0861f01bc3714215842e0854329830e8f8f075c52547bd80a6317a3dcc1cd29dd1e660e696448f2b2f6c0e88a868f0f0ffc63f47858e764cf23c1c73b0eda1e9439195fd27a11dfe6d88a508ed7553c9c1475d82ce18b43a692ab19151d4e3558d748e8b0fe451e4741802a39aa39ec6c10d7e4702361cc370f621b0a38dc53129f9050e0a18dae8e1714bc6de47039b3a1ec46cf470186ee26da295c52b16f91beeb6591a88de72b8454c93c3150d1b8e1cb87ec8c1f347c5c945258c1e50ba1aec52506b91a8e5b9881a81df089407742398472082a166c2cd0d450e4e10f83928da712243dc469dab862cc2053c7a5014d16fe3d285be864b0c946f0466980523e3231dc6672ab1189e03684328c4701b40d4458d878e16322f5c6151f4901ae03592928bc308ac64f420d874a08322dccc512b1516ae13f8bd48ae3104c87743058cbe0c122a6c5ab179d14ee11588088a2f0a546ed450f878e2ed2284cda10f5636721a4c2e905d60d22283c5b52da61e72270c73b0f0d11ae2de846a8163058c058446b82ba1d0c2ad862509c211aa281c1db156d138e7f68285217d13860ae855b033216f423387e70bd61fe4281924689bf29dc07f8ac889bb076c56d44c183a22b6a249c1d3186112460e98a4a890b07444784121833204820efc57103be024a221c61f1a3621ea205c41527f50bb60ec8afa857b0fcc0cc80cf0886) (ReplayFast.packedGroup 6 0x16c49e183f511b2236c46e80d510fe20b443180f90a5e125451d819b02b6057c04c950f0ab902660db8a630ace03f45108163013103f603a80fd14d1026604c8c3b06f622c20afc1550b2a06fc0e080cd0a16101a0adc0750c1216ec2bd87430b620fd406a80f90a5e18842ad93c311ba125451d852714ca187c0db8a6311d623a446c84230ace13ec2618caf0fce28840ee815502be056ca2c85d92a1e1ff404c9329053a001c61d8ce925f2177417d81f3040e429a24ac7fb02ba06640dd84ff0f7d03e607c8a66832b05740cc8851032903f697b8cce81f316c49e188d70d6a01d430485bb0e860fd406a81b703a2075c29a80f919422ecc58d8cab0bb2187c99481390ed215ba07cc0750c1216ec3a185b107ea035429a81d703a24f0c46c887f036e179c30f8495248625c44b98bb7163a03f407c85d92d1d12562d88495194d179e2d88495196115ee0db80750b62320c4b089631902297c0e88bab0af63c3c0eb85350a5e2c4c6428c87288a5a44a2c457b8b62221c9a2857b18fa52dc2e3c73b191915ee03a85b103a22eac0cd833b190e14bc9358cce8abb47dc5104537aaa201d20dbc1b71999120e1e08ccf19a6325a0dbcccf036e2edc1e080752592325a0dbc72300ea16c423d85bb036e04e464b81cd03a21d7c58e8a67196e4efa0dbc7230e7616ec304855b0c4251dc9968c5718f206dc24188688a4b32348fb8c988a2f47dc53045098aba4e2203accc500ea3274207926489a701b4a2140d78b62161c5d64075998a52649b38cbd01ae333c03685b12cb21cc44048b1519321b8c1cb80750b8e4dbc61d44c1833222f224dd25f0e7110860369636881f1864036934a8133013c04c43d78a6e53f4667439f9a0e42fa1c4c14d27110e1e3a786532ca60dc21b9cf551fae08c480f43659de23b2a1a7c40504190c9e79b8f5f04fa0d3a192d251111d0bde15d82b91dbd0ba6884921d050a409a172cc1b11a90b6e4158b9282e710e49ae809280d70ba40354089811205cc5684119864a0c9c1889062815f3b3c057837307ee142206ec9a5164d02be36196b281471824691408981ba0d92035c08900d64dc4618808915b60e1c0e48b94811302bc035808905ca4dc4051835f0d8a52640e4860e814701ac9b880a3185e01ac9b88089015e0b6c17280a30232179c2e68c33178e2fa41fc875c819f173406740a38232072404480a3023202bc035937105ca18c417b42e58812189a051c0890bce0b9408c80af00d64dc41eb84cf247a53d4301967b03922b640ba80a30d7e226c1cf88971f1201d454742f7952e2b641cb8524823301ac044863126e204641c3897882330b9408c806b07ae022416d9371247a0e1c0518b4b167a04141e682f6870f5264044411989a6022608c808900d64dc46174365aa4e37da16bce3d0b0e365208cc11901123942166c76f2c55046604481d115b10226044832907ae02bca02806a81130224035937108461fac0298e1903a23042044c06b26e2022472984c1186102260358089023202bc9b885e705ca5514399839f039a1cf208cd5cd0e6202bc66d85e7072a471a044c3d70112103c1ed94f50bee187c1da806b05b64dc408c81a902721dac166886b172e4cb45c1411987ae53d40d4806b015e573498e81190e62145c1b289da81130f5c0d4813929ea180c300806b015e0b6c9b8874d08121e8c1728ba50dae4a0c624829b0dbe022416b834baa8a1f1c39942d7ac725734a9294730a460b5c6ca905f1c790b5ea7d8c7911123a8c6c64089881202242bd886b1696417c5c142cd835215ec2278f7b173e232c3a492e28233059c2ec883b0325033e1cb8c7e80d7119408c861907ae4d2c05781190c520f5c035949926e621749fa85e708660b94259859b0b42168c16d849b07b6033c1c382cd156a0b5c53b40cf95f628d45cc8b2b019e2d3a035c0af023218a4340806b26e621749fa85e705ca12cc2cd85a10b46126c1c382cd80de3e240e486c080e71c941bf94ea80d70464035868107ae52649b393f50bce0b94259967d0d7e01cc5c9406b823201ac16694990c1d0b3608c868100d6133c166834b07122be47e68b4c8713133c91e834b05b602bc2108bef05ca179c05183890c0d0d2e5cd887315f90b361eb81a9029a1cc41eb94f5015e0b9428b834a80d70f5ca7a86030c0217f430c80af26ce0b6c313937310ba14f42d0879b059a01ac14a964126160d2a340c1190d0228c405782db0c4e4fd42f383db14e60b5c5584681a9320462269d49914610b5e10f838700ea081c0518f851ed6224c6568ce91995080e88f8f71045a42b208cc3d7040618749a582d7040618741eb934b023111569648b50881f02bc2194119881e309c08c840f0d0220a2207c40f0f32103c08c8ae8881f1f1c207811915ed103e08c932503a24b2451342d78232542a101c11907ae02bc20782db05ca0ca421983db0842587416b82030e622c0466d91c685af11546a6420385ae1fe410184d310260f34379940923ee3522379cb850efe2dda269ce291c9a1dfc6d2440f82320f5c05782db0bce10cc20786f309a6365437e88608de70f5c0578433081e1e52303cff9022e3e121f9c3f317810466172811888ab1cc48e884551aa639046cc8e5b27864dec24a4455aa2a1a9422a83cd2752469c463837f268a50346aa44559b36)) (q (ReplayFast.packedGroup 6 0x28043c98948841f170c6c74207812610e421e861f29f107ce479948312290776a6f88e71116241a0dbc65b003e01fc17b826c82db024c21c843d1339035e6b28d610882358a04cc1b920b501fe14d81ef00eb01d403f8195193a076c5348075032a32740ed807f02da026453681b727f6105452f80d714c107161e38727108106560b6809900ea4dc40ca8c8f1936035c66a419582da4dc403a9609199e06540eb8b131dc22c520cac16d26e2333c03f807514be29849648a6882db01fc03a8bb703a2299a06bd2c9199d01fe04c85b1199e01fc30e80d7029a587c2e98e310e3a05b499495cd196e57bc61d81c503ba081c0ca83db1dd9077603a860d0b6225942608960832b3dbc21c814d0329071606b807f029a05b465b8c3b0ba618749948f6f087238c404c85b1126e2ef40cad5cb040e16d41ed83c282db01fc06b8075193a074c1ec816c81af2c7406b8075039a2eda06bc07f199e026403a8bd101ae32749b88195191e326c9648cd4832b06549b88d93069225820cac19b0132024cae8897e81af01fc21183d90ec901fe03a8ccf0c1a16c465e872901ae32740ec81d3032a07740e28ae703364f8458981f302724fbc58c83d9162a4e2493585f10a4e01fa0f9c37900ea07642c68b14838b077466780d7193a32f403a81d30c1a1ca45db85d900ea07640e9819502c64f840e293c72bd6489409c837712ca16344b041dd997a333c03a80d7193a07640e986310b6207744b48baf162e25aca2c96f101e607cc64841dd997a333c394807501ae32740ec81d30b62083c0ee8ae706762c620eec5b1199e32f43948075041e035c64e81d303ba0cec30f8075193a074c66787290b620f645d6853324763854467433b83360f64a7a41dd80ea18c42d88bb128b203cc0f98c92832b026403a85b112fe25f45918bbd2de2489465a820f1951035e6678cbd0e5201d430680990b62035c0ca8c9b247649ac3b788cf0a4658ac05288710272351421f81dd1952176404a93b683bb10fc04c80750b6211040988cb526ba32ea0cac0d71d06035c6678cbd0e5201d430685b1032a07742608c9683bb1ca42ad80750c1a18842d88c81247649ac3b78199118e233c43b8871097a351426881dd19090656b048bb681af32f46678195163a4dc403a81cd01ad065665e85b1032a2c4c2c38c80832b16c403a860d06920654964873f1a462c520eec61f1c290656aa9807482db1d940d98939126e5bba0aec1b32ddd04660cd833b012605b204cc15d0232065464e85b103ba066c9a7852503ba333c3b6807501320f1408c873b066b0e5c39288b283bb01d408c81cd17721cec5d68ccf035b0e5ca56415d80ea04640eb81cd032a32742d88a3b03364d3c28b8a5e8133026465e8195193a583408c861d0f1216c40cd934f24be26c40d6881f2c0a25948fb89608233333c0ee8119162a0fec0ae807483bb0464484890b032a327404c8cbd00ea2b9c0cd934f02da2c4c58883ff162a333c0aec0f5163d04660ca8c9d013232f403a85b1189a573408c81d117562eb49e188d711ba4ce4052815d17622f5c1eb8bae82bb587c38e80750b62182c9d38cce8233026465e8f6f0872065464e95cd029a174c30e85b103ba31ac08c896114be208439b8cb71982081c61d4119832a327404c8cbd2b9a0774635815d066a29840cc85b114c24f0c46c882d0e86026465e814d2c3e187471895ef05f6214c1a683c502310cd63a18195193a026465e95cd029a3dbc2d88cb718764a2410394d512ca0dec2364207829a32dc7b784392c3e174c30e88210e6e5bbc976857d036610aca8d8f9e83bb026465e8f6f0872065464e95cd189a05342e9861d0b6224dc5d58bad147620841fa87372dde572c65b8cc125da06cc386842b2131065604c8cbd00ea108c0ec81db03a6081c0ca81dc840f026465e8207121624245738a2107b2126a103c099197a3dbc0b38439040e24dcae58a3a840f026465e861d07b20e220eecbab162625844b18bc314bd065603a8ccf0c1a1db41de88d7267206549958b1e832b01d43068099197a587c38e9320831f16ec304854281f34e3c2128b3a813301d431885b1032a077407c9459031e25d44bb809914d2333c91296f101e607ce5e2926a8133026464e81db00e903e604c8c9d032a03e403a85bb0b622ee4acf88d910fe03520eecccf013232740ca83e300ea0f249c78ce2836f327403a81d903b628820cacc99031f026464e80750b7618242a18cce81f3026464e81d300e9035639d9394813302640db8ca48133035404c80750b6203e41d18167263a176468c818f187604e40e88a690e760e54a4f40f981aa01d40e680f901aa01d42d8815b1629057e3b687270b76182446b88d90d6a4ce443f8d7b066a1e020adc73b0b761dc40cc83fb13d2235c46c88350d6a21fc6bd9393066a52d207ec61f020d03e629b80d581324dc45db40998132035464080fd0b8e03e207ec3fb07f22eac4d88c7c81f3026406a8ccf190216c4844940c81ab06dc03a85bb0c12156c31085b10e8603e427c809312e2329464b93c307ea237406a8495176e120c9128b1c81f301d42dd86090b6203e431a8887268a4f0c64b40f9836e01d4304855b0c4216c42918ca5192e32e49e1846f11ae03e41a48bb681f31dc43a181948133325c2bd874300ea16ec304855b0c42) (q (ReplayFast.packedGroup 6 0x3ce41428e9283bb01aca3d93f3085a084c942953b032a07cc3cf829b03ba0bac171826904d62f9c0cf86490cb21cd4107956e85373b2c5ac8ec9256907ce035947b27e64a14a9d806d032a56f438982e30db221e485280a103e623e2109c42d00da01ac21893f328f6276c0f98328841f2c2c75e41dd80da21e485284e5014207740878fce83e701ac0ca8c6317ee1b7417182df08ca50442aa80a106f607c486c41eda19243ec18b90d883d30a644cd92a883bb01ac0ca953b20ae3ed41429031032f3bbc16f891e8143028427585290a5e3862050ce35014214d4705415f80da5042037ce5d079e3672010c01124be4d24b02400f80de003c4e0800f00de065c0ee806f001e00844898397032e079c0f689c51ef61c940e6893d03e627249b483c527c50086037800f032e1984327802103d21cbc9fd83db2c3e26d44e2815f139207ce9f089a12592264a0afc15f281d07a6037800f03ba065a010c00f00de065c01081dd8f622712010c06f001e24f40cb80810909007630685c50a85005eb0f8aca801f26ac5088213001e083c23283bf1419003e109819703ba076414d83c9001e0de41df8a1923ea4f0a007c213032e076414d800f126a03d4495400f8426058c037819703ba076414d865d0cae0074ad98f7b0e0e587c00780170e4a1ca44fa401783d607a48b891390546487a007c00f01ea005a00eca6b03e5005ead9898c801f0084007801d002e267cad9898a85370f6c1ee83df07c60a6c9fd89348537083c4878c211301084e4a581d3032d07ce0ed88ec83bb065c3da87b71429065e0cb81f303ba28141098947041e269c4cb83bf13fd084e502845313fd083e3a681e903da10540b7837483bb065c036949903e601bc0f381ed1ef607748b983ab2932083c0e58212841f526432793e1120a0754472922b25ea24a20f9c06f13725264036936703b9065e037819713790776330864f0e6a1aec7ad4197832e07740f9840f041e0a6ca4c89048537253c0678952841f072c10742139256114c498420f832e07cc0e7820f2b6e2832107d49911c1081e3d683c7070107e603681ae83e701bc0cb840f12ae27240e59499126907760cb806d00de07b41ed81dd139226cc28783e1133e55844ab41dd80de07744d083f507f20fec4c989872b6624f20eec3ed07de0fa41f18983127656cc4c8419780de26e450581dd141601bc4dc8197140a0f443d4876d085220fc9a2878f13fd07761f189a6836f2664a4a906e832f0e444ff4173a38a0c4c882406f9ef600440f3806f086207b432e8021085a003c00e864f0cc2084c035819503d61bb47ef838307320d0c18b831313220ee485e406f8cc2079c010800f0c9e07b40379367161212c2037c06b032a07ac0f681b703e619740f3864f00de05cc0cb90c304f21bb41d9406f80de260c02e81eb03d23b6c04941b783ba01ac0ca81b703e70f541e589ae83bb19840f3864f03da10bc8b993670e6906de0f381ed00ba43c48c18313085e46a2037c1b700d606540f3800f03d2005c17182df11de25640f890e521520d1c4c896eb0746244404d806f1ec906de0f581ed00d606540f381e922fa44f488890c3053e07c44c182df12b1065e0b9806b032a0f2c0f38021001e0ee4872831f01262c24848417380d606541e581eb03ce008400781ed227a42cc18f90751db22c2402e416d8c8e2f4a04ec01103d652f2049c05d239d008e14090b8803f004403684d30352052c9264019a786235c41a83f500d606541e582fb00320eec0cb8259177d00661e5885280230064008809d08723dbc4ae801f296226ea00fc09d08723dbc00c8767013a10e47b78019002241ea00cc019002205b404e809308723dbc8eb895d0b4658d417b4019813a10e4049935d12ba54a400881f3013a10e4049935d12ba54a43b389fc80230044035816d013a25741038967053500460358195036e05b404e84391ede475c2e88011040e006448389191f8a246c107888926725a8a00cc207002202748eb85a300d6065400c88892672027421c8f6f0c6207340ee81b702da024c0b996352d46251200cc09d23ae17442d18093039a075c00c88f52c6a250a00cc011013a475c2d1816d01261c6c47f81732c6a2512008c09d23ae10e47b789330b46024c0088023003e00640eb89012c6a07344aa41b7813a257450084391ede24bc0db89c303f2081e04e91d70b46187432d865f26c61ddc96741b7813a10e44ae8a011ede564a0b6d5ad26ce02760b6809d14261ecc507409d9346024c10395af2932004400c86192b7e027432686550d6e05b432f872d087248647d6920b091a0cec47a416d9426268c0db89e302da081a0dbc4cf040e01b432680110cb61bac19e89bf00d606dc16f8200867b133c4df864d0cb61bac103806d0cbe1cb400f806b032a56a413691ed22d609ec8104207867a26fc509865b067a193410386eb13fa283c2e28349138e197c396843913e6268c4f1920b243a135431a888926720d32103d5a70dbe27f419e89c7002210f430f820726aa148c4d1838913ee285c4e18e15119e163a1c4c33d138e27f41a485c50c6a222499c89bf142627cc1a6d1a513590d26304860d13f10cf6035865b0c9a1bb450995ad12ce56a432f864d0e5a268c90e42f785ee0a6a19dc1d512310bde17b808106790bde9a189508537) (ReplayFast.packedGroup 6 0xeb6008800f0437187c9eb40bb873e01ac218803f085a01b41718c4503160f5c0b08165075a0096008800f0bfe180c10d812f0246011401295bd01750f5e171806d085a00fc218839f031631149cf81930b3616742e983d70be6180c097925d008a1184323887b0f420ca21ebc06d07590ef610d83ad8f3a0ca21cfc43102010e2625189da870342ac03f437b924a2c3c62c436586ca3c521bcc36f1d723c4c1908ef286df0dbc75a8ec486df0c4c1968efe86d73c5476583131e0d0d96765832d1e990d36683839f22123f5c87b90fd1ed202ac33986d286130cb490590271f5a484c8b8867701561b4a0f4c06d1259057e0af900106423fba0afc313065a3fca080c10100d611f46e9803f032a10b41a6961306de0a3c9b58685053208d433181e905be0bac44186cb0d9e1e7c30f81df03560c240cd836b00da057c1d6950b2c1e01b4a858365086d0dbe0358dd3069a584c08089db2ca63b521a6c10100d6374c01f861b069a0c2c486806b24a215cc76a436584b22c921a6c03f0c3604040358dd3032a0a640d2834d0aee594c4ed434d8c722e0437686d106c90cf680f910104ee45a2185c61b25c6160a184c61f0387577455d415f8c3e00ac30292b524e63cd2080c06b1ba6065403692e302be07c40e1833b0202504416f841704b205ae0b5914f0626450a0b5c32d064244ea080c01100da00fc035861f032a057c0f883290c5a374c23e800f06125774939830d2ca64dc46319451256e005400d816b2cae1a0ca0882df0ada1c24080924306163a0c2ed430b80da0ca4b3d85ff18c600fcb61851109dd070e035819502be07c4036829105be50420afc30b00da0ca40358dd303860cf40af8290867b0c2c0e1806d065201ac6e992e3032a0cec19e8259082e057e16f857102be0dec232433da17a0c5c19790af2ca64182185c01100da0ca40358dd325c611f40ca800f25520a3c3428299001a1bb4a28936106161b2c3cf8f35081a0cec12c8416838701ac6e98195038610b486f833d2162435c0368329067609641dc8417218215c4501433d80d651ea0e1c297069a10b419e90d721621b44a9e86db26224d6c81681c3139a06e4617434d80da128c871433d885a438c86b82a7067a0b7c871829708fa374c036931525c60ca44e6857108ca0c2425d8d9c867b01b420b4307805a088c257420384060c1c1138880860f3e4411190e2842710b4035819504260bde17b82751b690bde878827b1fad065e0cb90f11fae0a1c8824197832e15848f741978506065a109c42d00d606540d1cfed217e0a048ae41978502408a057d0f90502405a01fc0af007e05e60358196807f05e40ba803f086201ac05796c50346065410982f726e249ec23282fb06fa45d48bd926722f10bde0d1806d05ed05e60d1806b032a00fc21880af2d8a5b04216925100da511c9fc8e9d1ede4fec85b82eb07e61564044916304fe406201fc011034602bc007806b032a22aca19940b0016003404893f92a7602bc0d1806b115650cca05803f00d6065421882df1dde3cdc13f817908ae05dc7de417982f205f47a741a3802202bc03581a32866502c00588ab001e0034048803f2a76065493f84311ebe10b411a82df05d60dac7778307067a3df408b8ff0867b0dac19e8b2f2806265219ec2fb107a2cd418a80bf1f7d0c1e5118a250e56289a14dc48d0a75068ea9d80af03460a6c183806d00d60cf493d833b08ca586417d8cdb23250cf603683290e9a0f0a183c29b034601ac057953b00da10ac0b4927b08120ca214dc0af034654ec0358f2b0bba01b419d8431085a08d416f8ecd06d6105c1f8846483bb12342f041a380d602bca9d81a3086247120b4c16903ba45dc19191c283bb05a419783152325068e0d1921d286649fc85183152329068e197831721463cac8ca4169a142420c18b908a81331a5404c40af83ba01ac05793ff00d606540ee80af1d220c1c0d181f11d7e4a14a9d800f00da4fcca3d82df05c605a414d430780d610149ff41df8bda17dc0d541a383ba01ac0578e912a76068c7eb910521ea10c49f9947b21c616248199107021e06e415881df043e0e545f382e31499077e035819512de2ea416f8bca834701ac00780af03ba3a4475f81f302d3077ca3a40af83ba54ec036806b032a10c41cc834d1dae02bc10f839506f611940f981a31d0605c4171950a815f01ac0ca953b1dae10b41c1806d28220b7c19e8307140605a4057433d80da504416f833d2a7601b403581950652105c9b88e8304b20bdc85d434d80d60654218839900da0cb4195836f069a27541bad3d90e610dbe008800f00d6065494192f92ca60ba4325865328a20ca21a6d07704ee3f021a4d06120d609fc7dc4347a20609fc7ea41dd80d60654a9d81dd1fbe10c41cc83131dae0c5c18a842d07060d0c19e83b920c242f4398953b217601b4232814d26e20bda19ec06d06771c0c6ca42f780d60654a2393f9039a0a7e4b78c308427580c6bf420f841e0c7c195951904f244ea107c8b504f241cc189907083e701b419441dd886210b410981f300d60654a9d81dd28f64fcc0f8842d250a01b43cf820f05be0b8c14dc879214a028442c88f8841f01ac942842d03ba4fcca3d820f042609a413580b70c921964689420f8b5e16b41b7862b2a7601b403581951d162c2c17190a50142))))) (q (q (q (ReplayFast.packedGroup 6 0xb5cae68e3d1b2a4dc461380e51caa48ec463934513d23942072c2d7011a3a0c232408d811a0b5c0358195078a365417d833d1a0a0fc412c83bb106e20b40728b8b2a263942072c2d71ca63654035819501ca2b4419e8d05057a309c21693fa867b394c16b8d9506820a7419e8b8b2a1e3aca19ec2d71b2a039472989fb02ea334c71e81192a8903961a08e5305ae00945c5808d007e36546698e3d01ca3aca046c08d0682394c7598d94811b0b5c211819b29ea3864046805d1cd1023616b8e5300d6023216bc2d708ca394c6e38e51077e365216bce531b8e0dfc16b93e11ca90b5e6e38e5306fe0b5c19e8b8a85af371c6ca87891a0e394c4fd81cb23ee0b5c6138465033605bc1ae802127b10d761ae8dc686ff309c2298e5086bb0754568433d9b2a4fec1ed8dc7040e394219ac3cb07aa367a053c06b032a11941ea837f014d0cc67e982e482d705ac85790bd062e42c2127d2bb049d0c3e113927c82bb01748f740e5801e0392008c01102b90c2e008849a85f300446af40b1802202c217bc01126350ba6008881885cb00443f7409180220242148c01112b50a3e00893f685070044b78427980224892072c01101c909ae00895ca843b004427e421b8022232a0f8c0112c0905960088738828b0044a3040dd80224e62051c0112675006e008924c8017004406e81450e7600943d5800b0c3e066c9b8934b03560f1409c92f9001e039400d94db014616fc9f18397166d028e59f80a31a95006e012948100360b943d5873b0146331a00dc3c5004a16fc00d92c9168d006e03581590329002e06e81450f5605140b2800b003607be1cf81a380d606540d0d5b51dae09e4271401b82ca187c0359251003613d430093ef05d6177200dc06b24a20a649b581011ba60c2c027400b8c3e01ac942800b24a20a3c27a400b82ca00440359285001e00940ca82e305d610b42188269052256f45f380130016006c0cf8bef2842054c75e956e82cb01aca7a819f034205941718268834306a4b34888482cb01ac0ca82f70345056639d8158828b01bc01281451cb62e744608011034200940a28b9d143601bc72d80e526e2393c69a80a2828b00440378145004a282c0b280e522350686037832882cb009403781451722596c03581951b360f3c72183290b8105160a2802516a201ac0ca8455266a2d04463937110662bf409082e3165905160e680110f6200940078c3301ca4dc439894810e4a22ec8e340dd80de009406e8e1f028a305c5bd93711a821cfc71581ad1b0905160378e1f004a07345bd40dd80de059470e814501ba01bc0b28e1d0f5605149b8830e82cb05142e6806f02ca06846079371136234e467a838b0f0d06862e68397119235f20b2c06b032a1cec0a281598eda0f5419a4145804a2dd206ec1cd182902361ea819480df103ca1284690c6201bc6038e031bfe377404787a51c0101be9b3806d284a11a4b3e80dd00d60654378806f0119037606e81590a464dca06ec06b032a18c49b38469081e051406e8e611c4625341ae86f905c6343a0acc06b032a18c49b38469081e051406e80250d4a1c8c0ac8e2516ea1cec17c8d2282b312fc61684410dca50720a2ce471c2639243d2814481bb4d9c01280dd2b5e38bc71d8b7d1c6e189439d8165183235641e0813902b20e2ca6b848082cb11a4ad78e0b1c6e18c4685808e828b023c60f81a118650376a1295af1bcd023672e8e211c8a110437291d4810703745cb4061a7864cbc418402580c20e9c0124061810601846384083810600941d1846481070184041949918d1020e007808300c218c4632808d175258c44118c52811b004403084232c125bc442c87bc81070044410803f02b90096008806b010605340a5800f004a023492694f50de20b8c1758e9d00fe09ac32486590e6a3b72046c083029a1cc4009802500d60b8c17582691d3a01fc6e98edc804b020c0a6806100d6065403680250026059495f859b0b3a168439882e305d6040413485dd103a50441cc833d2c160ba2012c0110106003c99d81a7034a052c0a6814500d60b8c01f8101004a13242a4886726aa049494d40838022311c0c58083035200fc007942080c35264030808d007601ac0ca83cb0675018610d808d05c6087c03081ef074600ec7ce8f251e4e175c10e963d0d7e143489641ef80c2086c046821f00d6065474e81ef03e23702030c1ef0506086c046806b032a0cc403043ad8ea63672198c21f032f01ac28d4061843e0dcc17b819705023da485f822b00c242b20f7c21f2cea01acb62808d05c60654198826b03dd0cc6035935a8507087c0358195203e0a1c140921726d6440210dc08d0662086a057c0af16a909b6035942c84370254092808d00d60654684821b285a087c35f81971f760174057863313be394210dc1251a120234219806b18ba02ec10d84ad00d6065436882131fce0174319833b079e394a10dc08d0a6502ee03586f0815f02bc14182871f9d0236171821f00d610c474e80bb011a087c10185b901d720bc075822f04623e42075d3bd21c5023621881010022047c092800f007e086c008803f237201ac218821f1d3a02ec007842d011a03ac08f809505c6065400d8161118651bc23082e90c8e19245e0957304da206c0dc8382817710c401f842d00da0e7c05d8125023e0eb41de81452771) (ReplayFast.packedGroup 6 0x2c5cb84090e9a2e4c0aa808d16960f3c02983a107862c3409c8725266a209c19f405380e228c40058b9702aa128421182db1696187c5c9808d0b8a2e54306874d0c5a248c0298101013e1c9499a88cf014a21c431a85230a56041c10e8b8280a72e540388a3102aa128421182db00a62d2a079c409042210ca038c1d1011a01c4079846502ab002c5cb967b0233180c2f981f881e72e4c2c28b9480e3073c5ad400b80162d6c038827915ed03c60e9808c80e32d2c0058b5b02321ebc0cd8071037e05540b784650e864f0c46c882d246901c60388b750232002c5ad87af07c61dc40798b7d0a0a2c9c078828281e704640058b5b01e60a0a038c0710233103c046407183360464232807100162d6c3d78771078e4fbc09c93af172904660058b5b0f5e1e241a087432786236441681188507076c5184119a46a076c0aa8a6b1461002e5ca8789003e18343d3806b16960f3c00584652786235c99c931f106a0fd449187291f9a0bec5c18af70776046412c8b2680174dc40058af680a701ac1e794f505c6067c59380e504b24572005cb930f1209e45ad801f0c624eac02981d1003e002c51842799726108c3d681cf010228c2038c071011a52649b38b8280e31e241eb89f11706391c0b387a707b2307c9b895b31b7e076c565828304f258d40388e4487b3391c72284531b7e009480943d787b257340b3800f04d60f5c26e8dce87af1e240b3800f04d618c4ae68d072c3e3dbc34385d3029a18742af8cef290a1c441eb862f03365164ad992ea87af57341f08167001e09ac31883ed070200741eb43edac3e1c7471688cd10fe57343188bd72a424e941bb94a717f50f861e683d11acd0f665ca83d916b600745c943d9972a4dc457b8b4b07f603d45c943d783a630ba1c0cdb700a63732139c27307010c9613992d080eb09cc192406b80d601d21eac27309d10f2e1398bf6877b09cc68643a784e62f221d1c2731d7d0e761398f2a872f09cc1fe438b84e64fca1bfc2730bb90d7e1398d5686bb09ccb62434f84e622aa19ec2732ba902e613980b8860709ccb3442f384e65622178c27328f50bbe139936a85cf09cca1942dd84e64ffa16cc2730fe50b5e13992e8857b09cc94442b384e64a1214fc27324fd08161398204852f09cc93d429584e64952149c29500e90a2e14b807485130a4c03a426f851201d2134c28b00e907fe13981fe840309cc100419584e60bba0abc27305e10396139826881a309cc17940a785ba01d2047c27304dd021e173807481070b6403a407382de11c2037c01f0b6601ba038ce491be2384c67f84e11c5d01be00f808d00de2b6c72e8469081e2532037c06f00e601c4040840f186501ce6e69499081e263a038c071010252642078af680e31ceca128469010201c42078c0717f230441ce938a80e34d9c2078c1e80df2a8c56e8ad929321cec518839d15b233849b38d5922ce2b2a00fc08d00d60654037801f15ba1b1456c8adb00e228c421080a7159501c656d808d15b201c437a8acb0e762fc2038c08d15b601c491e8ab115b21db4035819500da148c29e8ac508ce103c525840314e601cc54b85cd011a01b41e783fb1e2e0392039c5cd00d606542028465152e4e141e78f2280e3023456c8abd011e01862078a4a803f023400f94990c1e103c0e4835e803f023430c801f00c201c49bf8af7172e2e541e08d59169604e40394071985e4e045c9406180d6065403880831cba30bc72f8e21078201846ce408380d601c40ca840f18620a7c6198c11072e184c03581950f06307c37a85230f0a1c9423f88b680e348f40388dff180e380470183c11ab204e40398d7480e348f403893730a7a020c2078c31186630641cb85cb0eda1c94370889917521be416f8bc68107172c0ba861900de01ac0ca806d1cba30bc72f8e3707821ab42338d9d079e39c4657401f8392023400f86f51a1201ac0ca8b93172e03445ca401f836a02340ab808f03920acc0418b951422388c2eb84210a7a38e466d86e118e60e9c043801e810706d40468157011e0724159806f00da0b5c29e8083172e108472487231c7606d4a1d806b032a1cc41ea86e120a231d416f81048107020c31140d197062d2c3088723079e27a499786fe810704e439d876d0b9201bc035819500da1c941ea8459114a119415e842116fa0344370878d161a0b7c04142bd836a2e0c717873101a21b848288c65069e0412159c08d00d6065415982d70a8e2dac70184211be2029e053861105790b5e046806b032a25e471284210d4a384c05382bdaa4604e41ea8d028567388c2a38e0082af397472f8d9d0eda148c0358195033207245c984211c8a156c30881571bfe151c2a08e211c6e02fc1594157884239140358195079e1db42de84770c22175c1fd876d267e11ac46b8e372672534c4188e2081cb1cec312808d011e055c4f48abd11b214f49d087e6811b0c0c0728b8b05ae02341e08c2702ae0af4729806b032a108c72880531c3236540cc833d1a0a04841fb88390ff606ec06680d91c6a027c29f856d1b0d0cf618182e305ad0c0e07282d7011a0f04aa242bd81ca023416b83c12a8a0b5c0468465065201ac72981951b2a0f3c02e8431042310243a6879d0ee617cc01f8d4f0c0617ec631862d020259ac1718303013e084443d40e581ca0ca4729808d08ca)) (q (ReplayFast.packedGroup 6 0xc541a28ea088e3157c08292a31dee39b477c84db091a2d8a237c55f020a4a8c2378471027e0c549d18ef688e3157c08292a31d4e3aa473384db091a34aa237c55f020a4a8c7478e7d027e4e8a01cc4350072131473b8846836b578412282890bde17f40da444388863c7413f8e8887f33a5c1438f42820b04141fc846d98de0a221fcc1050abe516c2fe94f4871b0fe478c838d1d110fe62d385a906e211b4237877b08ee0fe474284711d0111de77b8ed308e30edc1a28d2088df3cc41fc8e9688db3a1c1fc8f0a88c3169c2d483711e623c2c77b8ed31e5a1dec1a287591ab908a678c8f211e123c6c7448ed109b61d641148c60888709f413d8e9487f300d426d85ab09710e56744877b1d2d0e3633784db1d590d1e73e8e9706463a12140c3f9093904162fe85ef020a5b040d74105820a010c2d2859b096e0924b1741058b4a166c08284b706ba09d61448240820b17f42f780d3ad8206c2011c023020a09d41ca80d30a421d6ca184275820a0d1c3ad80d304ea09ec1404347868e09ec1c64281850240a21a3c3471fed10f68d1827f1fed067e269819f01c9022629180a1248202221f1c87504010e9e8d18229225101962cf85a300c908ce8f18f970466468a1cac51304e90e4e318801e87131e84879879e80471aa4011827b07110e368588fe10502451a057c55324da02ba13acfb11f5e09d47d9438984ea3f421b7c06d00fd0be617c836f050e09ec6d3437b874e01aa1b7c36f1fc209f47ff436f86de09f480e875b20450dbe7f4875b1fd90d1e7f082751f910be637d96cb23421d548d3402380463fa214ac1fd03fe003497242858f5e13b213bc2771311056e3d5815a81ab1eb406a42578f4a21520cbc245032d041e0178106840f0f8c10341ed8f4a1e120c8c7190db105ae00788c481b33ba422140d381a62b1c52680d914e9057e92087410a3103be232837d001502c677d83151d55026e7fa83151f8501c62cd8190804b1184012831701360ddc0b5846d068d0096038809b21a24cdc1bb9065001e03bc216802521a20ddc99b89db0eae01b423690cd0ef22e6472b837d039a35749b88c34804b00940c280b12c3e0f020a5c39306f503be0778acd266d032e0ed8b8c81732ff41c88a3280e303bc05c809b1ec607b499b837720ca05f4815815f021a02a401490d104ae11b48668fdf050a52ac3e587d50186133c06584db219601c486387590296350c23d86b2850b087c1139391214d095e012800a83db3d8c99b837702fa40ac0af810d03da095c21695c5218a292a12bc37702be02a423680d1038e43347ef82b50576087c06590a711ee433a0f6cf6306ee057c08680a900524cdc865823329561f2c3ea80c3099e07b401f80d104ae071a05cc0ef03da02cc99b837720ca0dbc15c80b9052a4ad20f6c37708da3f7a0a3c7d50cd103be1bb933700d60e22065d065099e136c26c90c7192a07b204dc37702be00cc99b82850516419c189832d20ca0dbc134816b01560e3481f809b01963dfc116956b1205032e0358313065a047c0658255047a2a8c21e9113072203ba065c11f007a0c4c19696770302061434991130442297204dc313065a01b4007810b034a069c08d8117231e3dfc01e80550136028c0a38181030a4acc8cb83950d2655d406582f8872b087c11e85630546444a04dc313065a026c6938255047a0be623d843d0d1e444a0a3c10b0d8e058c08d8117231e3dfc0c28147043e08843499112828f00f4b1f92872316133c42f84a5028e0be42a8438d8516419c08780ab006619c40358423071a0e546e6428586260cb41bb815f050a11b48c9446188c20cb41898f0288c33b1c18b8eb682bf057c230446da2e60a2c566810122e511ae566828a88cf05bc386421586c20852230cfc7062e3f5222cc487006a19ac26b853888ab1ffca9840738c5e01ca21ec313065a464221cc5770e6110dea00873087fb0ff451c442b8a62149c6004429a202427c19b9218884755ac9104421a83e249a20ac3530429101e2e987308807100c2038321228a3fd47c08eeb2229101e8b8902722723bac7d64403a3320c8490f43ff83b202321fec2e514ad0fe60ed926e87ef57747828ec906423d2a1bcd5dd06f10a3e0a580a32daa0a3a1f9c7172ca50fbe31585e4871301b41c441b7836e434c1f7919a87db0fb487d90c9064641a21f6c3ed231e0c7c84d43cf80da0f3a1f8d0fd24260cdc84e43ef866e421a1f6c321066e42021f0c3ed07c23b0a1f6c08d0a6a2a8a1f0c08d07c234046db43e18e162a8a1ecc01d15b10f5e0368ba705ca31521e7c06b09450f0e0368a4905ca2a821e0c3f303d10eee5a98a2b03b62da21d0c08d039a002a19fd14b237609fc7fe4333878a598217dc71d2c3e07a2174c2e70341005e00b8a2685cb074c036808c85b7184498f4283a612023a0a8c1510abe07c4172805f05d109e6b108aca843b1c74b0f83f284231c74b0f8bc083f3199c19941dd8cde1ba20dac37f0355055662784f4820f19ac0ee40539fea3f0c1919026801701c40358b5b172a014c57b800b16ae2e5a038cb9500a62bdc038806d011a041c5ad83c116964b245c9410795da01c60298af7081e00ec0388b95079e2d2a04fc1db011901c65ca806b07a22d6a029c05316b606d466140539696014c2328b9328922e52029c06b172a) (q (ReplayFast.packedGroup 6 0x367ec8235069e0dfc0ff81fd20023ef4325800d06460c347f7404f8056029401784350cce0e640f18695009a296c0488e17068202ec7f086c704b60a5c0278fee817700ac052822b091a008c0fc40a58732029413f8287229211b48a340a587323fec7f0846d04fa10f2048c81110fa12340fc402b873245347ff81e504f602ac8d196c108da115c8d8848d005210d4335802b23864f9c173821f046a422c88e804d0122202c05e8849027a1312048c04d0d2a079470b8845068209741029177009f0bf417f87c2805709ec8d1846d236219ac38e802b06fe07fc0fe85e902d100ae246843503ca087c11a911d0d2a008c35887270e3e131442392bb0c8a09744224023891a227445088490f9e335c05f83188037006c035802306f6013c1bf86228047008c00d806b00da10bc1c49367009e01fc03282bb0b421d2c31f8e8d0a8a055a011c0bb0c2e006c9e085a1085e04643ce401b814a006c323802305c6192408c94190f35008e313806d00ca008c03f8409081a008c00d806500d600ac0ab806d0cfe1a2417c824703f60a5c04883271e6a2ca412c8b4c81232c240ce84d2805700ac206864f0c92191c412806b0bae4dfc68485f30f361c24959815707de17d40fd816116120242011c065003619e434280bb104a01ac0369373086614f420680230425006e007801a81a7034c90e8759242d034e3ad87572429006e00d923d01ae01ac069806d0e1d035e032806b06de034e98983250eea1e6a00dc01b017601b403f806580d60bc43d0840d0779006e00d81190f35006e035835f10ba209403686190c7a134c1f188752566006c11a8064819b0f441e38b4e8163072c00540a58b422172051d3e10c6d01c639888088033015c00d401781a60f14058862501ae005c3b8801907f606644298a890c1a07345128071118e233c3fa9345014a50343c885970b16164437b81bb29f621dc06685010a4612f428e8a808033035c00c80a3144a034c54481d914f601ac0ac8a868147035c00c8a3f002e034c9fd83db151203d45434019802e0f1405891f72786214c46b85e32672006450e8a4f00e30f1403886fe8033005c05880a30032005c1fa80b123ee034c51980f51469006600c8acc814701ac058801723ee028c0908a34814701ac00b80b12786237405283c510a6178c1fa80d701a6003c3c4816327f6516420d829d01fe03ec07b80a32bb2041456381311565041606680d301ea137c2ef8ab4802f04145138017022a290200bc0d714f2100400b4115a7f60f6c00bca9b020a035c53c80d3078a02c4a2e88d7267238b438e8729002d0416069817503b22a3403581051535035e08a80d7151a034c54c801d1535045606b80d3022a04fc0ad873b0359056e06981d9154904fe08a80d7159a0a2c069860d016204840b3813f15961cc493785bb247649ac90e88cf0a4621c42b5843f09aa056c91483db01ea13c455f415b81a601b435180f517f504fe09080d300da0f14b3193a5043a2fec1bb93e28243034c519801d1451045606b8aa701a6045456585bb15be0356ae780d4822b035c08a9663154e034c0ec8a34822b035c3518a4f01a602c41728aa50b8a48cc0e688d9145221fcb0f87012749035e069937101ae2a6c5278adf02b6073456595cd1469035e9b8806b01ae2b2cae680d3020a04541fd81cd01ea28ca08ac0d3143a0564526410581a6289c0ac8a9881af034c9b883c5016216eca04872905b6231c466934510fe035c082811507f61d1208aca4114e24d3454c410587b604141fd8a271532083412b8a54820b2874526820d04ae28e206bc5670e621ca405883c505b6231c9a2883326e201aca078a99149a048453a840523f9034e03683c501622b5406980d715961ca416d88c7268a2a5456693c315064dc452489e915a5035e03680d7145e02c40698ad5152a2b348fb8a8326e229241fd80cf15a5035e03680b10c3a2b542e9814d01ae4ca454a8a491f9a573454140d7829a50041e140d380da01ac54a8aa1040e2b4a058c7890d8901c691d8278805716a42cd81b50056064c2fe85ef0356157c2b287f0805709b4b4080710056157c2fc85ef020a4a8c27a8e13020a157c95184a302fd01c6038960080575804015807186060a4a015d5dd036a01c47888efb00560a24058831705ce3d0a015c0711df617bc2fe8f1d01a600ac0d881b51e2209bc173831707f1034e78e8efb036a3c442af810525463cbc2fc85ef09ea110c1db806b084a035a038c5f90bde157c08292a309ea06d40388235253a00ac0698443022a0ce40ee813f1e323bdc1888f0a827f08d419c929d005606d401a84db027e3c2477a83171e4107762af81052546077208ad29d005608d412080d385120dfc9f3827f068d01c6069811500e107767478e891d0a0e541db8d76822b010c0da855f0aca16a42cd811481a701c42fc85ef0abe041495184f5048e0dfc0da96c1048e034c19c855f020a4a8c137802b071a111422081dd027e3a141ca83b71b05077619c855f020a4a8ca348228827f02ac94587d30fb64a7c3e2826303ba0edc3bd8efe81a70ce42af810525463c64a34846080e317bc2fe80d30bf217bc2af8105254613d413a81b500e2169c2d483710abe0414951835d06fa3c2c7438e6f1d4a3c3426d848d027e2d8a1bec46f06fa11dc2388e8488ef) (ReplayFast.packedGroup 6 0x11aa01ad6c100ca1b7c0d0811f024a00d403990bf207a459433883e709b2275c3ed87c519be45bc4f5910f044a08848b491510cfa12a434c92de80e700d402096c100ca1b7c0d080a7024a047c04381a300da031426784d929ce43f49068f3d20b2059c89995712ae6191c22f84630ba20254039809082cf08940d640c58d8e5b0403286df0342047c06287d30fb64a7c3e281670ce21b9a0b3d03325fa224488389eb21590316b6080650dbe068408580c6806b5b0403286df024a047c0d0810b20da059c01a81692b8e0314055903c82d3019436f81a1010e1f5c42584b908f605a48b284870d7e45a20b4c7db0f8a19bc36386e682cf5b0403286df0342458487b90550d8e00ccae387d3253e4bf4448920913d644c20a5cfc3065e400a00bc01715c21c940b4414184961b3209fc1d90015039676a8351036d01960328268817b00cc21140bb8e8e530c3ce40b7893a0b945e0408f8e624f941d8951b07523dbc0b3849725ad0196032839f159901965668065017a023c44f80e5016e00fc30f948701760fac0d540bb889e0502047cacd00ca02f421882e305be00fc30f808f2b720a0c15980b704ce521c27981ab017615e41f582c90b5e492c4f7408f8c921a1ca43808e80cb2b34216838b05e20acc007806507961e7c17b86dd0b420b8c2f9833d007e521c27984510aad02f6218817906f2052c09f83a305ba0ad416f80bd0d720d947588bde817b00fc30f81910179052e218817900da0ca44ed413b87ca2a8a093cff51fae0c7c7e140dd833a045c7c0831f1ec10366021831a8177023c45f82b3260d017e00d83928043017c007842d00da02ec14582690512029c251836507ee3b544ed81a5034e04cc10a813b25f2594c1c3864b0cb21c6495a80d9083e58d4010925f269213340b584f081b3003c9f096a101b222b436a95e3024e037404840bb885a2b3202fc42d07520d5c1a8835b0762059c036961f0176102c209819504d20a240d884a30296060c0d281a7030e442409384030f2e18b402f40bb885a0ec41d4835100da341c05d819505860adc05281b70306049a05dc00f085a0a2405380bb028a107a0d8c06d07da06dc319808c835b1a54208419d9fae045c7b441999ee2045c3c5419388320e6c84c417f80da0ff41eb81db0fd105a600b8ae2814b0bbc1bf80a481c7075c00540e19ace0f346e7400581c20014071415b82fa002a0abc06d1b960b941768c2a821349d44ea93d881cf01b404840898a4613c404440b5ab0219a2011c66b0045017e07385a500be181405a8108804318740109414829f1c74b0f814a80b7059c2af814d0c3a3dbc9d285d304d627440a783a5031a016c24c4115822a3cd413f81688213042428a92f0819701b41c7839101950546150829a824309440e340bd856602f2051c06d00d6128c051815b051601ac007806d06d6276c970867b249e4b54adc94850e623dbc95a857704d205fc31b8151016a132492d816f0d3a47148a890452006579c0878ac1157e04845b08aa28147056c94183cf06ca028c941961f034e0694aee96530e321814329864b07e64be4035800f00da05fc31b8467037e02d410d86b6814709a40514153801e33740c2828e8147056c94183652bba594c1f980a304aa33740c081568147056cb29817f25060d9438c86530c960fcc97c806b00da054c3ce80a3027606c20a9c15b2ca60a2c0bf928306ca1c64329864b2bba0fcc09992f9034e0694035806d033206740d6813b02a606fcad9854d0b6e06c42ed85750956064c184834c8363577424f86b682a704ec035806d083e18dc0418152835b01b447196830c6d067697c806d25fe0d9c11f922902a6287a0ccc15b2ca6087c4464193a38e438c8a890032bce19d413b417f8ca6192c04386b882c3438c69991b482b7056c1e78ed482b74ac41e78b5882b301b405183aa82ab00fc30f815482af127c35e4153a496062c35e965282970844172849c828702d402f8304827f194432993fd011d02e65fe838f017104f62a681be82770d8c3864131805201da090c0c7254e282208cc0350cde136c94c4115923a04547f983152001045619783231fdd04161a98237052902ee0368d07036d029605d80a48047123434a80230d610246005808d074207645fc404f81220b9402740fb846e0ce2022c43101ea01b41d583b12b660b8431b4027901e1f8cab3400981f6186403681af0a66103c1da862308d24984a4c86290012009c0d98875007a011404383b10d7e052c08286c1023231c408a80810286109c8ce41198d7e35a41d683c70286373208acc71160a072c0a14105810e052c1d886031ffa46bc082914b04e2070c0a09172820b436c33b8f89010e042c05580c10da61f5c3e991b710064a7c091953120863d9c97e9565237903ee0368619035e0674311949902a601d603692f50c2a49840078165002617ac2e7861500ea480449492a50c9203ec03f4075a61203ec03f8075010e330207dc08f014e09c207bc19b052103d60a6873081af076c1ec40bf857201fa05ec1c3072d02ee029827f243a465419190a2814b451483c832322e1024600b8aa8809f005c528402b9f1608c41128f6c801b0e6419f802b001a115cb60804f1fc209f47fb404f84fe0a1c8a3400d805602941cc804f001a09fc885823503fe191c9ce813b2071)))) (q (q (ReplayFast.packedGroup 6 0x466c1dc91fc81070054014800700ca11ac02781a1006a04e400b808b22e2482c0558083022e122c2a7408b802a001c027806508d6068494180f50116458487b918d01560c4c08b91b50f165aa4901408b802a0194235804f034200d426d808b0972213c3ed8117018d022e003806508d6013c0d080f5250600540148035027212342458083217e45148b483132d524542041c4db01561b1c94581190fae1f4c425929f09ee0ccc5044015800e0194235804f034200d400b80191eee39ec73c8fad1ed202ac94192d5006619c47c08fa301da0054224831304ee0a7423d8f91043e546c21c8fa725e608940cc404f88d6013c02b8288809f0a2401a800701160dfa01ac46b000e005c90e803505ce0a2201ac01908d63eac032916d015600d40038117002e48740d0910525aa088c9038677017900d6003801700ca3d2490e91372506045c8ca803527ce068488283130f1647140479216806b08ec11a8172800f2b341448006802b0a2c00c80651eee00547d54031adca1f4c334401581da506a003cacd0516001c00b801900ca005401891711f5a409c0db921d0156045c33880bd043e088c1d48353227100c60368031006a10dc31b4035959a531400c87310c3a15fca0085d3024e0374027818d2776020c2834031959a00640438031080e4eea018cacd0062001a00ac0191ed241bc0bb8015001500c604383b0802b2b341458065217e00640ce8fd720de00c405580c10fa64a7c01a829d002e4424398861d0afe50042e9819310da4eea003cacd0516006403282891daa2d649408015000e41e47b0906f21463f0c01481170171001e1448b591daa4a040948015016e0064032832b217e3f5c7b481e5015600c40bd80a32066043402586690fae1f34003807711fa087c10180eb014e31da051c0b7051200641958f691fae019485f8b591daa02ec07580a305122d6476a9281026a275400c818b0382039a051cb591daa57bc1a0828b05a2028a05dc67b021102de00b91c7159a0a2405b40b98ce202ac05e80c1040603ac3e996b9253e0a74abc40b785164714871867116b201948a89003015600647c88109022e19ec07580bc802f2b3400b409580320a641bf839d1f0246540458ff4802f005c032809522a20cb414490be812b005c00c80951f220cb41448f68812b0a2c00b871d003202541448ec113b6080c97c83410146522c80140a3815600a408b80c10fae200c05191372d7a42b2051c117005203043eb87cd0f820134aaf81310c8205f405e90e2812b0a2400b871d1d82276c97c83612ac20252050c23b25a500d67eb957b2209005e00b8acd051100867ee8107203d005e38e8acd006a069404a80a1014606fc00b8123010e008200bc09501421c7400c80b7075605641a88017033a0c84af481171f0102de38e961f05020bea051c16306b1028691493fb02de0eaa04ac0a1012900d6566871d003200d40db80a3016e021c00b819d022e0cdc7e140b78e3a06dc1d483b101ca0d54914814e8147531405d813727b202dc24e81e927c2076c1d4808724dd0256036809481431c940a78156812b053c913408b822e0162011cfab240e485c811913701a6008a044c0ab00520c74504405988da0194144827f22c20d748b494f3109e1f44246821f046a0c648874057803201947bb827f1f55014e7aa837304464bec7ee403580323da47b083371f590066b6080350032400c7eb832d06560c4c8138fc325063fd200cc057006a094421880190282339c95c864b204e014c1d881890842160405b4019806a015c7e18fd7066e409c21882510031015e0c1825108620ec201ac16900d600d46ad8169006a094402b806b0033003c1d887310312157c948861d24ae4f640ef8711003100d602b8169006a5b0402c8b5901164b54044408b96b201ac03680f50c6d0226b60805902d201ac01a8b59007a015c145800f00da069c07a80890d5a1cc410f847b0116159c0f8816117c202e406583808113003c03686372cee0cc202cc05713aa1c54b29837480af05a414596c100d6016401a805704a2356c1d483b1085206dc1a8835327f6587c036817f07822fec90e910922721aac347405782d20a2c03580352d82003c03683651daa276c01e8089030a06040d2814d07ee594c97c83f30ca61c640a980570b6e4ad4265949d0286132423c906d037e2f341e0811b24250226099803d00d6003c03686372a7e069430e965325f20fcc23386ad0e3203dc09e92d680b300d4b60806500b2068412a89e50202071a02cc28b006a5b0412a80592ce21afc254906d09e201ac17a82c70d3201b40518d5b07524c349f883f102362f3202cc05900ca0a2c12a806b006a0bd4b3886bf053a11ec25484f120da02540449164812b01b41f080a105ca03fc60840898156483c8ff85992af10166032828b04aa00d403696710d7e11ec2548089241e48448ff84b91096459440b92fd20b1012602c96b8806b042c01a809502ce05a41458125010e047c053920f20ba05ac90d8501298201240288c77226d05ae0b4828b006a5b04043806b02ce1a649869105243a0cdc19690a31ab647120b4d6c100ca05a20b3d6c100ca059c0b4c0730341059e04a80352d820a2c0929105242e047c907866d20ba031490d89eb226e0894b728454818b131c97e4095806a01948b68073873e) (ReplayFast.packedGroup 6 0x1c009904d260244a4028801721d6402c054810b044620348f582af2aae203c3e787e32956036c0dc817d039647248d1842f1879008602882af2b45005e00380170cfe08e40189128802f001c01f8039006a402c0128f970052004c826804b0046424c02180210216478c0228031225208d4100804723aa013c03d847b002e229c273925c809f02a41564047805202a424682ad2bc90116003803f007200d4009904d004a3e5c010900b0d16475424695e50f96212455591dd0a8a057201fc007007e402c0128f970052004c826804b0046424c02180210152042c14e80a705c2037c10082bd0fc219fc8ea87cd23c6123403d403f800e008c849804309f200d401c80a705c207f201cc00723d600947cb900b002641340858039225200c4157868b0cfe475414d91e28073001c8f580210026413411a929d22b20aa46204035800e008c8498043006a05b40189129046a4b12018c007004a3e5c010900b0026413401c826f0062456201cc00700460b648494035800e00947cb80232126010c8058013209a042c05382e105760b0415e820122b244a48ea867f02a2478a012c0070042004c826900b0152042c09291dd004a44a401591eb007200d427c803f22b2011405382c505e6472404c91e2808b00e40108247188100fe68882bb0c8e3a3201cc0070216004c826900b0152008409291dd004a44a401591eb053a0a840de9158806b001c009904d004a44a40288021201602a408580df0fc21f7c3e088150412190c34a91e30cfe0bcc688826122b100ae02882af2b490096003812523ba091c8058013209a042c94e820b13d645648f191eb018a140415e845923a9008e00396328043001c0d4800700423e5ca348007004601ac012915900423e5c09291dd002641348f180c523d627ac6ad83a68047001c0108f97024a477410f900b0026008c8264025800e00847cb812523ba087c8058013209a09bc011c2f3057a478c1b491d48043001c01091e3043e082c89482272346001c33f824c8043001c805802900ce087c009904d01521a9c115823322524a748ac80210046029c20a917f2572475421a866b091a00942258847253e39dc180825e804b001c95c91d5086a029c009904d253a456478f806b1e3a4bcc20a917f03ca402c014804b0152042c2b380252126061c3f29672804b04ac5494023800e0af41a7837f23aa47b48498569007204ac082917e8043001c15482a1054a47ac89482d32391007ea7391d480334dcc0ae4013800e047c09191dd2016004c15c8019004205742349425003e1afc8ea94cb23c5007e003815d284a11a400f80230d0e19f422e91ed23c600ac9344023800e057400f8469284a116a010c0130716021a00cc0070026402c09191dd023e3e5c94e826f22520b5c02686490032001c01180290216122403c87cb10922aac8f1824907c5004e003900b22b202ac03f812323ba047c7cb801308f6122424791d523c6011c34582390492040c100912923d64abc3be82ca8027001c8059159015601fc08f8f970052048c8ee810b0042004c8ea84b509ae08e433f91290046013475780788027001c091802100fe079c023868b0a6606a479f84f328b6174400982492589008e003817d02ee468c84982452ce50086003807f021600848ea8ceb25490086003900b22b202ac03f91dd09ae111caa691e3035219cc124833923d9007e00386f502b9006663791d4802f001c23d848d08be475200ac00712bd004e00381650292004c042400d8352001e00680070862005414480650202006417580f3002d00660068431020200fc00a828906ba11b4b60806d0c3e007c00c90b72491007e0068431000e040401f801508da04bc9bb401980da0d2a00bd3e706fe0a5408a4015801a10c400a806b00190056006842d000e01cc00a801700ca0e647ef8025062a0c4c1a180190691005e0328382802b005400b800783e6001a00bc42d140659ec0b887190ae10056216806d05be0bac00b8015003e280c9f0834a803f005c003806d003d005621682df002e0bac039800700ca01b400a838307323f7c01283430032007e27287ed03ae007a00cc03f25aa1194097967a802f001c032806d082e0cec1948e8308ca280c395401580e60194107834907320c547ef400d80da128c003c065000e07bc0038431000e01ac637800d05ce005c0aa400d800e01ac032835d002e003400a81fd03fe17a40524015802a001c0358057022e0d746378019043e08d402c8022802f04040034015800e10c400a9027002e001c035900302960c5c04a4017802a001c8138fd708620cb48014015802a001c03281ee802b001c03582e7069e0a7c122809b2005001e0328017000e11ac00a902705d2008400c8007002a3d5400b902725aa405401780f525063fd4235902300da044c08e87051f6e0a247eb831300a6400c4ee96a9100a201c80f884d10fa123466b863b099e3c048124021802a001c00b902725aa405407a80191eaa00d4010815b2005008600b8007002a409c00c8f5501b203ec0104035802a001c00b902725aa405407a92831fea11ac8118e991d3600647aa8fd70626400c02284392d52407c24683071fba08ec979401588d6001c00b8065006a013c0d0801501064b548b89109015619c408b8089017a087c1168223238e44e41d480a106ae)) (q (ReplayFast.packedGroup 6 0x1456d400380362a8a000c007004a3e5c0038003209a00048f58013059e0324123807e8027001c805811b23b9000e003810f2015000600380130002007c7cb40018032001c0098001253a44a4026826f002e00140e382450492468c8f1817d00420a7415c82b7061e41348e4880f0226009c3e7800300ed0086016826e8003001c8ac800700423e5c0118001002e001452e4001800e004c0108f97002e09141248235234602b4894817d009a0a8c104880f0f9e009400580770002312c017847b25464752012c0070047045c80540218026007e123802a802f087c01580070026007c00b826f22b1005e0038013002e413400f8f97016a402a00fc007043e00140e3802307c619fc1194017800e004c00b8f97003e19fc97d9129044e00848d14023800e065a010c7510019007e00380171f2e004c8058029043e00148f18233045644a415f929d273a4c8c20a91590c8e47248bf83b303ca1b240559673054e29c41328985212601a446f8816802f087c0154013800e43ac0098017043e00840038231044600c200bc0070026009403f8023002e001c00f402d800a0342011c0070d2e1a440184017800e009400b801321d6001401691e325f6216c89491a30046202c40081f512da0cac8ea8d152125008e00391a3002601fc059802500463e5caaf8341068a45fc457813302fa062c005402d800e01ac0118f9721d636a440287cf0066004c03f80b3005a001401a9129081e34ea01ac00720160014026811700ee05d4551840f19f900ce003815c804b001c05f80128047001c0098023000e006400b801321d60014b5f82510242424c01b82f5057e0ae48949159049e59c43ff940723c5005e0038013002e3e5c0128251000e01fc00c800505720bd2018d1e325f644a2012c0070026005c7cb8023a346001c02a90eb27ba0cac849803d0266027403f4017800e477400990eb00ce005c01292fb004644a48d18cc9124219d48f693dd06564a0c8494025800e47748f1866d0259008e003801723ba004c87592fb2252088c012802322b10096111806b005a00940ba96a88047001415c885a802f001c8ee8013002e0e2c00390eb00264bec8948223005a00148ac802502fa468c1298022804b0a8c93e880f0f9e1b24026807d00ee14b404b4017800e43ac8ee8013000a478c33686910462123c35788a10f9e00640e3801722b222a4894823b234605f489a40178032001415c80d08027001c82690eb000a402c03f8013002e00c47cb810d004a05748f7801b0d8900960038005004a034417a9455043e44a4aab814710150096003804b021a02a414e82b7056a4724012912880631f7400bc00721d6478c00b821f046200860158f96802f001c00b91d523c643ac805807f000a00847cb810d00961234af295850f924aec00c955722520ad40684021804208f4015c007000a12cc0ae4021800e005c8ea843521d6478c805803301520784002912900a2555c40588010f76501c09480190242468c4b6928127b900660038020802f001c8f18005002e00647cb84a504a2113200cc00721d6001411880190f921f2c95d88012aae36a4894823b0047071c010c05f02b9006600390eb0462402c086804b006601ec23d80050152006489495570042202c27c88010faa36a434680ae8033001c87582312016043403f800504760ad452982b12302472200bc00721d6468c1959093000e468c4b6928327b9004e00381eb209a402c05486f7000a4774088850100263e5c00b91e308b247540208019234608bc0159129047a057c52c401980820014128815f1589005e00380131f2e413480591dd0222140401980a90d3e44a4028802b055e088406f91a30fbe1f5400b91d509ae030a00bc4a90ef9004e003904d23ba1404805811101521bdc00991e3002e001c826900b23ba044400291d509e2279c26b92411571005e00391dd0cfa005c10f8223258644a200bc007209a00ac9809128802719b43488231091e129a002c00700323e5c009904d000a478c805801721d602a4085878b000e008a013c04b055606e48fc8844804700647cb8027002e01fc00fc19f02b90066003812500310016003801721d63c7478f80050046191c00f8f97006244a411f82170432018c01a822d2346090c35f85d502b900d60038005004600c4894823f0026005c03f83d50cca402c875904d0152042c05e4031800e007c7cb800500461994324900b002e43ac03f82230062200444f95308063001c009904d2016005c8758033003e3e5c111804b02161f2c03d94ab08f605f43be91a2803f001c002801721d6004c826900b0152042c092804923ba44a401891eb0056007c7724031800e004c002802304aa05b40ae923f0d7d007e0038005004619f48ea900b024a477426b8049225246e4009904d0dee0abc2808cf32d2e1df2002c0072016005c875803300fe004c82680a902160a7415d82b723d647240138f97024a47740dc8501000a1f7c3ea80c3099e135c00f4027800e004c826801700fe0ad48948051056e472415d91eb053a43ac80580a902160096111802724f9008e003801700fe4c048948023043e021c12a82531f2e468c01291eb0d3209cc74680e90d6d00960038013209a11cc8054023800e004c82693012252008c7cb81250d36477440691eb0a3e0abc2808cfa8047) (q (ReplayFast.packedGroup 6 0x62000c005000200f402180070026000c01a40078002526400340038c324f0431e936700ba002c001803b008a0b5401440038a96000a005c545000500260068002800b000401c80f100030104618800108ca00440469499185e03bc3d9873f0016000ca128469003a30449c58075183d0006002800b000630c4020800f08d23044000800900363362008c631000b0044002400b808200540059499013d00560ea8040802330c41e88040801f00443189499001e01ba008c01102ea015a008c015011a00bc005801903a6005c0084019808200f40e880128023074c0ed894b183e004400140179866063c6174015811a124c021400f8216003a009c04f0005003e001800b19fa0724020400d802a066c269800d005e0152006c00f001a066c0f3814509a6004a007c015002e07ac007801e802f066c2698005001a0514018401380620012007c64f0cba1baa003c1c90015000e009800b15b2003c023800715b6114c5208003000e011c56d845317b228fa007cad9000e52645248c23008d000e0238ad9001e000c0238adb08a6001c06b8a508027018c0234007808e004c0038adb1146005c0ec80d70016006400a8ac28033598c565816306822b641c29543299a4e2c09c804d0039005e0038adb002e0fa400c96630016033c56c40198b262b2a00bc40f15ad001e0cd8adb00324f84023801703b21ed406b800b153a53b40038aca802f005c023401980960064033800a8033012c56d94991506035c54580130095005e0078ad88027000c56c400f80be2b542298a4903364f8493c8a9515ae3394acf83c9271e2364565887f2cc607b400540038092000c9f0800f0055000e024806b004610ec09f8003002e004c2e28acb00322a6c0e28a888033005c398801300d649bc0108051007e2b2c1c8801914f21cfca6681f713524dd409c84d528ca2a4200cc5c5077e1dbc166926b005a04e430f804d14fa29fa007c1d90016074c1c88017001e0124035802327c2016c0198a41042228f4398933507be006446883a51086272c51c40498092114c030402b8066114c524401780d21edc31881d903a6005c00583912b66084403240178c6201a43db81d9001656c4035802b00a653b49378731002d01ae1e383d1153501a62488c21027d019e0ec840f1505018e031840f07fd018e525806315b501965208a4914a21714390406395b2114c0234049881e526400586a10091017e2079499051901762ea801c8027004c09d40598026038202bc01301210156009838080a7004c20e405180265b4a027c0130101013600995d88097004c53d404980262a9a023c013154501160098dbc8087004c6e7404180262fe201fc013083100f60098dcc8077004c6df40378026374201ac0131acd002600980088053004c6db401d806a00a46ba8c071bfe007423283dd006e002ca4c96630dde37c4a3981c4806f00a401a8037180d007600e803527c2301a01ac029006a00e6a4c80b0800311d41e98000806f103c020401d803a00a401c8037007500e600e80290a0600744ec8029007230340068145007900dea4c8b710396103c6064035807e00a200ec01d00521ea45f9401d8086007430c863d293200a4022853d008e00dc229803516d9011e0148b6f0396302a022ce01003a18c4a4c83af26ce00a401a8c0917c62ffcae08c028087103c00ec029003a37fa01cc1d3005100d60e58029802636ba00ec03b03b6007406b8ab4803b00ec0e98029007254b400a81632c6a00d400e8cf1050a377a014c0130076074c0ec891707762bbc0148b67031e2dba020c1d9007500fe0e9803a807300e4605403b9ae637ec009803b180a36b42298df88077004c6d68dfb007634c41df8df8807700ec9f08dfc807737e400989d31b5a00ec5578041180a00a401f4041802600ec5578dad2b6e37e201dcdf9002600ec6d68041039e3012020c0131b5a598c01fcdef28e6035201dc0131b5a07545b440379812007600e8037180a00ec60187230b8a1ecc5f191a524d6233c291842b10e203f45ff403b803a00dc602803b03b22bba01dc9410022076c52240399282063c60181d901ae0044577401d806e00e401d801d1bfa00fc1ed83e92ac234c201fc0cf16d1007601c80370076007401ec1d916e100eeb3193fb07b600f401d87b301f2001c6bc403d9bde37f46b983c9271d00ee00e8df4807300dc3d980350072598c205803b002a00f46978d171a56149c935403d802a598c3d983850e7e0efc6b887611ad900ee6b98d31246237ba01cc03700724f8469881d9166500e61df8d7303b22d0a01bc40f180d00063728000806b00d46f28037081e300201bc0131b5600d46f2949903962d9201acdeb1ade004c6d587b5006a30046f485c5006e076c55640378026273c6d58029002a378c6ec91a50e4657044668ded10fe4f843b18d2c806b004c0e98daa806300c40664033abae2b52018c1d907a222e2017c0130945006e2f986030035004e02f8012800f001c038402d800e1422008c007002100ae00380928053001c1854027800e2022012c00706d9008e003805c8043001c8e6401f800e01fa00dc007035d006600391a6802f001c8f9401380d60cd4002c0070075000e00396368003004c0038033000200148f780030d89004e0038013002e1ecc8f740178002001456c40138002) (ReplayFast.packedGroup 2 0x60004002809e800300d40018001000a00bc0468007006e1dc40218059001200ec2dd926b005a14d430f8028800f001c01d8009800a023400180012cc6038a003c005005e00d400080070816119402180272bde0092003c005011a038c0014005881e0002001c00900030004017808d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34409 : (runProg 6 (evenMask 217) (s34409,get4 s34409 0) p34409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 57] [40] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h70 h78 h88 h90 h93 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6999 u70 70),(R u1 Z3 1)⟩,⟨Z932,(R Z4700 u124 124),Z7825,Z932⟩,⟨Z1591,Z5278,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3737,Z7242,Z167⟩,⟨Z1112,Z4842,Z1112,Z1112⟩,⟨Z1841,(R Z5443 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z6046 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,(R Z4044 u126 126),(R Z7482 u128 128),Z347⟩,⟨(R u26 Z1260 26),Z4940,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2006,(R Z5574 u124 124),Z2006,Z2006⟩,⟨Z2831,Z6527,Z2831,Z2831⟩⟩,⟨⟨Z593,Z4374,Z7703,Z593⟩,⟨Z1418,Z5042,Z1418,Z1418⟩,⟨Z2205,(R (R Z5729 u93 93) u124 124),Z2205,Z2205⟩,⟨Z3181,(R Z6838 u128 128),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7032 u70 70),(R u65 Z31 65)⟩,⟨Z991,Z4736,Z991,Z991⟩,⟨(R Z1624 u93 93),(R Z5300 u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z191,Z3799,Z7288,Z191⟩,⟨Z1160,Z4863,Z1160,Z1160⟩,⟨Z1874,Z5474,Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z6178,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,(R (R Z4105 u56 56) u120 120),Z7531,Z386⟩,⟨(R u26 Z1316 26),(R Z4964 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2048,(R (R Z5661 u93 93) u126 126),Z2048,Z2048⟩,⟨(R u26 Z2956 26),Z6594,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4514 u93 93),Z7736,(R u109 Z657 109)⟩,⟨Z1444,(R Z5197 u93 93),Z1444,Z1444⟩,⟨(R u107 Z2229 107),(R (R (R Z5749 u56 56) u93 93) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3262 u128 128),Z6864,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7128,(R u65 Z65 65)⟩,⟨Z1024,(R Z4773 u93 93),Z1024,Z1024⟩,⟨Z1742,(R (R Z5336 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z5855 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3864,Z7434,(R Z268 u14 14)⟩,⟨(R u88 Z1181 88),(R Z4881 u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z1904 45),(R Z5497 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6326,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u26 Z479 26),Z4218,Z7584,(R u26 Z479 26)⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨Z2080,Z5686,Z2080,Z2080⟩,⟨(R u43 Z3015 43),Z6693,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4578 u124 124),(R Z7762 u128 128),(R Z773 u80 80)⟩,⟨Z1490,(R Z5224 u93 93),Z1490,Z1490⟩,⟨(R u43 Z2246 43),(R Z5776 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,(R Z6915 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7189,(R u65 Z128 65)⟩,⟨Z1065,(R Z4802 u93 93),Z1065,Z1065⟩,⟨Z1781,(R Z5394 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z324,Z3974,Z7451,Z324⟩,⟨(R u88 Z1233 88),(R Z4902 u124 124),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1967,(R Z5532 u93 93),Z1967,Z1967⟩,⟨Z2742,Z6418,Z2742,Z2742⟩⟩,⟨⟨(R u107 Z542 107),Z4322,(R Z7617 u128 128),(R u107 Z542 107)⟩,⟨Z1397,Z5020,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5708 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3074,(R Z6763 u128 128),Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R Z7786 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z5258 u93 93),Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z5795,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3385,(R Z6961 u70 70),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7004 u70 70),(R u65 Z19 65)⟩,⟨Z959,(R Z4704 u126 126),(R Z7831 u128 128),Z959⟩,⟨Z1605,(R Z5282 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R Z5816 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z176,Z3759,Z7248,Z176⟩,⟨(R u88 Z1122 88),(R Z4847 u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6066 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z352,Z4062,(R Z7488 u128 128),Z352⟩,⟨(R (R Z1302 u90 90) u93 93),Z4946,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2021,(R Z5579 u126 126),Z2021,Z2021⟩,⟨(R Z2836 u120 120),Z6534,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z611,Z4402,(R Z7711 u128 128),Z611⟩,⟨Z1422,Z5046,Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R (R Z5735 u93 93) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,Z6843,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7069,(R u1 Z36 1)⟩,⟨Z998,Z4741,Z998,Z998⟩,⟨(R Z1647 u24 24),(R Z5304 u124 124),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5836 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z7402,(R u1 Z195 1)⟩,⟨Z1164,Z4867,Z1164,Z1164⟩,⟨Z1879,Z5480,Z1879,Z1879⟩,⟨Z2636,Z6214,Z2636,Z2636⟩⟩,⟨⟨Z406,(R Z4109 u124 124),Z7535,Z406⟩,⟨(R u26 Z1320 26),(R Z4976 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2053,(R Z5669 u124 124),Z2053,Z2053⟩,⟨(R u26 Z2965 26),Z6616,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4536 u93 93),(R Z7740 u128 128),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5204 u56 56) u120 120),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z5753,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3268,Z6879,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7139,Z88⟩,⟨(R u88 Z1028 88),Z4779,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1754,(R Z5360 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3874,Z7438,(R Z272 u14 14)⟩,⟨Z1187,(R Z4887 u126 126),Z1187,Z1187⟩,⟨(R u109 Z1925 109),(R Z5501 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R Z6346 u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z492 78),Z4236,Z7590,(R u78 Z492 78)⟩,⟨Z1381,(R Z5007 u93 93),Z1381,Z1381⟩,⟨Z2088,(R Z5695 u124 124),Z2088,Z2088⟩,⟨(R u107 Z3041 107),(R Z6700 u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z782 16),Z4586,Z7772,(R u16 Z782 16)⟩,⟨Z1523,(R Z5232 u124 124),Z1523,Z1523⟩,⟨(R u43 Z2250 43),(R Z5780 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3351,(R Z6936 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z147,Z3707,Z7196,Z147⟩,⟨(R Z1089 u93 93),(R Z4810 u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R u43 Z1792 43),(R (R Z5408 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z5970,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3989,Z7456,Z330⟩,⟨(R u88 Z1241 88),Z4925,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1981,(R Z5541 u93 93),Z1981,Z1981⟩,⟨Z2759,Z6434,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R Z7626 u128 128),(R u107 Z551 107)⟩,⟨Z1403,Z5024,Z1403,Z1403⟩,⟨Z2175,(R (R Z5714 u93 93) u124 124),Z2175,Z2175⟩,⟨Z3078,(R Z6792 u128 128),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4658 u56 56) u120 120),(R Z7790 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R (R (R Z5264 u56 56) u93 93) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R Z5799 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3415,(R Z6966 u70 70),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7008 u70 70) u128 128),(R u65 Z23 65)⟩,⟨Z971,(R (R (R Z4714 u56 56) u120 120) u126 126),(R Z7841 u128 128),Z971⟩,⟨Z1615,(R (R Z5288 u56 56) u120 120),Z1615,Z1615⟩,⟨(R u45 Z2335 45),Z5823,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z181,Z3763,Z7257,Z181⟩,⟨Z1130,(R Z4851 u93 93),Z1130,Z1130⟩,⟨Z1858,(R Z5455 u93 93),Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z6078 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,(R Z4078 u93 93),Z7513,Z357⟩,⟨(R u26 Z1308 26),Z4952,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2028,(R (R Z5583 u56 56) u120 120),Z2028,Z2028⟩,⟨(R u113 Z2921 113),Z6554,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R Z4470 u93 93),Z7725,Z615⟩,⟨(R u26 Z1426 26),Z5050,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2217 43),(R (R Z5741 u93 93) u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3235,(R Z6847 u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7076,(R u1 Z40 1)⟩,⟨Z1005,(R (R Z4747 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u88 Z1662 88),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2435,(R Z5840 u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z231 65),Z3835,Z7413,(R u65 Z231 65)⟩,⟨Z1168,(R (R Z4872 u56 56) u120 120),Z1168,Z1168⟩,⟨Z1884,(R Z5485 u124 124),Z1884,Z1884⟩,⟨Z2652,Z6296,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z437 65),(R Z4114 u126 126),(R Z7551 u128 128),(R u65 Z437 65)⟩,⟨(R u26 Z1324 26),Z4992,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2060,Z5675,Z2060,Z2060⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6646,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4548 u93 93) u126 126),Z7750,(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5214,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),(R Z5758 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3276,(R Z6888 u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z7143,(R u1 Z100 1)⟩,⟨(R u88 Z1032 88),Z4783,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1769,(R Z5368 u93 93),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z3879,Z7442,Z309⟩,⟨Z1191,(R (R Z4894 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1944,(R (R Z5505 u56 56) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4244 u124 124),(R Z7596 u128 128),(R u78 Z503 78)⟩,⟨Z1387,(R Z5011 u93 93),Z1387,Z1387⟩,⟨Z2097,(R Z5699 u124 124),Z2097,Z2097⟩,⟨(R Z3047 u124 124),(R Z6721 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),Z4596,Z7776,(R u16 Z786 16)⟩,⟨(R u26 Z1532 26),Z5248,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2270 107),(R (R Z5785 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3359,(R Z6941 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3713,Z7216,Z159⟩,⟨(R Z1094 u93 93),(R Z4815 u93 93),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u107 Z1818 107),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z5993,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z4010,(R Z7460 u128 128),Z334⟩,⟨(R (R u88 Z1250 88) u120 120),Z4929,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R Z1992 u70 70),(R Z5557 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6448 u128 128),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4354 u56 56) u120 120),(R Z7632 u128 128),(R u107 Z558 107)⟩,⟨Z1410,Z5028,Z1410,Z1410⟩,⟨Z2179,(R Z5719 u93 93),Z2179,Z2179⟩,⟨(R u45 Z3121 45),(R Z6805 u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4678 u56 56) u120 120),(R Z7795 u128 128),(R u26 Z894 26)⟩,⟨Z1583,Z5268,Z1583,Z1583⟩,⟨(R u109 Z2315 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R Z6988 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R Z7025 u70 70),(R u65 Z27 65)⟩,⟨Z985,(R Z4726 u124 124),(R Z7848 u128 128),Z985⟩,⟨(R Z1619 u93 93),(R (R Z5294 u56 56) u120 120),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5828 u56 56) u120 120),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z187,Z3774,(R Z7271 u128 128),Z187⟩,⟨Z1139,(R (R Z4856 u93 93) u124 124),Z1139,Z1139⟩,⟨Z1867,(R (R Z5461 u93 93) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z6098 u70 70) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z4088,Z7523,Z366⟩,⟨(R u26 Z1312 26),Z4958,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2043,(R Z5655 u93 93),Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z6574,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4496,(R Z7731 u128 128),(R u45 Z634 45)⟩,⟨Z1430,(R (R Z5054 u124 124) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R Z5745 u93 93) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3255,Z6853,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7097,(R u1 Z44 1)⟩,⟨Z1019,Z4768,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z5848 u56 56) u120 120) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z7418,(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),Z4876,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1888,(R (R Z5490 u56 56) u120 120),Z1888,Z1888⟩,⟨(R (R Z2676 u120 120) u124 124),Z6310,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4196,(R Z7566 u128 128),Z459⟩,⟨(R u26 Z1329 26),Z4997,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2072 u56 56),Z5682,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2999,Z6660,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z732 16),Z4570,(R Z7758 u128 128),(R u16 Z732 16)⟩,⟨Z1477,(R Z5219 u124 124),Z1477,Z1477⟩,⟨Z2242,(R Z5765 u124 124),Z2242,Z2242⟩,⟨Z3317,(R Z6902 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R Z7162 u128 128),(R u65 Z117 65)⟩,⟨Z1044,Z4792,Z1044,Z1044⟩,⟨Z1775,(R Z5379 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z5867 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3883,Z7447,Z320⟩,⟨(R u88 Z1228 88),(R (R (R Z4898 u56 56) u120 120) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1959,(R Z5521 u93 93),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z6398 u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4270 u93 93),Z7601,(R u43 Z522 43)⟩,⟨Z1392,Z5016,Z1392,Z1392⟩,⟨(R Z2101 u120 120),(R (R (R Z5703 u56 56) u120 120) u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3067,Z6739,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z796 16),Z4618,(R Z7781 u128 128),(R u16 Z796 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z5254 u56 56) u120 120),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u107 Z2277 107),Z5789,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,(R Z6949 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3722,(R Z7226 u128 128),Z163⟩,⟨Z1102,(R Z4838 u93 93),Z1102,Z1102⟩,⟨Z1833,(R Z5416 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6026 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z341,Z4032,Z7475,Z341⟩,⟨Z1254,(R Z4934 u124 124),Z1254,Z1254⟩,⟨Z1996,(R Z5564 u126 126),Z1996,Z1996⟩,⟨Z2807,Z6514,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z577 16),(R Z4362 u126 126),Z7695,(R u16 Z577 16)⟩,⟨(R u26 Z1414 26),(R Z5034 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2201,(R Z5724 u93 93),Z2201,Z2201⟩,⟨Z3169,Z6829,Z3169,Z3169⟩⟩,⟨⟨Z922,(R Z4688 u126 126),(R Z7811 u128 128),Z922⟩,⟨Z1587,(R (R Z5273 u56 56) u120 120),Z1587,Z1587⟩,⟨(R u109 Z2322 109),(R Z5808 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z6993 u70 70),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R (R Z7000 u70 70) u128 128),(R u1 Z4 1)⟩,⟨(R Z933 u90 90),(R Z4701 u126 126),(R Z7826 u128 128),(R Z933 u90 90)⟩,⟨Z1592,Z5279,Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z172,Z3739,Z7244,Z172⟩,⟨Z1113,Z4844,Z1113,Z1113⟩,⟨Z1843,Z5445,Z1843,Z1843⟩,⟨(R u113 Z2554 113),(R Z6050 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z349,Z4048,Z7484,Z349⟩,⟨(R u26 Z1261 26),Z4942,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2012,(R Z5575 u126 126),Z2012,Z2012⟩,⟨Z2833,Z6528,Z2833,Z2833⟩⟩,⟨⟨Z605,(R Z4378 u93 93),(R Z7704 u128 128),Z605⟩,⟨Z1419,(R (R Z5043 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2206,(R (R Z5730 u93 93) u126 126),Z2206,Z2206⟩,⟨Z3182,Z6839,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7033 u70 70) u128 128),(R u65 Z32 65)⟩,⟨Z992,Z4737,Z992,Z992⟩,⟨Z1625,(R Z5301 u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z192,Z3800,(R Z7289 u128 128),Z192⟩,⟨Z1161,(R (R Z4864 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1875,Z5476,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6182,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4106 u56 56) u120 120),Z7532,(R u88 Z389 88)⟩,⟨(R u26 Z1317 26),Z4965,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2049,(R Z5662 u93 93),Z2049,Z2049⟩,⟨Z2958,(R Z6597 u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z659 109),(R Z4524 u93 93),Z7737,(R u109 Z659 109)⟩,⟨Z1445,Z5198,Z1445,Z1445⟩,⟨(R u107 Z2230 107),(R (R (R Z5750 u93 93) u124 124) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3263,(R Z6868 u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7132,(R u65 Z69 65)⟩,⟨Z1025,Z4774,Z1025,Z1025⟩,⟨Z1745,Z5353,Z1745,Z1745⟩,⟨(R u49 Z2495 49),Z5856,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3866,Z7435,(R Z269 u14 14)⟩,⟨(R u88 Z1182 88),Z4882,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 Z1905 45),Z5498,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),Z6332,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z481 u14 14),Z4220,Z7586,(R Z481 u14 14)⟩,⟨Z1361,(R Z5003 u93 93),Z1361,Z1361⟩,⟨Z2082,(R (R Z5689 u56 56) u120 120),Z2082,Z2082⟩,⟨(R u43 Z3018 43),Z6694,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4580 u124 124),Z7764,(R Z774 u80 80)⟩,⟨Z1492,Z5225,Z1492,Z1492⟩,⟨(R u43 Z2247 43),(R Z5777 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R (R Z6916 u70 70) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7191,(R u65 Z130 65)⟩,⟨Z1067,Z4804,Z1067,Z1067⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (R Z5872 u124 124) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z325,Z3976,(R Z7452 u128 128),Z325⟩,⟨(R u88 Z1235 88),(R Z4903 u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1969,(R Z5536 u93 93),Z1969,Z1969⟩,⟨Z2751,Z6422,Z2751,Z2751⟩⟩,⟨⟨(R u107 Z545 107),Z4324,Z7621,(R u107 Z545 107)⟩,⟨Z1398,Z5021,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5709 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3075,Z6782,Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4636 u56 56) u120 120),Z7787,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,(R Z5259 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z5796,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3388,(R Z6962 u70 70),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7005 u70 70),(R u65 Z20 65)⟩,⟨Z960,Z4706,(R Z7832 u128 128),Z960⟩,⟨Z1606,(R Z5283 u126 126),Z1606,Z1606⟩,⟨(R u45 Z2331 45),(R (R Z5819 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z177,Z3760,Z7253,Z177⟩,⟨(R u88 Z1123 88),Z4848,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1852,(R (R Z5450 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6070 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z4064,Z7491,Z353⟩,⟨(R Z1304 u90 90),Z4947,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2022,Z5580,Z2022,Z2022⟩,⟨(R Z2837 u120 120),Z6542,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4408 u56 56) u120 120),Z7716,(R Z612 u80 80)⟩,⟨Z1423,(R (R Z5047 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R Z5738 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3220,Z6844,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7071,(R u1 Z37 1)⟩,⟨Z999,Z4742,Z999,Z999⟩,⟨Z1652,(R Z5305 u126 126),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5837 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,Z7406,(R u1 Z200 1)⟩,⟨Z1165,Z4868,Z1165,Z1165⟩,⟨Z1880,Z5481,Z1880,Z1880⟩,⟨Z2648,Z6218,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z414 1),(R Z4110 u124 124),Z7536,(R u1 Z414 1)⟩,⟨(R u26 Z1321 26),(R Z4977 u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2054,Z5672,Z2054,Z2054⟩,⟨(R u26 Z2966 26),Z6630,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R (R Z4538 u56 56) u93 93) u120 120),Z7744,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5210,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2235 107),Z5754,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3270,(R Z6880 u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7140,(R u1 Z89 1)⟩,⟨Z1029,(R (R Z4780 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1755,(R Z5364 u93 93),Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z5860 u124 124) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3875,Z7439,(R Z273 u14 14)⟩,⟨Z1188,(R (R Z4890 u56 56) u120 120),Z1188,Z1188⟩,⟨(R u109 Z1931 109),Z5502,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z6348 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4238 u56 56) u120 120),Z7592,(R u78 Z496 78)⟩,⟨Z1382,(R (R (R Z5008 u56 56) u93 93) u120 120),Z1382,Z1382⟩,⟨Z2090,(R Z5696 u126 126),Z2090,Z2090⟩,⟨(R u107 Z3042 107),(R Z6710 u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z783 16),Z4590,Z7773,(R u16 Z783 16)⟩,⟨(R u26 Z1524 26),(R Z5233 u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2251 43),(R Z5781 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3352,(R Z6937 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z150,Z3708,Z7198,Z150⟩,⟨(R Z1090 u93 93),(R Z4811 u126 126),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u43 Z1793 43),(R Z5409 u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2525 49),Z5978,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3991,Z7457,Z331⟩,⟨(R u88 Z1244 88),(R Z4926 u93 93),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1983,Z5546,Z1983,Z1983⟩,⟨(R (R Z2781 u120 120) u126 126),Z6438,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4336,Z7628,(R u107 Z554 107)⟩,⟨Z1407,(R (R Z5025 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2176,(R Z5716 u93 93),Z2176,Z2176⟩,⟨Z3105,Z6796,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4660 u56 56) u120 120),Z7791,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,(R (R Z5265 u93 93) u124 124),Z1580,Z1580⟩,⟨(R u45 Z2312 45),(R Z5800 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3432,(R Z6967 u70 70),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7012 u70 70),(R u65 Z24 65)⟩,⟨Z982,(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z7842 u128 128),Z982⟩,⟨Z1616,(R Z5289 u124 124),Z1616,Z1616⟩,⟨(R u45 Z2337 45),(R (R Z5824 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z184,Z3765,Z7261,Z184⟩,⟨(R u88 Z1132 88),(R Z4853 u93 93),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1862,(R Z5456 u93 93),Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R Z6080 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z358 16),Z4082,Z7520,(R u16 Z358 16)⟩,⟨(R u26 Z1309 26),Z4954,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2032,(R (R Z5584 u124 124) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2924 113),Z6562,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4474,Z7728,(R Z616 u80 80)⟩,⟨(R u26 Z1427 26),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2222 43),(R Z5742 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3236,Z6849,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7081 u128 128),(R u1 Z41 1)⟩,⟨Z1009,(R Z4748 u124 124),Z1009,Z1009⟩,⟨(R (R Z1674 u80 80) u128 128),(R (R Z5309 u56 56) u120 120),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u16 Z2455 16),(R Z5841 u126 126),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7414,(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R Z4873 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1885,(R Z5486 u126 126),Z1885,Z1885⟩,⟨(R Z2653 u56 56),Z6298,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u126 126),(R Z7556 u128 128),(R u65 Z440 65)⟩,⟨(R u26 Z1325 26),Z4993,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2062,(R (R Z5676 u56 56) u120 120),Z2062,Z2062⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6650 u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4550 u93 93),Z7752,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1467,Z5215,Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z5760,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3277,(R Z6892 u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R Z7144 u128 128),(R u1 Z101 1)⟩,⟨(R u88 Z1033 88),Z4785,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1771,(R (R (R Z5369 u56 56) u93 93) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3880,(R Z7443 u128 128),Z310⟩,⟨Z1192,(R Z4895 u124 124),Z1192,Z1192⟩,⟨Z1949,(R (R Z5506 u124 124) u126 126),Z1949,Z1949⟩,⟨(R u113 Z2718 113),Z6374,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4246 u126 126),Z7597,(R Z509 u90 90)⟩,⟨Z1388,Z5012,Z1388,Z1388⟩,⟨(R Z2098 u120 120),(R Z5700 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3057,(R Z6722 u70 70),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z787 16),Z4602,Z7777,(R u16 Z787 16)⟩,⟨Z1534,Z5249,Z1534,Z1534⟩,⟨(R u107 Z2272 107),(R (R Z5786 u124 124) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3372,(R Z6942 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3715,Z7217,Z160⟩,⟨Z1095,(R (R Z4822 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u107 Z1819 107),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6002,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,Z4012,Z7464,Z335⟩,⟨(R (R u88 Z1251 88) u120 120),Z4931,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R Z1993 u70 70),Z5559,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),Z6494,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4356 u56 56) u120 120),Z7688,Z559⟩,⟨Z1411,Z5031,Z1411,Z1411⟩,⟨Z2195,(R Z5720 u93 93),Z2195,Z2195⟩,⟨(R u109 Z3143 109),Z6808,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u26 Z897 26),(R (R Z4680 u56 56) u120 120),(R Z7796 u128 128),(R u26 Z897 26)⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R u109 Z2316 109),(R Z5805 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3439,(R Z6990 u70 70),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7026 u70 70) u128 128),(R u65 Z28 65)⟩,⟨Z986,(R Z4730 u126 126),(R Z7850 u128 128),Z986⟩,⟨(R Z1620 u93 93),(R Z5295 u124 124),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2360 109),(R Z5829 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z188,Z3793,Z7281,Z188⟩,⟨(R Z1146 u70 70),(R (R Z4857 u93 93) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1869,(R Z5463 u93 93),Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R (R Z6100 u70 70) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4092,Z7526,(R u16 Z368 16)⟩,⟨(R u26 Z1313 26),Z4959,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2044,(R Z5657 u93 93),Z2044,Z2044⟩,⟨Z2942,Z6582,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4498 u56 56) u120 120),(R Z7732 u128 128),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1431,(R Z5055 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2226 107),(R Z5746 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3258 u128 128),Z6854,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7098,(R u1 Z45 1)⟩,⟨(R u88 Z1020 88),Z4769,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5323 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5849 u56 56) u120 120),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,Z7419,(R Z244 u70 70)⟩,⟨(R u88 Z1178 88),Z4878,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1889,Z5493,Z1889,Z1889⟩,⟨(R Z2677 u120 120),Z6312,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z463,(R Z4210 u93 93),Z7578,Z463⟩,⟨(R u26 Z1330 26),(R (R Z4998 u56 56) u120 120),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2076,(R (R Z5683 u56 56) u120 120),Z2076,Z2076⟩,⟨(R u43 Z3005 43),Z6662,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z750,Z4572,Z7759,Z750⟩,⟨Z1487,(R Z5220 u126 126),Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z5767,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,(R Z6906 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7165,(R u65 Z118 65)⟩,⟨Z1045,Z4794,Z1045,Z1045⟩,⟨Z1778,Z5382,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z5868 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3884,Z7448,Z321⟩,⟨(R u88 Z1229 88),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z5522,Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z6406,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4294,Z7602,(R u43 Z528 43)⟩,⟨Z1393,(R (R Z5017 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5704 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3070,Z6751,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z797 16),Z4624,Z7782,(R u16 Z797 16)⟩,⟨Z1572,(R Z5255 u124 124),Z1572,Z1572⟩,⟨(R Z2294 u124 124),Z5791,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3380,(R Z6950 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3724,Z7238,Z164⟩,⟨Z1103,Z4839,Z1103,Z1103⟩,⟨Z1837,(R Z5417 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6028 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,(R (R Z4033 u56 56) u120 120),Z7477,Z343⟩,⟨(R u26 Z1255 26),(R Z4935 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1997,(R (R Z5568 u56 56) u120 120),Z1997,Z1997⟩,⟨(R Z2809 u56 56),Z6518,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z579,(R Z4364 u126 126),(R Z7696 u128 128),Z579⟩,⟨(R u26 Z1415 26),Z5035,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2202,(R Z5726 u93 93),Z2202,Z2202⟩,⟨Z3176,Z6831,Z3176,Z3176⟩⟩,⟨⟨Z925,(R (R Z4694 u56 56) u120 120),Z7813,Z925⟩,⟨Z1588,(R Z5274 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R Z5809 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R Z6994 u70 70),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7002 u70 70),(R u1 Z8 1)⟩,⟨(R Z934 u90 90),(R Z4702 u126 126),Z7828,(R Z934 u90 90)⟩,⟨Z1603,Z5280,Z1603,Z1603⟩,⟨(R u109 Z2328 109),(R (R Z5814 u124 124) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,Z3756,Z7246,Z174⟩,⟨Z1114,(R (R Z4845 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1847,Z5446,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6058 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z350,Z4054,(R Z7485 u128 128),Z350⟩,⟨Z1296,Z4943,Z1296,Z1296⟩,⟨Z2017,(R (R Z5577 u56 56) u120 120),Z2017,Z2017⟩,⟨(R Z2834 u120 120),(R Z6530 u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z606,(R Z4379 u93 93),Z7708,Z606⟩,⟨Z1420,(R Z5044 u124 124),Z1420,Z1420⟩,⟨(R u43 Z2210 43),(R Z5731 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3183,Z6840,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R (R Z7035 u70 70) u128 128),(R u65 Z34 65)⟩,⟨Z993,Z4739,Z993,Z993⟩,⟨(R u16 Z1637 16),Z5302,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5834 u56 56) u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z193,Z3810,(R Z7292 u128 128),Z193⟩,⟨Z1162,(R Z4865 u124 124),Z1162,Z1162⟩,⟨Z1876,(R (R Z5477 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6194,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4107 u56 56) u120 120),Z7533,(R u88 Z398 88)⟩,⟨(R u26 Z1318 26),Z4967,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2050,Z5666,Z2050,Z2050⟩,⟨(R u26 Z2959 26),(R Z6598 u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4532 u93 93),Z7738,(R u78 Z703 78)⟩,⟨Z1447,Z5199,Z1447,Z1447⟩,⟨(R u107 Z2232 107),(R (R Z5751 u93 93) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3265,(R Z6873 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7136 u128 128),(R u65 Z70 65)⟩,⟨(R u88 Z1026 88),Z4775,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1746,Z5355,Z1746,Z1746⟩,⟨(R u49 Z2505 49),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3868,Z7436,Z270⟩,⟨(R u88 Z1183 88),(R (R Z4885 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1918 109),(R (R Z5499 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),Z6342,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4224,(R Z7587 u128 128),(R u78 Z486 78)⟩,⟨Z1362,(R Z5004 u93 93),Z1362,Z1362⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨(R u43 Z3019 43),Z6695,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4582 u126 126),(R Z7765 u128 128),(R Z775 u80 80)⟩,⟨Z1519,Z5230,Z1519,Z1519⟩,⟨(R u43 Z2248 43),Z5778,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3328,(R Z6933 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7192,Z139⟩,⟨Z1068,Z4805,Z1068,Z1068⟩,⟨Z1784,(R (R Z5404 u56 56) u120 120),Z1784,Z1784⟩,⟨Z2522,(R Z5954 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z328,Z3982,Z7453,Z328⟩,⟨(R u88 Z1238 88),Z4921,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1970,(R Z5537 u93 93),Z1970,Z1970⟩,⟨Z2754,Z6426,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),(R Z4326 u93 93),(R Z7622 u128 128),(R u107 Z547 107)⟩,⟨Z1399,Z5022,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5711 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,Z6784,Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4646,Z7788,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z5262 u93 93),Z1577,Z1577⟩,⟨(R u45 Z2307 45),Z5797,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3390,(R Z6963 u70 70),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7006 u70 70),(R u65 Z21 65)⟩,⟨Z967,(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z7836 u128 128),Z967⟩,⟨Z1607,Z5284,Z1607,Z1607⟩,⟨(R u45 Z2332 45),(R Z5821 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z178,Z3761,Z7255,Z178⟩,⟨(R u88 Z1125 88),(R Z4849 u93 93),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1853,(R Z5451 u124 124),Z1853,Z1853⟩,⟨Z2574,(R Z6072 u70 70),Z2574,Z2574⟩⟩,⟨⟨Z354,Z4065,Z7492,Z354⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z4948 u56 56) u120 120),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2025,(R (R (R Z5581 u56 56) u120 120) u124 124),Z2025,Z2025⟩,⟨(R Z2838 u120 120),Z6550,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4410 u124 124),(R Z7717 u128 128),(R Z613 u80 80)⟩,⟨(R u26 Z1424 26),(R Z5048 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2214 43),(R (R (R Z5739 u56 56) u93 93) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3232,Z6845,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7072,(R u1 Z38 1)⟩,⟨Z1003,Z4743,Z1003,Z1003⟩,⟨(R u88 Z1653 88),Z5306,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5838,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R Z7410 u128 128),(R u1 Z206 1)⟩,⟨Z1166,Z4869,Z1166,Z1166⟩,⟨Z1881,Z5483,Z1881,Z1881⟩,⟨(R Z2650 u56 56),Z6227,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z429,(R Z4111 u124 124),(R Z7538 u128 128),Z429⟩,⟨(R u26 Z1322 26),Z4978,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2056,Z5673,Z2056,Z2056⟩,⟨(R (R Z2993 u124 124) u126 126),Z6634,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4540 u56 56) u93 93) u120 120),(R Z7747 u128 128),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5211 u93 93),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2236 107),Z5756,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3271,(R Z6883 u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7141,(R u1 Z91 1)⟩,⟨Z1030,(R Z4781 u124 124),Z1030,Z1030⟩,⟨Z1756,(R Z5365 u93 93),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z5861 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3876,Z7440,Z300⟩,⟨Z1189,(R Z4891 u124 124),Z1189,Z1189⟩,⟨Z1939,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z6350,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4240 u56 56) u120 120),Z7593,(R u78 Z498 78)⟩,⟨Z1383,(R (R Z5009 u93 93) u124 124),Z1383,Z1383⟩,⟨Z2093,Z5697,Z2093,Z2093⟩,⟨(R u107 Z3044 107),(R Z6712 u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z784 16),Z4592,Z7774,(R u16 Z784 16)⟩,⟨(R u26 Z1526 26),Z5234,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u43 Z2252 43),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3353,(R Z6938 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z7200,Z156⟩,⟨Z1091,Z4812,Z1091,Z1091⟩,⟨Z1807,(R Z5410 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z5986,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z332,Z4002,Z7458,Z332⟩,⟨(R u88 Z1248 88),Z4927,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1990,(R (R Z5547 u56 56) u120 120),Z1990,Z1990⟩,⟨(R (R Z2782 u120 120) u126 126),Z6442,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4348,(R Z7629 u128 128),(R u107 Z556 107)⟩,⟨Z1408,(R Z5026 u124 124),Z1408,Z1408⟩,⟨Z2177,(R Z5717 u93 93),Z2177,Z2177⟩,⟨(R u45 Z3108 45),Z6797,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4661 u124 124),Z7792,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1581,(R (R Z5266 u93 93) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2313 109),Z5801,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,(R (R Z6970 u70 70) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R (R Z7021 u70 70) u128 128),(R u65 Z25 65)⟩,⟨Z983,(R (R Z4722 u124 124) u126 126),Z7844,Z983⟩,⟨Z1617,(R Z5290 u126 126),Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R Z5825 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z185,Z3769,Z7263,Z185⟩,⟨(R u88 Z1134 88),(R Z4854 u93 93),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1863,(R Z5459 u93 93),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6086 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4084,(R Z7521 u128 128),Z360⟩,⟨(R u26 Z1310 26),(R Z4955 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2035,(R Z5653 u93 93),Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z6568 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4492,(R Z7729 u128 128),(R Z617 u80 80)⟩,⟨(R u26 Z1428 26),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2223 43),(R (R (R Z5743 u56 56) u93 93) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3237,Z6851,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7086,(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),(R Z4749 u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5310 u124 124) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2456,(R (R Z5843 u56 56) u120 120),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z233 65),Z3858,Z7415,(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),(R Z4874 u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1886,Z5487,Z1886,Z1886⟩,⟨(R Z2654 u56 56),Z6306,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4118,(R Z7560 u128 128),(R u65 Z446 65)⟩,⟨(R u26 Z1326 26),Z4994,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2064,(R Z5678 u126 126),Z2064,Z2064⟩,⟨(R (R Z2997 u90 90) u126 126),Z6654,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z724,Z4566,(R Z7753 u128 128),Z724⟩,⟨Z1468,Z5217,Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z5763,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3280,(R Z6895 u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7157 u128 128),(R u65 Z115 65)⟩,⟨(R u88 Z1034 88),(R Z4788 u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1772,Z5377,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3881,Z7444,Z314⟩,⟨Z1193,(R Z4896 u126 126),Z1193,Z1193⟩,⟨Z1955,(R Z5507 u124 124),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R Z4248 u126 126),Z7599,Z512⟩,⟨Z1389,Z5013,Z1389,Z1389⟩,⟨(R Z2099 u120 120),Z5701,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3063,(R (R Z6730 u70 70) u128 128),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4608 u56 56) u120 120),Z7778,(R u16 Z794 16)⟩,⟨(R u26 Z1537 26),Z5252,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2273 107),(R Z5787 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3373,(R Z6944 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z7218,Z161⟩,⟨Z1100,(R Z4823 u124 124),Z1100,Z1100⟩,⟨(R u107 Z1827 107),(R (R Z5414 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6006,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z336,Z4016,(R Z7467 u128 128),Z336⟩,⟨(R (R u88 Z1252 88) u120 120),Z4932,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z1994 u70 70),Z5561,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6498,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z565,(R Z4358 u124 124),Z7692,Z565⟩,⟨Z1412,(R (R Z5032 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2196,(R (R (R Z5721 u56 56) u93 93) u120 120),Z2196,Z2196⟩,⟨(R u109 Z3145 109),Z6809,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z906,(R Z4682 u124 124),Z7806,Z906⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R (R Z6991 u70 70) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R Z7027 u70 70),(R u65 Z29 65)⟩,⟨Z988,Z4734,(R Z7851 u128 128),Z988⟩,⟨(R Z1621 u93 93),Z5298,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5830 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z189,Z3794,(R Z7282 u128 128),Z189⟩,⟨Z1148,(R Z4858 u93 93),Z1148,Z1148⟩,⟨Z1870,(R (R Z5469 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4100,Z7527,(R u16 Z371 16)⟩,⟨(R u26 Z1314 26),(R (R Z4962 u56 56) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2046,(R Z5658 u93 93),Z2046,Z2046⟩,⟨Z2946,Z6586,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4500 u56 56) u120 120),Z7734,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1432,(R Z5056 u126 126),Z1432,Z1432⟩,⟨(R u107 Z2227 107),(R (R (R (R Z5747 u56 56) u93 93) u120 120) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3260 u128 128),(R Z6855 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7106 u128 128),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),Z4770,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5330,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5853 u56 56) u120 120),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z251,Z3862,Z7421,Z251⟩,⟨(R u88 Z1179 88),(R (R Z4879 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1890,(R (R Z5495 u56 56) u120 120),Z1890,Z1890⟩,⟨(R Z2678 u124 124),Z6320,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u26 Z469 26),Z4214,Z7579,(R u26 Z469 26)⟩,⟨(R u26 Z1331 26),(R Z4999 u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2077,(R Z5684 u124 124),Z2077,Z2077⟩,⟨(R u43 Z3007 43),(R Z6670 u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z764,(R (R Z4574 u56 56) u120 120),Z7760,Z764⟩,⟨Z1488,Z5221,Z1488,Z1488⟩,⟨(R u43 Z2244 43),(R (R Z5770 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,(R Z6907 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z7169 u128 128),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z4795 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1779,(R (R Z5386 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z322,Z3885,Z7449,Z322⟩,⟨(R u88 Z1230 88),(R (R Z4900 u56 56) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1964,(R (R Z5528 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2731,Z6410,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4300 u56 56) u120 120),(R Z7604 u128 128),(R u43 Z531 43)⟩,⟨Z1394,(R Z5018 u124 124),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5705 u124 124) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3071,Z6755,Z3071,Z3071⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4628,Z7783,(R u16 (R Z798 u14 14) 16)⟩,⟨Z1573,(R Z5256 u126 126),Z1573,Z1573⟩,⟨(R u45 Z2297 45),(R (R Z5792 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R (R Z6958 u70 70) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z165,Z3733,Z7239,Z165⟩,⟨Z1104,Z4840,Z1104,Z1104⟩,⟨Z1838,Z5419,Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z6034 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,(R (R Z4035 u56 56) u120 120),(R Z7478 u128 128),Z344⟩,⟨(R u26 Z1257 26),Z4936,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2000,(R Z5569 u124 124),Z2000,Z2000⟩,⟨(R Z2810 u56 56),Z6525,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4366,Z7697,(R u16 Z582 16)⟩,⟨(R u26 Z1416 26),(R (R Z5038 u56 56) u120 120),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2203,(R Z5727 u93 93),Z2203,Z2203⟩,⟨Z3179,Z6835,Z3179,Z3179⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4696 u56 56) u120 120),(R Z7817 u128 128),(R Z930 u90 90)⟩,⟨Z1589,(R Z5275 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2324 109),Z5810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3471,(R Z6996 u70 70),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7003 u70 70),(R u1 Z18 1)⟩,⟨Z941,(R Z4703 u126 126),(R Z7829 u128 128),Z941⟩,⟨Z1604,(R (R Z5281 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2329,(R Z5815 u124 124),Z2329,Z2329⟩⟩,⟨⟨Z175,Z3758,(R Z7247 u128 128),Z175⟩,⟨Z1115,(R Z4846 u124 124),Z1115,Z1115⟩,⟨Z1849,Z5447,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6062 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z351,Z4056,(R Z7487 u128 128),Z351⟩,⟨(R (R Z1301 u90 90) u93 93),Z4944,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2018,(R Z5578 u124 124),Z2018,Z2018⟩,⟨(R Z2835 u120 120),(R Z6532 u128 128),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z607,Z4382,Z7710,Z607⟩,⟨Z1421,(R Z5045 u126 126),Z1421,Z1421⟩,⟨(R u43 Z2211 43),(R (R (R Z5734 u56 56) u93 93) u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3184,Z6841,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R (R Z7036 u70 70) u128 128),Z35⟩,⟨Z997,(R Z4740 u93 93),Z997,Z997⟩,⟨(R u16 Z1641 16),(R (R Z5303 u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5835 u124 124) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z194,Z3813,Z7400,Z194⟩,⟨Z1163,(R Z4866 u126 126),Z1163,Z1163⟩,⟨Z1878,(R Z5478 u124 124),Z1878,Z1878⟩,⟨Z2628,Z6206,Z2628,Z2628⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4108 u56 56) u120 120),Z7534,(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1319 26),(R (R Z4975 u56 56) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2051,(R (R Z5668 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u26 Z2962 26),(R Z6600 u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4534 u93 93),Z7739,(R u78 Z716 78)⟩,⟨Z1456,Z5203,Z1456,Z1456⟩,⟨(R u107 Z2233 107),(R (R Z5752 u93 93) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3267,(R Z6877 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7137,(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),Z4776,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1753,Z5358,Z1753,Z1753⟩,⟨(R u113 Z2506 113),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3873,Z7437,(R Z271 u14 14)⟩,⟨(R u88 Z1184 88),(R Z4886 u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1924 109),(R Z5500 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z6344,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z489,Z4234,Z7588,Z489⟩,⟨Z1371,(R Z5006 u93 93),Z1371,Z1371⟩,⟨Z2086,(R (R Z5694 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u107 Z3037 107),(R Z6698 u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,(R Z4584 u126 126),(R Z7768 u128 128),Z776⟩,⟨(R u26 Z1520 26),(R (R Z5231 u56 56) u120 120),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2249 43),(R (R Z5779 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3339,(R Z6935 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7193,Z141⟩,⟨Z1084,(R (R Z4809 u56 56) u120 120),Z1084,Z1084⟩,⟨(R u43 Z1789 43),(R Z5405 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z5962,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3984,Z7455,Z329⟩,⟨(R u88 Z1239 88),Z4922,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1980,(R (R (R Z5538 u56 56) u93 93) u120 120),Z1980,Z1980⟩,⟨(R Z2757 u56 56),Z6430,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4328 u93 93),Z7623,(R u107 Z548 107)⟩,⟨Z1400,Z5023,Z1400,Z1400⟩,⟨Z2155,(R (R (R Z5713 u56 56) u93 93) u120 120),Z2155,Z2155⟩,⟨Z3077,Z6788,Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,Z7789,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5263 u93 93),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3403,(R Z6965 u70 70),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7007 u70 70),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z4712 u56 56) u120 120) u124 124),(R Z7839 u128 128),Z970⟩,⟨Z1608,Z5287,Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z5822,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z179,Z3762,(R Z7256 u128 128),Z179⟩,⟨Z1128,(R Z4850 u93 93),Z1128,Z1128⟩,⟨Z1856,Z5453,Z1856,Z1856⟩,⟨Z2575,(R Z6074 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z355 16),Z4074,(R Z7500 u128 128),(R u16 Z355 16)⟩,⟨(R Z1306 u93 93),(R Z4949 u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2026,(R (R (R Z5582 u56 56) u120 120) u126 126),Z2026,Z2026⟩,⟨Z2916,Z6552,Z2916,Z2916⟩⟩,⟨⟨(R Z614 u80 80),Z4418,Z7721,(R Z614 u80 80)⟩,⟨(R u26 Z1425 26),(R Z5049 u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2216 43),(R (R Z5740 u93 93) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3234,Z6846,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7073,(R u1 Z39 1)⟩,⟨Z1004,Z4746,Z1004,Z1004⟩,⟨(R u88 Z1656 88),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5839 u56 56) u120 120),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,Z7412,(R u1 Z207 1)⟩,⟨Z1167,Z4871,Z1167,Z1167⟩,⟨Z1882,(R (R Z5484 u56 56) u120 120),Z1882,Z1882⟩,⟨(R Z2651 u56 56),Z6294,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4112 u124 124),(R Z7545 u128 128),(R u65 Z434 65)⟩,⟨(R u26 Z1323 26),(R Z4991 u93 93),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2058,Z5674,Z2058,Z2058⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6638,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4546 u93 93) u126 126),Z7749,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1464 u124 124),Z5213,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2237 107),(R (R Z5757 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3274,(R Z6886 u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7142,(R u1 Z92 1)⟩,⟨Z1031,(R Z4782 u126 126),Z1031,Z1031⟩,⟨Z1768,(R Z5367 u93 93),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z5862 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3878,Z7441,Z308⟩,⟨Z1190,(R Z4892 u126 126),Z1190,Z1190⟩,⟨Z1943,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6364,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R Z4242 u124 124),Z7595,Z500⟩,⟨Z1385,(R (R Z5010 u93 93) u126 126),Z1385,Z1385⟩,⟨(R Z2096 u120 120),(R (R Z5698 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3045 107),(R Z6714 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z785 16),Z4594,(R Z7775 u128 128),(R u16 Z785 16)⟩,⟨Z1528,(R Z5247 u93 93),Z1528,Z1528⟩,⟨(R u107 Z2269 107),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,(R Z6940 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3712,(R Z7201 u128 128),Z158⟩,⟨(R Z1093 u93 93),Z4814,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z1815 107),Z5411,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z5990,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,(R Z4006 u93 93),Z7459,Z333⟩,⟨(R (R u88 Z1249 88) u120 120),Z4928,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z1991 u70 70),(R Z5549 u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2783 u120 120),(R Z6446 u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4352,(R Z7631 u128 128),(R u107 Z557 107)⟩,⟨Z1409,(R Z5027 u126 126),Z1409,Z1409⟩,⟨Z2178,(R Z5718 u93 93),Z2178,Z2178⟩,⟨(R u45 Z3115 45),Z6801,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,(R Z4663 u124 124),(R Z7793 u128 128),Z883⟩,⟨Z1582,(R Z5267 u93 93),Z1582,Z1582⟩,⟨(R u109 Z2314 109),Z5802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3436,(R Z6982 u70 70),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7023 u70 70),(R u65 Z26 65)⟩,⟨Z984,(R (R Z4724 u124 124) u126 126),(R Z7845 u128 128),Z984⟩,⟨Z1618,Z5291,Z1618,Z1618⟩,⟨(R u109 Z2357 109),Z5827,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z186,Z3773,(R Z7264 u128 128),Z186⟩,⟨(R u88 Z1136 88),(R (R (R Z4855 u56 56) u93 93) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1866,(R (R (R Z5460 u56 56) u93 93) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z6094 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z364 16),Z4086,Z7522,(R u16 Z364 16)⟩,⟨(R u26 Z1311 26),Z4957,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2038,(R Z5654 u93 93),Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z6569,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4494,Z7730,Z618⟩,⟨(R u26 Z1429 26),(R (R Z5053 u56 56) u120 120),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2224 43),(R (R Z5744 u93 93) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3252,Z6852,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7094 u128 128),(R u1 Z43 1)⟩,⟨Z1017,Z4750,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5311 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2482 u128 128),(R (R (R Z5847 u56 56) u120 120) u124 124),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,Z7417,(R u65 Z237 65)⟩,⟨(R u88 Z1176 88),Z4875,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1887,Z5489,Z1887,Z1887⟩,⟨(R (R Z2675 u120 120) u124 124),Z6308,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4194,(R Z7563 u128 128),(R u65 Z449 65)⟩,⟨(R u26 Z1327 26),Z4996,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2067,Z5681,Z2067,Z2067⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6658,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z730 16),Z4568,Z7754,(R u16 Z730 16)⟩,⟨Z1471,(R (R Z5218 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2241 107),(R (R Z5764 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3283,(R (R Z6900 u70 70) u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,Z7159,(R u65 Z116 65)⟩,⟨Z1039,Z4789,Z1039,Z1039⟩,⟨Z1774,(R (R Z5378 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R (R Z5866 u124 124) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z315,Z3882,Z7445,Z315⟩,⟨Z1200,Z4897,Z1200,Z1200⟩,⟨Z1956,(R Z5508 u126 126),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6384,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4250,Z7600,(R u43 Z519 43)⟩,⟨Z1391,Z5015,Z1391,Z1391⟩,⟨(R Z2100 u120 120),(R (R (R Z5702 u56 56) u120 120) u124 124),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3065,Z6738,Z3065,Z3065⟩⟩,⟨⟨(R u16 Z795 16),(R Z4612 u124 124),Z7780,(R u16 Z795 16)⟩,⟨(R u78 Z1559 78),Z5253,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2275 107),(R Z5788 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3375,(R (R Z6945 u70 70) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z7225,Z162⟩,⟨Z1101,(R Z4824 u126 126),Z1101,Z1101⟩,⟨(R u107 Z1828 107),(R (R Z5415 u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6023,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z4020,(R Z7473 u128 128),Z340⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z4933 u56 56) u120 120),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R Z1995 u70 70),(R (R Z5562 u56 56) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,Z6506,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),(R Z4360 u124 124),Z7693,(R u16 Z576 16)⟩,⟨Z1413,(R Z5033 u124 124),Z1413,Z1413⟩,⟨Z2197,(R (R Z5723 u93 93) u126 126),Z2197,Z2197⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6817 u128 128),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z921,(R Z4684 u124 124),Z7810,Z921⟩,⟨Z1586,Z5272,Z1586,Z1586⟩,⟨(R u109 Z2321 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z6992 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R (R Z7030 u70 70) u128 128),(R u65 Z30 65)⟩,⟨Z989,Z4735,(R Z7852 u128 128),Z989⟩,⟨(R Z1622 u93 93),(R (R Z5299 u56 56) u120 120),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5831,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z190,Z3795,(R Z7286 u128 128),Z190⟩,⟨Z1159,Z4860,Z1159,Z1159⟩,⟨Z1873,Z5473,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6134,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4104,(R Z7530 u128 128),(R u88 Z385 88)⟩,⟨(R u26 Z1315 26),(R Z4963 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2047,(R (R (R Z5659 u56 56) u93 93) u120 120),Z2047,Z2047⟩,⟨(R u26 Z2950 26),Z6588,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4510,Z7735,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1433,Z5194,Z1433,Z1433⟩,⟨(R u107 Z2228 107),(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3261 u128 128),(R Z6862 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7126,(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z4772,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1731,Z5335,Z1731,Z1731⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5854 u124 124),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z263,Z3863,(R Z7422 u128 128),Z263⟩,⟨(R u88 Z1180 88),(R Z4880 u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z1892 45),(R Z5496 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6322,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4216,Z7580,(R u26 Z475 26)⟩,⟨(R u26 Z1333 26),(R Z5000 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2079,(R Z5685 u126 126),Z2079,Z2079⟩,⟨(R u43 Z3009 43),Z6681,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4576 u56 56) u120 120),Z7761,(R Z772 u80 80)⟩,⟨Z1489,Z5223,Z1489,Z1489⟩,⟨(R u43 Z2245 43),(R (R Z5775 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,(R Z6913 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7172 u128 128),(R u65 Z127 65)⟩,⟨Z1063,Z4801,Z1063,Z1063⟩,⟨Z1780,(R (R Z5393 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z323,Z3886,Z7450,Z323⟩,⟨(R u88 Z1232 88),(R (R Z4901 u124 124) u126 126),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1965,Z5531,Z1965,Z1965⟩,⟨Z2734,Z6414,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z532 43),Z4314,Z7608,(R u43 Z532 43)⟩,⟨Z1395,(R Z5019 u126 126),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5707 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3073,Z6760,Z3073,Z3073⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4630,Z7784,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1574,Z5257,Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R Z5794 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,(R Z6960 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z166,Z3735,Z7240,Z166⟩,⟨Z1105,Z4841,Z1105,Z1105⟩,⟨Z1840,(R (R Z5427 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z6042 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z346,(R (R Z4036 u56 56) u120 120),Z7479,Z346⟩,⟨(R u26 Z1258 26),Z4938,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2003,(R (R Z5573 u56 56) u120 120),Z2003,Z2003⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨Z589,Z4368,Z7701,Z589⟩,⟨(R u26 Z1417 26),(R Z5040 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2204,(R (R (R Z5728 u56 56) u93 93) u120 120),Z2204,Z2204⟩,⟨Z3180,Z6837,Z3180,Z3180⟩⟩,⟨⟨(R Z931 u90 90),(R Z4698 u124 124),(R Z7822 u128 128),(R Z931 u90 90)⟩,⟨Z1590,Z5277,Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R Z6997 u70 70),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34409 ok34409)
