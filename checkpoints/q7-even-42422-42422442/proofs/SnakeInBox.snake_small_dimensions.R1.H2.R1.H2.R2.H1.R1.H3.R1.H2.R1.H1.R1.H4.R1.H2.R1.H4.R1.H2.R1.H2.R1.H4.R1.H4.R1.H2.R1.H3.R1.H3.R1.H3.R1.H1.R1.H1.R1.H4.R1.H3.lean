import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s21568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105564055994432) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 927833888658145320) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826967) (lf 1044909887320260616) (lf 1826967) (lf 1826967)) (lf 1157564759124345024)) (node (node (lf 5167521805) (lf 783705503892357136) (lf 5167521805) (lf 5167521805)) (node (lf 1581209) (lf 864791188308705334) (lf 1581209) (lf 1581209)) (node (lf 1876163) (lf 936839987327270950) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 3691192343) (lf 7527055291976643887128) (lf 3691192343) (lf 3691192343)) (node (lf 117111747289221) (lf 8855392024062220468288) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930605) (lf 3309941)) (node (node (lf 100617059377319) (lf 756691605259616286) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412365) (lf 122605076348942) (lf 53331750412365) (lf 53331750412365)) (lf 1153054011597586640) (lf 107212987383838))) (node (node (node (lf 13221568645) (lf 112161125564492) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746023) (lf 94566053527596) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564368585) (lf 747674507178983436) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 43433863536651) (lf 864770299735310352) (lf 43433863536651) (lf 43433863536651)) (node (lf 35738356244511) (lf 927841585239539766) (lf 35738356244511) (lf 35738356244511)) (node (lf 129757943210180) (lf 140748897255466) (lf 129757943210180) (lf 129757943210180)) (lf 3408207)) (node (node (lf 483355) (lf 9371765728147973521432) (lf 483355) (lf 483355)) (node (lf 1646665) (lf 954873078608461896) (lf 1646665) (lf 1646665)) (lf 9298240007368015970476) (lf 3539325)) (node (node (lf 57727649128457) (lf 7527091324072197799966) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858317001) (lf 17181696036) (lf 114912858317001) (lf 114912858317001)) (lf 17114783927) (lf 783720904101576748))) (node (node (node (lf 40133852274697) (lf 138551552344160) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416605737) (lf 94566053838892) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728667) (lf 93461709930516) (lf 1728667) (lf 1728667)) (lf 3522857)) (node (node (lf 113811198828687) (lf 6715326495137909162008) (lf 113811198828687) (lf 113811198828687)) (node (lf 69823216672799) (lf 109957605818426) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642341) (lf 140751447654448) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 8191210140077751713934) (lf 8855301930079440338968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 1135023662652194900) (lf 13893214411) (lf 13893214411)) (lf 140203907735759) (lf 900827137522073616)) (node (node (lf 1053936882281627786) (lf 9371810767442782191646) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1990867) (lf 14965686320) (lf 1990867) (lf 1990867)) (lf 16980599019) (lf 878307492667850806))) (node (node (node (lf 7379454317793767399556) (lf 684626314640162832) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1499191) (lf 7600923345159537033262) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 140748897206308) (lf 16980353237) (lf 16980353237)) (lf 3277107)) (node (node (lf 114908697059465) (lf 756688306724732952) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592305) (lf 8855337980866691924032) (lf 4362592305) (lf 4362592305)) (lf 7315742763) (lf 3309923)) (node (node (lf 1368227) (lf 8855392002071987912728) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132620) (lf 1004407179635572744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489) (lf 900827138058944536)) (node (node (lf 15906218155) (lf 7084333443002902364200) (lf 15906218155) (lf 15906218155)) (node (lf 680007) (lf 1062972120357503038) (lf 680007) (lf 680007)) (lf 14093884494345342271550) (lf 139651063988282)))) (node (node (node (node (lf 1138821) (lf 1135014321366990912) (lf 1138821) (lf 1138821)) (node (lf 61027123585039) (lf 1134999473396383784) (lf 61027123585039) (lf 61027123585039)) (node (lf 9076798002143725928598) (lf 1044909887320358920) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304157569216)) (node (node (lf 81000834017446539126980612) (lf 7527091316375616405520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 67623924949035) (lf 7379562420672666271798) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 91267250126886) (lf 1925315) (lf 1925315)) (lf 3424585)) (node (node (lf 10671562903) (lf 8855220865286147522584) (lf 10671562903) (lf 10671562903)) (node (lf 8412670170696942895236) (lf 1080969471202164800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091627) (lf 3424633)) (node (node (lf 8486322021408760414342) (lf 774706001218994206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434569) (lf 1004417075643023374) (lf 62127843434569) (lf 62127843434569)) (lf 66528306159701) (lf 918841536971112478))) (node (node (node (lf 1006706695) (lf 1144026468625399884) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 7600923344060025405484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 761931) (lf 8707628891700623392780) (lf 761931) (lf 761931)) (lf 3359007)) (node (node (lf 96216999387275) (lf 9371810759746200797200) (lf 96216999387275) (lf 96216999387275)) (node (lf 69823350956087) (lf 1135007169977778230) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 1153029268155433002) (lf 7449927719) (lf 7449927719)) (lf 3539279)) (node (node (lf 86871821664394) (lf 927825091356999704) (lf 86871821664394) (lf 86871821664394)) (node (lf 99135754527527676485861384) (lf 1144024264971386952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826572574799) (lf 3441023)) (node (node (lf 1400875) (lf 9371765731446508404766) (lf 1400875) (lf 1400875)) (node (lf 114912858284177) (lf 1004407181648838694) (lf 114912858284177) (lf 114912858284177)) (lf 1693419988264583272) (lf 94568939520044))) (node (node (node (lf 92918464454791) (lf 1135039060579942512) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446957) (lf 819750793585803310) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956932425629850) (lf 7785037844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326251)) (node (node (lf 7600842271574581174406) (lf 7526983234382605828120) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 106115691307167) (lf 113256140750906) (lf 106115691307167) (lf 106115691307167)) (node (lf 66527500509225) (lf 1044939574940074046) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 794655) (lf 7822320290746845429784) (lf 794655) (lf 794655)) (node (lf 1679437) (lf 1135039055815114848) (lf 1679437) (lf 1679437)) (lf 140203773452463) (lf 107212048171024)) (node (node (lf 26941055131661) (lf 918821191845249054) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 129757338239024) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548) (lf 100066497658934))) (node (node (node (lf 2885804043) (lf 9371630615761105649680) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503578662) (lf 864786794020339758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1040479) (lf 17180262436) (lf 1040479) (lf 1040479)) (lf 3506487)) (node (node (lf 936828446616682632) (lf 6715389545532692463640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17248559295) (lf 7600977398250670227520) (lf 17248559295) (lf 17248559295)) (lf 16040960235) (lf 3342701)) (node (node (lf 88255274378863047984037892) (lf 1080947480969609240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556239) (lf 747674509527793676) (lf 61028197556239) (lf 61028197556239)) (lf 13577312605488510795824) (lf 954870333587488792)) (node (node (lf 1433647) (lf 9371765736944066543656) (lf 1433647) (lf 1433647)) (node (lf 974919) (lf 140752455188542) (lf 974919) (lf 974919)) (lf 141304358953151) (lf 918841539252813888)))) (node (node (node (node (lf 1597579) (lf 954873085252239432) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 7084369473998944649260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120901717) (lf 1153051256106614792) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 112709673787525) (lf 864770297587777552) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957843482) (lf 864791190456238134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 8560172046994641551398) (lf 7047258149) (lf 7047258149)) (lf 3244363)) (node (node (lf 10671546503) (lf 819738698957897752) (lf 10671546503) (lf 10671546503)) (node (lf 6912811079) (lf 1080969471739166784) (lf 6912811079) (lf 6912811079)) (lf 132507057823949) (lf 3187075)) (node (node (lf 22542605918217) (lf 774706005379743774) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 1071979316391034894) (lf 62127843434513) (lf 62127843434513)) (lf 13724936101522781798484) (lf 107212987695134))) (node (node (node (lf 11208302727) (lf 116561319559252) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 864785694508711980) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007691) (lf 8707718963693170966540) (lf 1007691) (lf 1007691)) (lf 3195173)) (node (node (lf 113809185431687) (lf 1080943082923098128) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638576148527) (lf 918839882200645690) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257831) (lf 1153051258388316202) (lf 15638257831) (lf 15638257831)) (lf 3473749)) (node (node (lf 1302559) (lf 83570937249816) (lf 1302559) (lf 1302559)) (node (lf 7969930299079227113608) (lf 1135019264605683788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826438094895) (lf 734170311808974864)) (node (node (lf 32438747488267) (lf 7379562407478526738462) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178579089) (lf 1044957720237375526) (lf 132505178579089) (lf 132505178579089)) (lf 1693419988130267224) (lf 878307492130979886))) (node (node (node (lf 92918464454789) (lf 6420151563962208682000) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446929) (lf 819750796135940142) (lf 62126769446929) (lf 62126769446929)) (node (lf 794717) (lf 129750157590548) (lf 794717) (lf 794717)) (lf 3506477)) (node (node (lf 1140973577) (lf 8855148807692109463576) (lf 1140973577) (lf 1140973577)) (node (lf 140200551833775) (lf 8053850170) (lf 140200551833775) (lf 140200551833775)) (node (lf 132506789388457) (lf 1153035866970128452) (lf 132506789388457) (lf 132506789388457)) (lf 3473761)) (node (node (lf 532497) (lf 8855355973274968883224) (lf 532497) (lf 532497)) (node (lf 59928820162573) (lf 1144052852273938528) (lf 59928820162573) (lf 59928820162573)) (lf 8855513644349823500462) (lf 878297595049787416)) (node (node (lf 59926403964941) (lf 1080950779504492574) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679573217476) (lf 17181597744) (lf 990910679573217476) (lf 990910679573217476)) (lf 1711436585663037532) (lf 109964249595962))) (node (node (node (lf 11476770955) (lf 7084306408210998558736) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 918829987938271278) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826975) (lf 140753326932004) (lf 1826975) (lf 1826975)) (lf 3473723)) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 9298077853035035983936) (lf 1630403) (lf 1630403)) (lf 15772246187) (lf 3375473)) (node (node (lf 30239724216359) (lf 9298239960631389061144) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 950363984375562252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107217) (lf 107212585041944)) (node (node (lf 61026184060971) (lf 7600923341861002149928) (lf 61026184060971) (lf 61026184060971)) (node (lf 1777863) (lf 1044957723055947856) (lf 1777863) (lf 1777863)) (lf 9445881521099734106334) (lf 954870336271843392)))) (node (node (node (node (lf 2483134469) (lf 109964249989192) (lf 2483134469) (lf 2483134469)) (node (lf 105015105904783) (lf 819749698234925100) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510288921) (lf 855760899175383052) (lf 6510288921) (lf 6510288921)) (lf 3162383)) (node (node (lf 918828891648401546) (lf 7379562399781945344016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16913006764) (lf 9371810780636921724982) (lf 16913006764) (lf 16913006764)) (node (lf 7852564517) (lf 855777391849898026) (lf 7852564517) (lf 7852564517)) (lf 3440973)) (node (node (lf 1677893641) (lf 819738701508034584) (lf 1677893641) (lf 1677893641)) (node (lf 15503794375) (lf 1144019866925072448) (lf 15503794375) (lf 15503794375)) (lf 130307497500845) (lf 3416479)) (node (node (lf 57727112241161) (lf 783713203023888414) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 14965669908) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631) (lf 918841537642201128))) (node (node (node (lf 13356032135) (lf 131952334995552) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 927836087681400876) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810643) (lf 91262015537172) (lf 1810643) (lf 1810643)) (lf 3162407)) (node (node (lf 96217938911371) (lf 1080943083460100112) (lf 96217938911371) (lf 96217938911371)) (node (lf 69823216705583) (lf 1080969471201902650) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 104461389774896) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 999886538786652302) (lf 7527136356769936703512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 1135020364117311566) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192090831) (lf 864770297587589136)) (node (node (lf 90068884478223274941366282) (lf 864777996316704798) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080978823360086160) (lf 1004407181917274154) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523833403) (lf 107214061436974))) (node (node (node (lf 110511187435657) (lf 7379382255796850196496) (lf 110511187435657) (lf 110511187435657)) (node (lf 32439284424723) (lf 95663954542638) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369933) (lf 93461844148260) (lf 8389369933) (lf 8389369933)) (lf 3178801)) (node (node (lf 3288473613) (lf 6346436649659320827928) (lf 3288473613) (lf 3288473613)) (node (lf 1144019871287656622) (lf 7527172407557188288576) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1049465172316979368) (lf 1153052360450097232) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162467)) (node (node (lf 303139) (lf 927825092565123096) (lf 303139) (lf 303139)) (node (lf 130306155323533) (lf 74772361117704) (lf 130306155323533) (lf 130306155323533)) (lf 1974385) (lf 864774695634100248)) (node (node (lf 59926403915789) (lf 1080950780041494558) (lf 59926403915789) (lf 59926403915789)) (node (lf 729171) (lf 17181696050) (lf 729171) (lf 729171)) (lf 2089087) (lf 131954482479162))) (node (node (node (lf 13624500363) (lf 7084324422609508073488) (lf 13624500363) (lf 13624500363)) (node (lf 12953510057) (lf 95665565466670) (lf 12953510057) (lf 12953510057)) (node (lf 876647) (lf 1153014974235623462) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 5704458261) (lf 9371720692151699734552) (lf 5704458261) (lf 5704458261)) (node (lf 117111747322053) (lf 8855365002464456196160) (lf 117111747322053) (lf 117111747322053)) (lf 62129722712141) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 9372080980121890029592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125265038) (lf 122604942688268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153054011731837160) (lf 1135014318682636312)) (node (node (lf 34637904994319) (lf 864783495485456424) (lf 34637904994319) (lf 34637904994319)) (node (lf 2023635) (lf 140753327874156) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054) (lf 107215269396544))))) (node (node (node (node (node (lf 90119) (lf 105561169879104) (lf 90119) (lf 90119)) (node (lf 34637770743823) (lf 954855486422417448) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023623) (lf 747672308155727880) (lf 2023623) (lf 2023623)) (lf 141304291885248)) (node (node (lf 3020005381) (lf 7084333429808762830864) (lf 3020005381) (lf 3020005381)) (node (lf 1384601) (lf 100062001053750) (lf 1384601) (lf 1384601)) (node (lf 1876131) (lf 1044926379994775590) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 3691241495) (lf 7600842268271616311320) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172896167502018) (lf 954868682172563520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722466349) (lf 3252619)) (node (node (lf 6715398561535624495238) (lf 8855193846986918133790) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 122605076365326) (lf 62127843434573) (lf 62127843434573)) (lf 7852679219) (lf 864780749256523806))) (node (node (node (lf 13221601413) (lf 112163273048140) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1144008871808286764) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564368537) (lf 7010510422517748121612) (lf 14564368537) (lf 14564368537)) (lf 3473693)) (node (node (lf 43433863667727) (lf 8855301925681393827856) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823350956091) (lf 954863183003811894) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 1062942977795964970) (lf 1892455) (lf 1892455)) (lf 3440975)) (node (node (lf 3959676955) (lf 864774695634288664) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485877828) (lf 1080973869248675912) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9298240007367613317292) (lf 3359103)) (node (node (lf 10920688686960707141640) (lf 7600878300367170224158) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132505178595533) (lf 1004396186532397094) (lf 132505178595533) (lf 132505178595533)) (lf 1144050111280365750) (lf 94568939208748))) (node (node (node (lf 40134926016521) (lf 139648916504672) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055115281) (lf 1135001672419639340) (lf 26941055115281) (lf 26941055115281)) (node (lf 2056395) (lf 936842186350477332) (lf 2056395) (lf 2056395)) (lf 3162411)) (node (node (lf 7600770206283894702214) (lf 711652307900809240) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115691372719) (lf 1144024264971190330) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642313) (lf 140753058463792) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 253977) (lf 864774699392434200) (lf 253977) (lf 253977)) (node (lf 13758980235) (lf 1144030862041153620) (lf 13758980235) (lf 13758980235)) (lf 140203907735727) (lf 79171279937552)) (node (node (lf 1053937981793255562) (lf 900806793335734302) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728659) (lf 104459175182384) (lf 1728659) (lf 1728659)) (lf 17114816755) (lf 900827140072210486))) (node (node (node (lf 1138699) (lf 8855121781696298680336) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 7822284274044454305838) (lf 34638307680295) (lf 34638307680295)) (node (lf 16980353229) (lf 3355836452) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 114908697043081) (lf 756688308335345688) (lf 114908697043081) (lf 114908697043081)) (node (lf 175926223028272) (lf 900825486644019264) (lf 175926223028272) (lf 175926223028272)) (lf 7449960523) (lf 3342691)) (node (node (lf 1400995) (lf 954846691940007960) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 1062972116733624328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457) (lf 918841536568459288)) (node (node (lf 130303739125901) (lf 783718700582027304) (lf 130303739125901) (lf 130303739125901)) (node (lf 974931) (lf 1071979319612260414) (lf 974931) (lf 974931)) (lf 115457101795695841518534718) (lf 900825489529700416)))) (node (node (node (node (lf 1597573) (lf 1144019869408149568) (lf 1597573) (lf 1597573)) (node (lf 91276186993368266130636814) (lf 1144006672785342504) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777753) (lf 140746615554056) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 95117487743115) (lf 819734303461523472) (lf 95117487743115) (lf 95117487743115)) (node (lf 11584834533905444192282) (lf 7527136373262611120182) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990851) (lf 140748628820006) (lf 1990851) (lf 1990851)) (lf 3457353)) (node (node (lf 10268893319) (lf 783709906099617816) (lf 10268893319) (lf 10268893319)) (node (lf 8412670172895966150788) (lf 105561170116672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057873101) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 7084324430306089467934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523123217) (lf 1044957718626762766) (lf 44535523123217) (lf 44535523123217)) (lf 68727597867109) (lf 86867861331998))) (node (node (node (lf 2617319431) (lf 113260637192270) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 7822284272944942678060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1007709) (lf 1153014972490792972) (lf 1007709) (lf 1007709)) (lf 3440927)) (node (node (lf 113809185431691) (lf 900799096754339856) (lf 113809185431691) (lf 113809185431691)) (node (lf 35738356146207) (lf 1144014369366736950) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040927463) (lf 8560226092389193351210) (lf 16040927463) (lf 16040927463)) (lf 3375445)) (node (node (lf 1812111373) (lf 954846689523875864) (lf 1812111373) (lf 1812111373)) (node (lf 114912455598217) (lf 954875277631717452) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574767) (lf 3473791)) (node (node (lf 32438747504683) (lf 864777994169171998) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595473) (lf 1004410480183771174) (lf 132505178595473) (lf 132505178595473)) (lf 1693419988264583256) (lf 107213927219244))) (node (node (node (lf 110510650499207) (lf 138551552344184) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695672337) (lf 7084369475098456277038) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510321749) (lf 104461389774868) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 7600842271574514024582) (lf 7600770210677578252312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 140200686117039) (lf 116554675683386) (lf 140200686117039) (lf 140200686117039)) (node (lf 108807456308923179341512744) (lf 1062953973449588798) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375457)) (node (node (lf 204817) (lf 900803494800850968) (lf 204817) (lf 204817)) (node (lf 44535388921869) (lf 1144046255204073568) (lf 44535388921869) (lf 44535388921869)) (lf 140203773255855) (lf 107212048367632)) (node (node (lf 59926672416811) (lf 8855355976573503766558) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762089264516544363790356) (lf 130849266360368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711436586065756268) (lf 107214598307894))) (node (node (node (lf 5033517067) (lf 7084261372214724771856) (lf 5033517067) (lf 5033517067)) (node (lf 11437512784544503578646) (lf 9298023799943902789678) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778271) (lf 129749620244516) (lf 778271) (lf 778271)) (lf 3359035)) (node (node (lf 114358941237388) (lf 774702702684110872) (lf 114358941237388) (lf 114358941237388)) (node (lf 2105537) (lf 7822338327135587500096) (lf 2105537) (lf 2105537)) (lf 15906726059) (lf 3211631)) (node (node (lf 10773348921001831055364) (lf 83570937561112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 1004393985764278284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488242360368) (lf 83569326448664)) (node (node (lf 26941189349415) (lf 864783491727310888) (lf 26941189349415) (lf 26941189349415)) (node (lf 974871) (lf 1004417079266902084) (lf 974871) (lf 974871)) (lf 141304358887615) (lf 927847087293972544)))) (node (node (node (node (lf 1597587) (lf 109962102308936) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 7379517379178834346028) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973385241) (lf 76973598736396) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 112711552868493) (lf 79171280125968) (lf 112711552868493) (lf 112711552868493)) (node (lf 1581229) (lf 8855301946572114755638) (lf 1581229) (lf 1581229)) (node (lf 7852630117) (lf 8560226090190170095654) (lf 7852630117) (lf 7852630117)) (lf 3293515)) (node (node (lf 12282224791) (lf 7084369463003828371480) (lf 12282224791) (lf 12282224791)) (node (lf 4899528711) (lf 9298239982621621616704) (lf 4899528711) (lf 4899528711)) (lf 132507057823917) (lf 3219847)) (node (node (lf 57727112241189) (lf 6715398556030482104350) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 140752454795278) (lf 53331750395977) (lf 53331750395977)) (lf 2023543) (lf 107212987891742))) (node (node (node (lf 11208351879) (lf 1080980471888609364) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 9371810775139363586092) (lf 35737416622125) (lf 35737416622125)) (node (lf 1007643) (lf 1153049057351761932) (lf 1007643) (lf 1007643)) (lf 3227941)) (node (node (lf 96217938927759) (lf 79172891050000) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638576148511) (lf 927847081589604410) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911015) (lf 129749620244528) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 4228112399) (lf 1134990677303050264) (lf 4228112399) (lf 4228112399)) (node (lf 8560226109437932765320) (lf 1144026463994642508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110621361578709332567834670) (lf 878285499884830736)) (node (node (lf 58827831894059) (lf 7527136360068471586846) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178546321) (lf 1062972118746890278) (lf 132505178546321) (lf 132505178546321)) (lf 8523849851) (lf 918841538044854318))) (node (node (node (lf 110510650499205) (lf 6715299469142098378768) (lf 110510650499205) (lf 110510650499205)) (node (lf 91882494649641645491191848) (lf 819750797746552878) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6241820749) (lf 91262686642212) (lf 6241820749) (lf 6241820749)) (lf 3359023)) (node (node (lf 26939175854089) (lf 711652312061558808) (lf 26939175854089) (lf 26939175854089)) (node (lf 140200551833759) (lf 138546787385402) (lf 140200551833759) (lf 140200551833759)) (node (lf 132506789159081) (lf 1153049061109858372) (lf 132506789159081) (lf 132506789159081)) (lf 3490145)) (node (node (lf 794641) (lf 9298077831044803428376) (lf 794641) (lf 794641)) (node (lf 59928551661581) (lf 1004380791356112904) (lf 59928551661581) (lf 59928551661581)) (lf 9372026984762365821102) (lf 878301993096364056)) (node (node (lf 26941055082509) (lf 86869472444446) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776315090) (lf 17181696048) (lf 120960776315090) (lf 120960776315090)) (lf 17249050861) (lf 116561319460922))) (node (node (node (lf 13624254603) (lf 756683908678221840) (lf 13624254603) (lf 13624254603)) (node (lf 1581239) (lf 927837187193028654) (lf 1581239) (lf 1581239)) (node (lf 12986944728738600517712) (lf 765703199339659302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 3422724115) (lf 774702705234247704) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610) (lf 3408241)) (node (node (lf 56628540153895) (lf 9372026936926361485336) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092566125297862) (lf 1004407179904008204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074449) (lf 1080971123154092056)) (node (node (lf 34637904994343) (lf 7822284270745919422504) (lf 34637904994343) (lf 34637904994343)) (node (lf 2023641) (lf 1071979320820219984) (lf 2023641) (lf 2023641)) (lf 9445881521099733975230) (lf 105559559241763)))) (node (node (node (node (lf 2483200005) (lf 1144024269602144328) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746027) (lf 9371765739143089799212) (lf 131404458746027) (lf 131404458746027)) (node (lf 8120901705) (lf 1062926485121433612) (lf 8120901705) (lf 8120901705)) (lf 3293461)) (node (node (lf 918828891447050372) (lf 7527136352371890192400) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 900819987475267638) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1044928579018031146) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 118757524684936) (lf 8855256894083166552088) (lf 118757524684936) (lf 118757524684936)) (node (lf 13490512007) (lf 9372081002112122585152) (lf 13490512007) (lf 13490512007)) (lf 139104127393965) (lf 3441021)) (node (node (lf 26940786647049) (lf 819741997492781086) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 122608297689108) (lf 53331750363153) (lf 53331750363153)) (lf 17114783987) (lf 92369916264488))) (node (node (node (lf 7305658333200028598407) (lf 131954482479200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 8855364991469339918380) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810635) (lf 91262686642196) (lf 1810635) (lf 1810635)) (lf 3211559)) (node (node (lf 113810124955787) (lf 6198817661073102192664) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216705567) (lf 105561169854522) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 140750239547440) (lf 66528037642343) (lf 66528037642343)) (lf 3424599)) (node (node (lf 999903581552459926) (lf 7600923333064909127704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1144027563506270286) (lf 1663051) (lf 1663051)) (lf 132507192090799) (lf 864780748316999696)) (node (node (lf 96218878664843) (lf 8855301933377975222302) (lf 96218878664843) (lf 96218878664843)) (node (lf 696403) (lf 1062972119015325738) (lf 696403) (lf 696403)) (lf 8255332411) (lf 107214061633582))) (node (node (node (lf 110512261177481) (lf 7526956208386795044880) (lf 110512261177481) (lf 110512261177481)) (node (lf 63225878470707) (lf 95665565155374) (lf 63225878470707) (lf 63225878470707)) (node (lf 761933) (lf 855777391849848868) (lf 761933) (lf 761933)) (lf 3211569)) (node (node (lf 3288473609) (lf 6715371531134182948888) (lf 3288473609) (lf 3288473609)) (node (lf 1144019871287656606) (lf 7600959383852160712768) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1080992019110232232) (lf 1153051262549065832) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195235)) (node (node (lf 319523) (lf 9298086838244058185752) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 122604673695752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856946281) (lf 864780748853870616)) (node (node (lf 11068262641749675245580) (lf 7084324435803647606824) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 729159) (lf 1004410481794383934) (lf 729159) (lf 729159)) (lf 14093884496544902529118) (lf 13087211578))) (node (node (node (lf 7453250302387237781643) (lf 774698307187736592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953510041) (lf 1135002771931267118) (lf 12953510041) (lf 12953510041)) (node (lf 106994141370981130044981282) (lf 91262820941862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 5704425477) (lf 6715398552731947221016) (lf 5704425477) (lf 5704425477)) (node (lf 112713432342661) (lf 927847084408291392) (lf 112713432342661) (lf 112713432342661)) (lf 68727060930661) (lf 3506545)) (node (node (lf 88859811120685952419553314) (lf 6420223629252828135454) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 140746884276236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1085498367919587536) (lf 1144003925751349272)) (node (node (lf 61027123601455) (lf 9371810772940340330536) (lf 61027123601455) (lf 61027123601455)) (node (lf 1728663) (lf 140753462091886) (lf 1728663) (lf 1728663)) (lf 141304359002353) (lf 1080969474624847936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107215269593152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 1080956277062631464) (lf 61026049810447) (lf 61026049810447)) (node (lf 1630359) (lf 8560036922513145774088) (lf 1630359) (lf 1630359)) (lf 1157564759124345024)) (node (node (lf 5167489029) (lf 783705506442493968) (lf 5167489029) (lf 5167489029)) (node (lf 105565331456152) (lf 100063611666486) (lf 105565331456152) (lf 105565331456152)) (node (lf 1925351) (lf 1062940778772693030) (lf 1925351) (lf 1925351)) (lf 3375433)) (node (node (lf 3691175943) (lf 7822203197156533583896) (lf 3691175943) (lf 3691175943)) (node (lf 7822338331541218279556) (lf 9298113881832055013440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792233005) (lf 3375481)) (node (node (lf 8486322024707362447522) (lf 756691606870229022) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523155985) (lf 1004407180038225934) (lf 44535523155985) (lf 44535523155985)) (lf 137455464243410) (lf 878307491057238046))) (node (node (node (lf 107761535877253) (lf 1080976073842098252) (lf 107761535877253) (lf 107761535877253)) (node (lf 131404458745999) (lf 7379562415175108132908) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564270233) (lf 765688905688498188) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 81604190059559036492267526) (lf 864770301345923088) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35738356211759) (lf 1080963973644025910) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449944167) (lf 8707718980185845383210) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 10671579283) (lf 900803493190123544) (lf 10671579283) (lf 10671579283)) (node (lf 99135164195684672269221896) (lf 109959216627784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1957999) (lf 3383707)) (node (node (lf 10920940892388331929608) (lf 819742000042917918) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912858316945) (lf 122606686961702) (lf 114912858316945) (lf 114912858316945)) (lf 66528440393833) (lf 864785697394393132))) (node (node (node (lf 40134926082057) (lf 139651063988320) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695672361) (lf 1144008871808598060) (lf 62125695672361) (lf 62125695672361)) (node (lf 1663131) (lf 93466273333268) (lf 1663131) (lf 1663131)) (lf 3195179)) (node (node (lf 7600842263877932630150) (lf 7084261376612771282968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115691372703) (lf 112156629106746) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642281) (lf 140753326932016) (lf 66528037642281) (lf 66528037642281)) (lf 3440987)) (node (node (lf 253969) (lf 9298023787849274884120) (lf 253969) (lf 253969)) (node (lf 15772278987) (lf 9372081013107238862932) (lf 15772278987) (lf 15772278987)) (lf 132507191861423) (lf 89619862126608)) (node (node (lf 1417261) (lf 8855337962174994251806) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 122608297689136) (lf 1744981) (lf 1744981)) (lf 17114816747) (lf 918841538581725238))) (node (node (node (lf 1006739467) (lf 684626316250775568) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 864786792409727022) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 127550328537124) (lf 794719) (lf 794719)) (lf 3408183)) (node (node (lf 79724123619464) (lf 9297915701458217795608) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581247) (lf 9298059838636526469184) (lf 1581247) (lf 1581247)) (lf 7449960491) (lf 3342697)) (node (node (lf 10773096719422698307588) (lf 9298113859841822457880) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854109071898083468) (lf 1071979315988381704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849) (lf 927848735823216664)) (node (node (lf 15906218125) (lf 9371729708147047514152) (lf 15906218125) (lf 15906218125)) (node (lf 679959) (lf 122608298131518) (lf 679959) (lf 679959)) (lf 141304358985919) (lf 900827140743299136)))) (node (node (node (node (lf 1138823) (lf 1144021520621748288) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 7084333445201925619756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510288981) (lf 1153025967338799112) (lf 6510288981) (lf 6510288981)) (lf 3285391)) (node (node (lf 112709673787531) (lf 819734305072136208) (lf 112709673787531) (lf 112709673787531)) (node (lf 11585104751532957909034) (lf 7600923349557583544374) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8929278100447367282850) (lf 1153025969352065062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490121)) (node (node (lf 12282175639) (lf 9297942723055982067736) (lf 12282175639) (lf 12282175639)) (node (lf 1630279) (lf 1135012667535917120) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 3473785)) (node (node (lf 1384489) (lf 774706003769131038) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 1062972117136277518) (lf 62128917192783) (lf 62128917192783)) (lf 68727597867093) (lf 89620801650718))) (node (node (node (lf 2617368583) (lf 113262784675918) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260750) (lf 864785692898099244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 680011) (lf 1062926485121531916) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 87420906365063) (lf 918813495263854608) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823350956079) (lf 1144014369366933558) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577798375) (lf 1153035865225297962) (lf 16577798375) (lf 16577798375)) (lf 3391829)) (node (node (lf 172045) (lf 83569326637080) (lf 172045) (lf 172045)) (node (lf 128106595131529) (lf 1080976068271931468) (lf 128106595131529) (lf 128106595131529)) (lf 62129856700463) (lf 3506559)) (node (node (lf 32438613270539) (lf 86867861520414) (lf 32438613270539) (lf 32438613270539)) (node (lf 132505178579145) (lf 936839987528859686) (lf 132505178579145) (lf 132505178579145)) (lf 13872496543863466164312) (lf 107213927415852))) (node (node (node (lf 110511187370119) (lf 5829855753602429288464) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416572945) (lf 7527091332868290822190) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321741) (lf 140750239547412) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 1187857) (lf 7822131139562495524888) (lf 1187857) (lf 1187857)) (node (lf 140200686117023) (lf 1144030862041055290) (lf 140200686117023) (lf 140200686117023)) (node (lf 132506789404841) (lf 1153052359242137662) (lf 132506789404841) (lf 132506789404841)) (lf 3408225)) (node (node (lf 532505) (lf 7822338305145354944536) (lf 532505) (lf 532505)) (node (lf 59928551710733) (lf 138546787582048) (lf 59928551710733) (lf 59928551710733)) (lf 9372026984762366017742) (lf 878296495538143256)) (node (node (lf 24741897609229) (lf 927828391100006430) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 130856849883184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1711436586065756252) (lf 105564055535674))) (node (node (node (lf 9597722763) (lf 711647912404434960) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503480342) (lf 9371810776238875213870) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 1062953972912341028) (lf 1827023) (lf 1827023)) (lf 3391803)) (node (node (lf 114358941237384) (lf 7084324427007554584600) (lf 114358941237384) (lf 114358941237384)) (node (lf 614467) (lf 918839883542921280) (lf 614467) (lf 614467)) (lf 16040943787) (lf 3244399)) (node (node (lf 10773348923200854310916) (lf 1134990677303361560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100948774286038799349235726) (lf 1004396184787566604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312604388730732592) (lf 89620398997528)) (node (node (lf 34637904994347) (lf 92365419659304) (lf 34637904994347) (lf 34637904994347)) (node (lf 103367511432038938879508502) (lf 1044957722250641476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204578824383) (lf 927848738507571264)))) (node (node (node (node (lf 7158066364012550996100) (lf 109964249792584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 7527091331768779194412) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288969) (lf 765688905285795852) (lf 6510288969) (lf 6510288969)) (lf 3514795)) (node (node (lf 774698310208405636) (lf 79172890738704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2072769) (lf 864791192066850870) (lf 2072769) (lf 2072769)) (node (lf 7315693605) (lf 936839989743452198) (lf 7315693605) (lf 7315693605)) (lf 3375437)) (node (node (lf 1253401) (lf 7600878297068635340824) (lf 1253401) (lf 1253401)) (node (lf 5302181895) (lf 9372026958916594040896) (lf 5302181895) (lf 5302181895)) (lf 139104396091597) (lf 3375485)) (node (node (lf 26940786663433) (lf 783713200473751582) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 5570330644) (lf 62127843418185) (lf 62127843418185)) (lf 8523817079) (lf 878307491728326696))) (node (node (node (lf 13355835527) (lf 116561319755860) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 900814489917128748) (lf 26941189365777) (lf 26941189365777)) (node (lf 104576584825608356753915930) (lf 1153051256375050252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309861)) (node (node (lf 113810124972175) (lf 1134986279256850448) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216705591) (lf 954868679756480570) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781927) (lf 936853181466918960) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 86441664369572064459407374) (lf 1143997876692008984) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262138234951729288) (lf 954876377143345230) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110621361574202983892762670) (lf 878297594512916496)) (node (node (lf 90067113590792198824411146) (lf 7600923336363444011038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080978823360118984) (lf 140752454991910) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389615675) (lf 954870335063883822))) (node (node (node (lf 110511187370117) (lf 684626312090026000) (lf 110511187370117) (lf 110511187370117)) (node (lf 91882494582086001678942224) (lf 864786790262194222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8389369941) (lf 1044926379994693668) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 3288473615) (lf 9297870665461944008728) (lf 3288473615) (lf 3288473615)) (node (lf 140200551768223) (lf 139646433230906) (lf 140200551768223) (lf 140200551768223)) (node (lf 1080992019110461640) (lf 8781695128555888640080) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795)) (node (node (lf 794689) (lf 9371864807339775852568) (lf 794689) (lf 794689)) (node (lf 100344237589254090412032012) (lf 74772361019400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9372026984762097385646) (lf 89620398686232)) (node (node (lf 59926672416805) (lf 1134993975838244894) (lf 59926672416805) (lf 59926672416805)) (node (lf 118761551708356) (lf 122608297689138) (lf 118761551708356) (lf 118761551708356)) (lf 17249050845) (lf 10939531322))) (node (node (node (lf 11476787339) (lf 9371702673355143708688) (lf 11476787339) (lf 11476787339)) (node (lf 1499305) (lf 954858784957300782) (lf 1499305) (lf 1499305)) (node (lf 843877) (lf 7010528451209908797478) (lf 843877) (lf 843877)) (lf 3522875)) (node (node (lf 3422740499) (lf 774702706844860440) (lf 3422740499) (lf 3422740499)) (node (lf 1613893) (lf 7822347334334842257472) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3441009)) (node (node (lf 30239724199943) (lf 1134990677303558168) (lf 30239724199943) (lf 30239724199943)) (node (lf 8191291231262545068174) (lf 1044957718492545036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363537) (lf 107212585238552)) (node (node (lf 26941189316623) (lf 864783493874843688) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777815) (lf 1071986468652433516) (lf 1777815) (lf 1777815)) (lf 9445881521099197104318) (lf 105564055797824)))) (node (node (node (node (lf 4630683653) (lf 954875282128011340) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 864785690750566444) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973286937) (lf 76973598867468) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 918828891648401540) (lf 7600923328666862616592) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35738356244535) (lf 9371846809433940754486) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 1062942977795948586) (lf 15638241477) (lf 15638241477)) (lf 3490125)) (node (node (lf 1269787) (lf 819738703118647320) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 918844281589432392) (lf 13893165191) (lf 13893165191)) (lf 9298240007368016167116) (lf 3473789)) (node (node (lf 57727649128485) (lf 7084369466302363254814) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843385361) (lf 129757338238996) (lf 62127843385361) (lf 62127843385361)) (lf 16577880247) (lf 107213658783784))) (node (node (node (lf 1122313) (lf 10939727968) (lf 1122313) (lf 1122313)) (node (lf 35737416622097) (lf 954857685445673004) (lf 35737416622097) (lf 35737416622097)) (node (lf 2056413) (lf 855775192826560532) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 96217938911367) (lf 6346391613663047041048) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307647519) (lf 1135012667535654970) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500755017) (lf 1044949469739221040) (lf 66527500755017) (lf 66527500755017)) (lf 3473751)) (node (node (lf 999903581552459918) (lf 7822284261949826400280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302231115) (lf 1080980466318442580) (lf 5302231115) (lf 5302231115)) (lf 140203907735783) (lf 864770297789153296)) (node (node (lf 783720904639398026) (lf 864777997927317534) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 1071979318270083114) (lf 1745107) (lf 1745107)) (lf 8255266875) (lf 107214597996598))) (node (node (node (lf 7379454313395251101828) (lf 7600743184681767469072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11289920813158002606098) (lf 7379562416274619760686) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1024093) (lf 936842186350477348) (lf 1024093) (lf 1024093)) (lf 3244337)) (node (node (lf 79724190736521) (lf 756688304174596120) (lf 79724190736521) (lf 79724190736521)) (node (lf 1144019871287591070) (lf 7822320312737077985344) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1080992018976014504) (lf 1153052362060709992) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3228003)) (node (node (lf 352291) (lf 9371873814539030609944) (lf 352291) (lf 352291)) (node (lf 8117504253868195217548) (lf 122604673712136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946257) (lf 864774695835664408)) (node (node (lf 11068532859376786292748) (lf 774711501327269928) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 974937) (lf 1004417078864248894) (lf 974937) (lf 974937)) (lf 14093884496544902398014) (lf 138551552344122))) (node (node (node (lf 1155085) (lf 774698308798349328) (lf 1155085) (lf 1155085)) (node (lf 12282306713) (lf 1144009971320225838) (lf 12282306713) (lf 12282306713)) (node (lf 1892581) (lf 855775192826642470) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 10182981044251920580612) (lf 783709901938868248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111478853765) (lf 9298086860234290741312) (lf 117111478853765) (lf 117111478853765)) (lf 62129722662989) (lf 3178869)) (node (node (lf 88859811084653856798556166) (lf 7084306415907579953182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 140752454778892) (lf 1712209) (lf 1712209)) (lf 1153054011731837136) (lf 1144021517937393688)) (node (node (lf 61026184060943) (lf 900812290893873192) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827015) (lf 747672307484622856) (lf 1827015) (lf 1827015)) (lf 141304358904001) (lf 1080971125838446656))))) (node (node (node (node (node (lf 1106053) (lf 1135012670153392192) (lf 1106053) (lf 1106053)) (node (lf 61027123585063) (lf 92367030583336) (lf 61027123585063) (lf 61027123585063)) (node (lf 2023575) (lf 765686706665242632) (lf 2023575) (lf 2023575)) (lf 141304291786944)) (node (node (lf 5167751181) (lf 7084369458605781860368) (lf 5167751181) (lf 5167751181)) (node (lf 34638576115755) (lf 1144014369366425654) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892547) (lf 1071947978161651750) (lf 1892547) (lf 1892547)) (lf 3408201)) (node (node (lf 10268893331) (lf 783709904489005080) (lf 10268893331) (lf 10268893331)) (node (lf 8412634141899923931268) (lf 9371900858127027437632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110016382146554406048989228) (lf 3408249)) (node (node (lf 8486285992611741450374) (lf 6715389548831227346974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412361) (lf 1004410478573158414) (lf 53331750412361) (lf 53331750412361)) (lf 68727597867123) (lf 900827138461597726))) (node (node (node (lf 1105927) (lf 112163273244748) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 7527136367765052981292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311240331416) (lf 7010528436916257636364) (lf 119311240331416) (lf 119311240331416)) (lf 3522845)) (node (node (lf 87420906365067) (lf 9298023783451228373008) (lf 87420906365067) (lf 87420906365067)) (node (lf 35738356211743) (lf 100063611977782) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274535) (lf 1153025969620500522) (lf 7047274535) (lf 7047274535)) (lf 3490127)) (node (node (lf 10671579275) (lf 918817891968040984) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 1135017065582428232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856897071) (lf 3408255)) (node (node (lf 127554691580040) (lf 819742001653530654) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178595529) (lf 855775194236043302) (lf 132505178595529) (lf 132505178595529)) (lf 13872496543863466164312) (lf 878307491996762156))) (node (node (node (lf 84122371432583) (lf 131954482544752) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416605713) (lf 1080958476622889004) (lf 35737416605713) (lf 35737416605713)) (node (lf 2056347) (lf 7785021460) (lf 2056347) (lf 2056347)) (lf 3244331)) (node (node (lf 7600842271574581174410) (lf 7379409281792660979736) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 140200686117047) (lf 1144026463994478650) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129453998121) (lf 8560226103384309628990) (lf 62129453998121) (lf 62129453998121)) (lf 3490139)) (node (node (lf 532511) (lf 9371810764144247308312) (lf 532511) (lf 532511)) (node (lf 13893197963) (lf 131949449314400) (lf 13893197963) (lf 13893197963)) (lf 140203773485231) (lf 79171280199696)) (node (node (lf 26941055131685) (lf 900806794946347038) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 116012436029488) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 954870335600754742))) (node (node (node (lf 2885787659) (lf 9297843639466133225488) (lf 2885787659) (lf 2885787659)) (node (lf 11437260579116744491030) (lf 8855301942174068244526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778319) (lf 129749620228132) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 936828446616682632) (lf 6420241640352802766872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17248559295) (lf 9371846814931498893376) (lf 17248559295) (lf 17248559295)) (lf 7181262891) (lf 3178861)) (node (node (lf 10773348923201055662114) (lf 9371900836136794882072) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535523139655) (lf 1004380791624548364) (lf 44535523139655) (lf 44535523139655)) (lf 62129722695729) (lf 954852741401444376)) (node (node (lf 129753983303820) (lf 819747497601056808) (lf 129753983303820) (lf 129753983303820)) (node (lf 778263) (lf 140750239719486) (lf 778263) (lf 778263)) (lf 141304358953199) (lf 918839888039215168)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 783720899605282860) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 95117487743109) (lf 9371765723749927010320) (lf 95117487743109) (lf 95117487743109)) (node (lf 11585104751532957909018) (lf 7822284278442500816950) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 7674728331454972461094) (lf 7852597349) (lf 7852597349)) (lf 3539273)) (node (node (lf 10671546515) (lf 9371729699350954491928) (lf 10671546515) (lf 10671546515)) (node (lf 5302198343) (lf 1144019866924875840) (lf 5302198343) (lf 5302198343)) (lf 139104396091621) (lf 3506553)) (node (node (lf 26940786663461) (lf 8855211861385427648542) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 1071934784022405134) (lf 53331750412305) (lf 53331750412305)) (lf 66528306045013) (lf 86867861594142))) (node (node (node (lf 9597689991) (lf 116559172075604) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 8855301941074556616748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1007699) (lf 140746883989516) (lf 1007699) (lf 1007699)) (lf 3178789)) (node (node (lf 96216999387271) (lf 954842292282884112) (lf 96216999387271) (lf 96216999387271)) (node (lf 69823350956063) (lf 900825483422728250) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 1153049059365027882) (lf 15638257863) (lf 15638257863)) (lf 3424597)) (node (node (lf 1279072873453092876) (lf 1080947480969297944) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 128107132035209) (lf 112158239883340) (lf 128107132035209) (lf 128107132035209)) (lf 61029808201775) (lf 3539327)) (node (node (lf 58827831877675) (lf 1144001175226892318) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 1004417077253636134) (lf 114912724066449) (lf 114912724066449)) (lf 1693419988264484952) (lf 107214061125678))) (node (node (node (lf 84122371432581) (lf 6346364587667236257808) (lf 84122371432581) (lf 84122371432581)) (node (lf 62126769446953) (lf 7600878309163263246382) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389402717) (lf 140753058463764) (lf 8389402717) (lf 8389402717)) (lf 3457325)) (node (node (lf 9346855575561) (lf 711652310450946072) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642808479) (lf 131948912312378) (lf 105015642808479) (lf 105015642808479)) (node (lf 132506789388489) (lf 8560226106682844512324) (lf 132506789388489) (lf 132506789388489)) (lf 3440993)) (node (node (lf 794649) (lf 918817893310365720) (lf 794649) (lf 794649)) (node (lf 59928820162629) (lf 139646433427552) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017710) (lf 783715955561054232)) (node (node (lf 59926403964965) (lf 954849988864278558) (lf 59926403964965) (lf 59926403964965)) (node (lf 990910679573217476) (lf 17180549168) (lf 990910679573217476) (lf 990910679573217476)) (lf 1711436586065690716) (lf 107215269134394))) (node (node (node (lf 10403029131) (lf 6715371526736136437776) (lf 10403029131) (lf 10403029131)) (node (lf 12819292327) (lf 900815589428756526) (lf 12819292327) (lf 12819292327)) (node (lf 2089183) (lf 104461389774884) (lf 2089183) (lf 2089183)) (lf 3440955)) (node (node (lf 114358941221000) (lf 7379472332187444281368) (lf 114358941221000) (lf 114358941221000)) (node (lf 1614019) (lf 918839885153534016) (lf 1614019) (lf 1614019)) (lf 16846250155) (lf 3285391)) (node (node (lf 1368103) (lf 1143997876692320280) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 122604942131212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419363565) (lf 83569326710808)) (node (node (lf 26941189349391) (lf 7379562412976084877352) (lf 26941189349391) (lf 26941189349391)) (node (lf 1827033) (lf 1071979320014913604) (lf 1827033) (lf 1827033)) (lf 140204310388927) (lf 954868685058244672)))) (node (node (node (node (lf 2483101701) (lf 1080973874818842696) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 819749696624312364) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967257) (lf 76969035464716) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 918813498284261508) (lf 1143993478645497872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2072749) (lf 9298023804341949300790) (lf 2072749) (lf 2072749)) (node (lf 7852564549) (lf 93461844197418) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 13745439023113) (lf 7822239225953552613400) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893181639) (lf 1135012667536113728) (lf 13893181639) (lf 13893181639)) (lf 132507057627309) (lf 3391869)) (node (node (lf 57727649128487) (lf 7084333437505344225310) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192781) (lf 5570428948) (lf 62128917192781) (lf 62128917192781)) (lf 8121147447) (lf 900827139132686376))) (node (node (node (lf 11208417415) (lf 1144030866671910996) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 918828888426643500) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827037) (lf 140747018207246) (lf 1827037) (lf 1827037)) (lf 3326245)) (node (node (lf 113811198713999) (lf 1143993478645809168) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576082975) (lf 105559559241786) (lf 34638576082975) (lf 34638576082975)) (node (lf 15503777959) (lf 1044939574134423600) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 105014031999119) (lf 7379562404179991855128) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769480) (lf 113257751511118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735787) (lf 107212047859728)) (node (node (lf 90068884532267570048622626) (lf 7822284265248361283614) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 941365585509941392) (lf 122606955397162) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833451) (lf 95668451147822))) (node (node (node (lf 92919001391241) (lf 7084234350616960499728) (lf 92919001391241) (lf 92919001391241)) (node (lf 91882494649641645356941328) (lf 927837185984905262) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 761941) (lf 93461709930532) (lf 761941) (lf 761941)) (lf 3506479)) (node (node (lf 26939175837705) (lf 9371657641756916432920) (lf 26939175837705) (lf 26939175837705)) (node (lf 864796144030826654) (lf 139646433427514) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1080992019110461608) (lf 1153049061915164752) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539297)) (node (node (lf 6509764625) (lf 7822347312344609701912) (lf 6509764625) (lf 6509764625)) (node (lf 100344827939109294114947084) (lf 1004396184519131144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9372022478413690945710) (lf 107212584730648)) (node (node (lf 59926672416781) (lf 1144001175227203614) (lf 59926672416781) (lf 59926672416781)) (node (lf 120960574963908) (lf 129757338239026) (lf 120960574963908) (lf 120960574963908)) (lf 1153060609606910172) (lf 13087014970))) (node (node (node (lf 11476885643) (lf 6715389541134645952528) (lf 11476885643) (lf 11476885643)) (node (lf 1499289) (lf 1080959575597514798) (lf 1499289) (lf 1499289)) (node (lf 876645) (lf 7231889380094826070054) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 115459056910483) (lf 9297933715856727310360) (lf 115459056910483) (lf 115459056910483)) (node (lf 46734412161093) (lf 927847082797678656) (lf 46734412161093) (lf 46734412161093)) (lf 68727060930667) (lf 3457393)) (node (node (lf 56628540203047) (lf 1143997876692516888) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 1071979316256817164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419347153) (lf 1134996726496591896)) (node (node (lf 61026184060967) (lf 8855301938875533361192) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728711) (lf 140753326932051) (lf 1728711) (lf 1728711)) (lf 9445881518900173848766) (lf 105559559266368)))) (node (node (node (node (lf 9463472261) (lf 954875284275494988) (lf 9463472261) (lf 9463472261)) (node (lf 105015105872015) (lf 94564442914860) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901657) (lf 140746883891212) (lf 8120901657) (lf 8120901657)) (lf 3391773)) (node (node (lf 1171471) (lf 7822284257551779889168) (lf 1171471) (lf 1171471)) (node (lf 35738356244527) (lf 918834385984782390) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 1071950177184907306) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 253979) (lf 9297978751853001097240) (lf 253979) (lf 253979)) (node (lf 8486430125394151096454) (lf 927851480844189768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298240007368016167084) (lf 3506557)) (node (node (lf 57727112224777) (lf 7379517371482252951582) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 122608297689124) (lf 62128917192721) (lf 62128917192721)) (lf 17114783975) (lf 1080971124227833896))) (node (node (node (lf 22541666230281) (lf 13087211616) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446959) (lf 1080958476085887020) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810587) (lf 936839987327189012) (lf 1810587) (lf 1810587)) (lf 3424553)) (node (node (lf 113810124955783) (lf 6420178589958019465240) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823216672815) (lf 1144019866924613690) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500754985) (lf 1071971067906097200) (lf 66527500754985) (lf 66527500754985)) (lf 3490135)) (node (node (lf 999903581552427150) (lf 864774697781821464) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 99740291179273090748661770) (lf 116556286394452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058031) (lf 878307490117713936)) (node (node (lf 1053937981860438178) (lf 9298023791147809767454) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1728707) (lf 140752455024682) (lf 1728707) (lf 1728707)) (lf 17114833147) (lf 864791194952532022))) (node (node (node (lf 7379454317793767399558) (lf 7822104113566684741648) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920815357025861650) (lf 7527136368864564609070) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832804045) (lf 1062942977795899428) (lf 14832804045) (lf 14832804045)) (lf 3162419)) (node (node (lf 114908697059469) (lf 7084306412609045069848) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581121) (lf 900825485033406528) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 140753058562152) (lf 1925227) (lf 1925227)) (lf 3260771)) (node (node (lf 417827) (lf 954846690329395224) (lf 417827) (lf 417827)) (node (lf 8707800064226900869260) (lf 855758701561626632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946225) (lf 878307490654584856)) (node (node (lf 11611234445) (lf 783718698031890472) (lf 11611234445) (lf 11611234445)) (node (lf 729111) (lf 1044957721847988286) (lf 729111) (lf 729111)) (lf 14093884496544365527102) (lf 139648916504634))) (node (node (node (lf 3020038157) (lf 9371720687753653223440) (lf 3020038157) (lf 3020038157)) (node (lf 1581225) (lf 1080959576134516782) (lf 1581225) (lf 1581225)) (node (lf 1925349) (lf 882796790993518630) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 1237015) (lf 7084333434206809341976) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 954868680561950784) (lf 125908377247941) (lf 125908377247941)) (lf 68727060930637) (lf 3277173)) (node (node (lf 88859811120682653817520134) (lf 7379454321087469649950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523156041) (lf 1004396184921784334) (lf 44535523156041) (lf 44535523156041)) (lf 1153054011731804368) (lf 878297595452440606)) (node (node (lf 34637770743847) (lf 918826689403387944) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023647) (lf 74770012209160) (lf 2023647) (lf 2023647)) (lf 141304291885296) (lf 105561169854499))))))
set_option maxRecDepth 524288 in
private def p21568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111443c8a25141a28a41c684730d961b4c39286d50d3e1c3c3d385af1422164c1f482d30bf204fc292809f06e1283623883170752346243cc4c5082e11942388d2b07321b4c36a870f0df61e9c50882d30b4217e409f8525016615ac11d8a0c8f4f165c2d747a5945e11c43d288d9027604e416982d50bd602b405a8a11141a060c514823b0a5a05c4643460f9462105c2288465143a28cc2df88d90c7228442cb87a7098a16bc384870b0d9e11cc0a9860f071a21e405a8a288f4f28745198451145e356c0848d890b7e362c5148d871462236420b8465021211c43d287a7144a13246c2830f1b1e0ec4513833d14561c9434f836d06d6027c29281390be2049409383f31b23350c08d4a2b8d0a0c8c17b8d331455363e2df8d8b145236446c7463988e20b4c31c4d8f8b7e362c5148a25061e28c446c84c91b1e14941b5869f0e4a1a1434a8327007a175c27a8515144e03bc03e83569b230cf46ae8a269b1f28c446c8a25099216fc23887a50be217d42d0859f05aa2844506818502e2324c26c8d8d8a1e175a6c5c4710a8202d42f884031a4d361e08484711462236421f846308c204e45138a2b013e02d45148d87144a36262128d7e9b0f0cf41c0841708ca132417b830f06460db46bdcd6b0d09287650e88d9146235ec5164ce588e233926c2c37d08e21e943d38393070e289c5148515016a0d0409c837506c20494093831d1b07024400a4d7b8b2a105c6bd85af099228946c08d5a99cb03046724d81884a04246bfc05902350f2e1dd83ca9af716e423487050e4a1c8c2ee8d5b021235ea6bec33d06ad35ee238829b057204fc0598a0c9af313146614d7785ee334a6bac30f064d1bd62b687090e161bd2307c39707320e345138a2519ce28a2002c0050d92183a699c3bd08c234ca6b9c0591ae30ecc0764d21862e34826b7c42500b203bc076806d0136008c1988d6d880a046a359c6d50d6535ae392869e9ad30afc6a94d6188de35826b3c6630cf135961ef83dd04d90be61de82f89ac7132420d8043061e0e2c1934d5582aa35526b0c5fb0a8617d237bc6f90ded357e2318d5d8a2a175a6adc15310f11bbe1de84610ddd35660aa898c9aaf05545204d55829a23ca1e9c3bd08c20f4a6a9c17104d9195637c865491db053c4764d518b56352e6a587169a9f35142d54d47877603e46a34d4d8a8618222e4c4550b91352e38c87068b9316cc2ca83bb082216342e44d498776351e2c683cc9a17108c68b46ad887e10dc68545c9879a1ab435987190daa1c1c393871f0b4e176c2ad85c89a8b33ac3834d43809e011c00a4d418b2a33d269fc26b1a7b0a3c69dc6651a731c643364d018b663402331c7250cc5151e2a38d349a6f341438246b78e4a1adc1f64d358b36167c2464d3388460f4a340c6830d0134c639586a58df21a924eec45d13b716342e648d993b627740a7828111b1276e4ed815513b934be20d8d2d898616ba695c415073211ca694c0b519cd349e1d583788b8314242e085d69a4b02dc67346678e16199a691c7251a45191632287229a4719e41714d218a820dca68fc46f059a17cc223813a9a3b17142e1848c9a370f042e185849a3302d41ba4d17877a117c1e94d15877a0f4a1e7c3bd079d344e36a86d280c311bc16a85430bed017e02f800700c115262a38549091934462da85cc9a1f14dc29e848c9a1b11c41628d0b822604ea684c127014e04e2683c6cb1a0b1c943914d0388d2166415485dc9a0311a42cc82c10bb933fe2cc82a919e933f638c87168d5f1abc2e6870b0e3533ee3568cf98e321a1a67bc70b0d5d33d623485b30c761774674c717138f1c6439346ed99d21c5a316c6d50c59187e38c861e8dcf1b4c36a870e8c8b1c9433c463b8b6617321e8c12702750be622f82f907a112de25b84b5081118e62d085f28073058425b803883c7058c0f1453382c601c40ef81c0836f056414381cf036d11e6376853283c713ac03881e303810276373863081330264004809c88ef13941028069037111d6016820102b211dc0be847508f2059c4e289c688ef056431c863b0e221c4c317864502ce11dc4e34cf382a623824e3c069040206e24c5c98b029228b24e2c6290c5d06d60f7806902b2071c0da470388421022380c49b09ad00e601c81888dff1c9438246ef88420f4a32fc7110cbd1846308870086170bbc18546e98dde1bfa0c3c033030d1b9e389865a8c27184c37446e38e2218e236ec6e70a0d1986324864388f6184c37141b789c206da319c6390e22196230dc7130c89183630686608c23184430d46298e22190a1b2c45f06b50d7e1b2843b06bd0d0e1a183608c2f1b2430b460b8e0618ca291c4f100f20702290c60b0dba11ea064c52108fe148a063c7250c510036063800d0191261625984e90aad25fe384870b0cf9137626e897f138e13144e249838e1a1a2e37c868a89bb13744c284c31305137626384c913b1136e26e847d09b530060cb818f180133c62368ce499df085c276855096e32dc45b984088673049c00a431986320c6c0c5433386720fc41994ced8d9a33ae38c86ac80f7049c03d46218d5e1c2c3104ce98e321b32353c33d06a9185630a86a699cf11b418b834107420dd2672c31706f1155627681c28aa71554242855299c701dc0e04ce1883e16aa039c06f00e611220b4c15902d1) (ReplayFast.packedGroup 6 0x34226c9c6a50da1363e1c087088f4b1e9414184389b17100c1bd4d8785a604ea6c2c2f506a935ee23481010b321ae439685da9a630dac69885da9af3101c09d469b8b420b4c2fc462386ae1a6c3114d5d8b6616546ae4d698a56177a6b0c3eb0b55357629485da87db10c42ed432787da1a2c1934539891a0d1429c83729ab71c9c67e87129ab316cc349c5950bb50cce1dd833706660c3417a869319d60f2267dccfb0791355e2dc8d518b2a17726a3c31706e93516187836c9a57016c26980ef01da0ccc011806d013533b667683c89a4f1b242d74d239a620daa358c69b0d6134861e58ceb145b1b3423946fb88a60bdc51683ca8c2b185437d4d1b821e005268cc5951a1316cc2ee4cf9888a0dea677c6bb0e52178a672cd45079130061a08372941b0c3c1b8409d82d2027412b4725867a0db238cc10f01ed1c5e00286c48e2711746884181830208ba388c4ed03811c2e2df85f08e130cf41b546f98862173a372c34106e91b8629582bf0bc10c0e24e83028dbf00841e746db889e1c5a369cd8b0da51b662128a0c8dab093c6bc46838b3235a212fc3a71a4109762368d268373117431d4179832a30020adc15b02f1057e0af825c82fb057c12f417b82b605f20b3c15b02f505760ae81b882b305640b3416d82b205b21b6c46706d90f361dd83cc87930eec1e4447388ca11ca2eec4690bb904d623581348bbf11a42ef45db88d2176a2f1c4690bc50dc6233837086d7119c1b5436f88ce0dba0b5c15902d505960ac81648ceb1a0c33a46418d061902360c6d50d811ae636a86b88c4b1b54312468d8daa1a32361c7130d8518c638986308d371be434d464f8df2193a35dc70b0d7518fe385863e8d931c2c38446bd8e321af234bc7190d2d193638c864c8d7f1c9435f466b8e4a19aa329c7250ca519de33b86e4867f1b2419f46c78e221b1a30cc7110c3111ee36f847a8d8f1b6423d46c58dc211ea361c6db08f510d636284348d831b1c21a46bf8d8210d235ec6c308690fb635e83ec8d771aec1f646b98d7e0fb2349c6b907d90cfe349833e8d231a4419f417f82b605fa671c4651a550be621082f899c3042409d45e188d2178265bc59719c11c8e1d3872287a311c41e8447782ba11da0c3c161030d0c660b083188b0b12cc677455582c61552181c2ef06050c26177830887830f042c243c382c6338a07bc3c301ed06260b08188831705840c541bd82c606f20c2c1610309060e0b0818287af0ef41eb43d5877a0f52182c2ef06090c1e177830686eb11b41ba41c382c6070a0dfc163037d07060b181c086ef11b41bb437388da0dca1bcc46d06f10dee236837a8bf311bc2fc45f188de17c22fac46f0be904fe238813e827311c409c413b88e204ea2f9c46f0be517de23785f6992b166c68d452382c6148a649c107023505062388140991f0c5c1d48336990f0d041b0413d88e204f2640cd370b5530fe16986ac978f040413645098a1234d251cc4711a1128ce17a84f506bd1a7636a869c94631acc38f4a2f861e1a9c1928cf90d2d28b667d83228b5b35142d64a2b814e02b400a4a29883e11746a34a0d8766016408d8405066d1c5e20b871691db165c2d547179aa2173237fc7070b4d183e2ca85b3082216342d587070e321c5c4ee4439853200d630780351aa90f4e1c38d74806b183c46c83d3006a1bfc2128155147e093c50f83f508de054421c887b11da2834513c97f05c51a261cc856a87a7183c34480350dfe055423788d9028e05444c6887b148228fc084824f098a23b4171867d0e161c2413b8a41142e1e9c1e984111479283652088d9147e131426d8a3508361e9c50b82d3196d23b614d829f027e02cc50746ff8c1e1a24476803511b229142dc82a308d2290451f8595049e177434fc64505c51a264768a1e88171bfc34f43f98e161a2201ac60f006a283446c860f006a0fe40aa8d550bf616fc1f983ef0be21504292840b084628d45208a3d14721324233830f0ae628dc1bf833d05ee0dac6bd832287f30fe4506c4251aa9189e341862687f305545138a34806b183c6aa860f006a0fe447681510ae621ec4c5c3b31add23b60aa860e87f30fe446c47238a8a33921fccd5707f210e60a38d5887f305440aa887b143e1ea43d58a45076611a42dc82a30b2a21e42ee8a0f0e4608e469140358c1e055401a8a34863f16fc16a8d60806b28a42fd85bf08de23643078155028e05444c6887b14821ea43d581090c72362c2648a390ae628dc4c5837f141e08e401a83f90b3e10e418f45738bf616fc6af443982121eac3d488ed01c2046a18fca170f561ea446c8879141e06140b88c9309b212741ea8c8f192a30fc1e38a3c806b17ec51c85bf0c72285c3d587a908de23642f880610a7a283c0c28171006a0c7c506837f1aba28da18fc573190500d621c843f081204e401a831e9453183c0aa8a3511b2183c513ca1f14822914264841b144b16542dc82a3143b16bc3828a118e4a11a439185dc941b2f1c64080390811271e2dc8469056a16642ee466d938e19b24c5c10908e202cc476c139024a049c6c84879821211c405980ed0272011c02781250671183e30787a591da28b2307c60f13151b4e23785410be217d420185a105ae02dc693460f945a287451985bf1462114430785fb1ab6236451784c5082e119408484710f4a)) (q (ReplayFast.packedGroup 6 0x9542ac8605177e2fe40db8bd896eb0714236846f04aa2dae2ac855f0c0a154c5fd417f88da11bc23881e905ba05fc0f681f903e639525b3c46f08e20ab4155829f135d05fe0f4846d08e22ee40f781eb170a2de45d440dd838a0ff41ff846f080211c41f78b6d01b6034c12a81e903da0b745b840d388de15643028b7c804f07140ef81e1004e2ddc2af89df1cad009e06580270b0a2dd412a8e4501a608745b340cb88de11c40f48e4705ba2dac0f98b7280db00ac0bf402d88da11c403680dc804f009c5b582171c8d009e2368471094e05ec013802d16ce01d410e80ca971711b4238802f019516162ac846d08de13b42a985850a9a087425184ab1716159c5c68e5117652e2e5d88e5117152e760b28159003612545ce4e5781b60952721c46d076e0ed42ac80cd04a9037606e8e429cab2e8c5bf8b79806601b406544e589ca05624efc1e903ee07f45b584cb16cd003612981e90019139624c8b78801b11b4238825304ae07f4066800d16cd087e10f8bcd044208945d284751701087e0f484e508ee05745c08003043e392c5d2415b96d62d9c016815a82cf07a40b3815b095200b45e6821d170125ee237847113be279415d897a9ca718145df4e51805a05ea727c06908ea05745d98647092a182c0ac4e4d85260a5c23786031741392e254817a9c9305245874e4788da11bc27684b30aad3916236846f09da12ac2ab4e43805e030a0c3c4b3030d124614b855f038a0364248498f803205922afc1c508de15642af860517f207940f08b7d177e2e8400c81f109ca019c0b289c502b9132e236847100ea00cc06542698292263a133c26907d6099a252c4a502d11246033861a82d31244265801902d1186e27281f104aa186c0ae4633805a129c0fa82550c6605ea6fdc2c91bf5390629885de903f0c3c1c3836c903b207c40e80149c47007c06e8e2291ef053c47b4e3f85fe0d6a196c32d093a0084184430b80b21b6408d84cf080a0c2c1984e3d882a0e1c2394e3b882a113c2394d69926e0be449c4a578b7235a20c5c0330315293e52789c714ad38e608982c5027d38de1c685291c6e176c1ee83e908e6364c1b54e378e561cb43528d1306d60f6c2394e358846013c08d4e33882a0e6450843078042127419683069c1b131426189fc9807053c46b4bff829e234237dc6fb17fb38344e946fb8292053c46941a18eea053c41f419f8dee1b420ccc3930df5064e0c98197833a065c0d08bfc832706640cf8193180506660cc8bfe911b054c4464e31942e053c4744e2f907e130c40a4e039b96380c40b8397101d380e1cc83931049372e41d8815071220b2659c4ed0a65328e6348c1f03ae31c264bce0312310f0e29184ed07861122642cdcb0b5d314e64281cf18a531ae27681be98c70e346e741998332314a62ccc5918c632cc0e38c6a98c7072c0e78c6298b3328c64b81d518b1239e507814f11cd38b6442814b120d21de0a98876932305244c84dd788b6021c0974dc98bb237246eb4d8d88c23632715c05101dd120e24183069c5311342394e27859a28aa712c44d072e11ca711c06d012d062e0c5859f096617e26eacdd50d993886216836a9c3f04fc222840506f538761d984d3066d386e2a185f70bea0fcc21e8d149c33008c1e74d238a620c3c19e8d230bc528ae09d8a2a980f301c08c8c40945728ac19cc13b027e04f408883389c2f34d42fb4e15815202bc00a404980a2012400a4a2d80da03122a3c5f30a8e17d233bc05b01d9132e26586770c6d1bee17b844b0d4e1a5c5164687861e1bec19186870d2e04b43534e1380ea1552058c31d01620dd209dc125021e04ea708c3b301dd1c6609287189c1f16ac6a585d09c1b050c4b54e0b829622ca704c96b02a62192695c3b31a55381e1c08e05867a0dba701c14b029e222a700c14f122d37fe0a5814f115d37f622185f49a37044468d4dfb816604f26fcc2c91bef02cc09f4df587e60fd468f470f8e1e16ba6f9c43f087a0b346bc8df1859a17ca6f7c5250be137b61f985f29bd7150c2bc432788ce0c3c1934de98b6a13fc2e74de7818204f26f2c6c10e3d378e15881ab194d378610e81bc9bbf14142e74ddd867a1b026edc2bd05620afc4d744af882e12ba6ecc0b701d9375e2cc891c99df0c3c6774d079a0e11ca257c411083e257a256c4af095a102220cc96308322cfa6eac69706ad374e2cc8a11942211ca6e8c2f70795320626187a68bbb16cc64085dc9b9f344c2394dcd8b56372e37384729b9316542cb89209b8f16542cb8aaa996f32dc69bcd37138d371638a8d05138d186e30d865a9b87150c2fb4c018a8230026e0c5430be9284650886ca9b7f118c28a835a9b7b16342d54dbb8a561782348c5210d21149e060837a89c7138c29386c49b7316e415c85dc9b6f1b2465b4db58a8a0e8c1bb4db385e61122506cd6b14190dce2a083729ad30ae46b44db18b2a16aa05dc127017604e24c1c9830b4d1ac622986a70d620f222d6c5ad079136be2da86be9b5b169c387c6b90e1d36ae0818d011b53166435d87288e4319d43904da780da02526d2c31706e5368e21883568a13143c2844da1867a1afa6cfc3f3080e046a6cec515076216026cdc0230609366618787089a43112c206839305ee348205ec0b1002902e605c80bd0029365e26487a68dbb1b1c36e4d958b32) (q (ReplayFast.packedGroup 6 0x17420afc0751bc1056e20f8d370f4d04ce06d88bd029e263206dc149028623ca06cc53f0a76123206bc149138103563a6814f0f55034e0a68155119d033e258818481971e743cd8d428187021c052c41b033100c60a4896c805b05243c240178286052449f400185260a5c000802d002e11bc13b80a500623922052c471011326e40a788c480630aec0a48ab6805b11bc170802c802f11bc238801700620034036c06d138100c600b846f08e2267454c802b85762a02000c03108e211bc14982db052e0004137846f0c0600aa018cb9f000206340e28b9b17aa2f9400d858301e612640b6862f0cbe057c1308bc5033a063c0cd8bdf17522d8425880310311019e0a489be80cb053c4a2406389660612019c033030500b63018bd280572ed45e9818f174100a60188182804f105456e401982aa0544436401788e2005c15782a90546266a00bc46f08e2005c54382a11351005e2378471053a0a9c4d7400d85820ad44d540019c9a00640e28001131e18c432d8297052601f40f3802d001a005a00cc019038a00044c7862f0c321b8c149802700c6019c5e68089178a00ac5d2802917020854265402980ca00a40678133014900ae0158e4a811311bc23882dd05b6084c13081671749019e237847100ce2f1410d82dc80cf018c01e846f00ce087410b8b81174a019401480cf014a059c16082a700db0acc55f406792f6391472381a680c711b4237847103d20b745e28ddb00c62f3427685571c8e128c0368ba480c707a410482071702132c5d2402780320714000898f0c62196c14b829308da11bc238802701ae018c0f482dd16d607a412b8b6700ce2f8c2aa8e451c8e01d45ef8ba90c662e12033c1e903fa07dc5c284cb1751018e318865b0c5e1b8c0e280cb04a900660e28001131e18c432d862f0dc60a5c149807d00ce13d406981e70112006403180650186032c06c8254819713d423785590abe16143028bfa818711bc23881e905ba2e2c2aa8b8503f62e42044c6310cb6022406c80c301962d840f481fb0aaa2d92065c6310cb618bc37181c504aa157c2c28b6481870714237847105ba086c0f48b650abe0952044c46f08e201d40dd8b5301b20b7406d8b608033000403e806709ea0a4c00c81c5131e18d430b81e701a618c432d829708de11c406181bb05ba02241a4835106a6036406a80db17ba2f6c19580ca81b707e45ba40cb88e211bc14981bb05ba071472181f901962f6a06ac07517122e1c19580ca8187263c31a8617003202244c786310cb610dc1f7834906a20d4c06a8beb060e00845f8856701b60c8406140db894a05a45f984a70aaa085c5d740d586a60d2406a8321065e0cac5f68567094a05a45f784a70aaa085c5d540d588da11bc2388e43076a0edc0f48559019a038416e855504ae2d9c5c281fd17c5034e0168000819710dc1f7800901873454182408988e2087c04440978352079a033c001004e00b60968b98804f0714000898f0c62196c14b829300fa003400b81e701b218c432d862f0dc607140138bf5005a161412a402d88de11c40f482dd1c8e2f840f98bb2804f071423784710abe09540f481fb05ba2f8200bc1c508de11c40f080d9002e2ef42af825503d207ec16e8bb8802f11bc00b815b04a9005e236846f08e207a416e8985177207cc5d1400d838a00044c786310cb618d430b862f0c52006414b829300fa06a403381e7004e00340f68016801b01f40d481e700ce07144c786310cb618d430b801901b200342af861a801b019c236846f17c613a400681e903d626145d44027800201f40d481e700ce07144c786310cb618d430b862f0c52006414b829308de11c416e81e9002f12440ae84df01b20036236846f04aa02242ac83490c0a147423e854d17f500060e2846f08e239341498297002e00340f281df173a18bc3718629004e025c0008b6317762f8401682dd171a11d423b8bb304422fd204bcbb701b62f12000c1c503ca2e74318865b0c6e184c317862903be11bc238817f018613840ae8069000215642af8bb10c0a089416e400180c6125412a8507019a0d2404b8007003e00045a940c396ae0594016825501aa2dfa013cb9d0c62196c06580d3004e030c0b2c46f02b715647294027973a18bc3148027005a2d8c0db8b5c804f009c5c681b71705009e01381b509c20a1c5eb40d396b62f245db802d092a13845c08159138a009a065c17f16b62edc0168203170100360e28b6f09ca18bc31886e30cb6034c5b6815b16e600344ef80cb16ed00360f081c5001a2ddc2c280c2801b07142af82e10019056e237847105ba0b6c0f48219042609840ad40d396de07141fe83ff08de100423883ef01a605945b882dd03d2094c0a8825482cb07b4061c2e104a50006236847100c600040618165019a18c432d8254804f080c034815c802f009c00b8b6e843f05140a880dd82a626e200bc0271c9a071400b81650c5e18a4371829308da11c40f281df17922edc06d8bc501ba080c0f481ff17022de45d240dd802e05943178629036e2f0206dc46f08e2087c16e40279c9a071400b81650c62196c31786e3052e0a4c2378471004e03740f2817f16fa2f6416e80db04aa15642af8605044b2fec5df8bf9044a08842708e4f17252f6672b8bb188de15643028be896fb005c0b286310cb618bc314846f01b6) (ReplayFast.packedGroup 6 0x1094199443380d21bac208858d0776051c1d884330922052423b8a910b2e16b438288ec8b5b040c2358d050d6e3404186830f17322c3a23bc277002d10ce03483b1002e1bac208858d08aa051c2358059084a10cc0a48a910206165c199c333097211da219c433002d05962d385ad0e0e0bd467e8b8d02c91bae0a380170dd6052457f4b9998022bda375cd0b00d112562118d148923051c0a48ade88ef0894248833082db0a0c4f940698286051c0348149127e2bb457f816d161213fc23b8a9108fb165c208858d08ba383a23bc58d1612125456f8433884a0164086811a82db01a40a3814915fe10442c683bb08ba050c49f846b02da2a44081859708660ecc02c8425066612e42d385ad0e0a0bd435b830d066110ce2cb8aff08222bb42198ade82db051c0a18277127d01a60a3816d002e0524141827715da2c244fa8a91156e040c26287f70fe6117408f846b0b6a0acc03483ef170a1e9c38a871f15be0f6406386c1026a0cec19e809f08ee2bda0b6c147002e0524141827715da27d4548816d156d05ce08182bd1aa505b63fb87f30fea1fe4211845d0b6a01a45c28b9915be0f641d98059009a13a4112833105fa00540b68af7067a11f438a8ddf0dd61e92034c5b50206047c2cb82b31a7e096c22e87050e0e031c331866b19fa04d413682910e26377c2e7817102e61384034815d0b1619825cccb850f4e2b7c25c86d8893f127c1e74b93970a27ea5c8c03d1ae92e3627a850106be024c3d24b8b883e165c387433788060fcc26983368dcb0e943724b89816e0dd25c3c33d1b09261626184c913ed1b8e0a789228c332c8c2648a048b6f0e4c56e44f980a203920bec45308220eec081859708d6132430c8b850dc61c3c38287070622198c6828ceb04d635446e885b702f912de2628619096e0c3c4c2858909f112de20d84b6970b106c6cb4b83876203ba023c04709da03aa5c0c3b106bd0aae1558a4896ff0ec40754b7d8d8219ca519ca3302c92de61a083a506c1124617a849096ef10446de4b7585fa1b7c70c802496e701f40754b7186fe3662361c4550d852dbe1c4856a87bb289c1ee4b6d88aa34425b5c09301dd2d9e2278b65882e37321efc3df1ac12d8e1d985808dd713b43f4453587021c92015c2c1005505f6079817c89fb0bdc5b144f989f213f4375853496c7104422983c88da717ec3694b618b7e17ec26582d70be52d76120869e8b5b10442d64b5b870a1a9a5abc4c3068d0b462d082d10bf12d4e2d082d11b852a1e19e84b08c1b116430649df93be29dc12789e293bf08e411f8a04938b278c11988d8935f167c2fc49a98be635342fc46058b6a1164302498f875233c24c2c4c3072a15aa19bc05b066d1c2619e8d6b0d7e0f84384497b8a8218d241bc47f0a26070c0f3457783ce15dc0774829890e122c2d1850689ab120424384d4836b121c178848905e606d240dc29b1aad1fa602c8e108e07130c6bb46f5848a330a21ac6bb08691b8e2ca85b905762872370c5030ad90c7618e8014833306ac2818198896f0e542a7431b8306061401b84b680f301e40e142db86360b6a275c4eb03811b0e2088d488d5f383426d8cda88fb11ac23e467f8822106c590467789d606fa05ec3811c5102ae05580bc8cbf33dc21a465b9b6e1c6a31ac3ab06ed18ce2a280b706ed18c6236831705b51866264845305ee124230bc1ab04623282302c60d0356181230ac66b0521184e15c8a108c1b16d46ef450d8a1a1232302c7210521174615d8d568b970e4c17b8ced08e5172625c83368b6306ac14845a98dbe046a2c2c23f053e14b4171856b0dee19fa2afc52d1c09155e2c98dee8a9f1bd42d7453f8856368a27ec4fd09f21b0a266c4cd09a2347229dc5970b2a2a62283c2f1077e1022276c08b011e0052274c42319251246208849089cb11fc24284d881ef041c07b403b821600ea26fc3ab1bb10fc617b84c919a508961f88d6c842701641128212899716fc2a185fb0be112c61dd84530d79129670286150ad5128e20d845905ee163467d832282fb163c2c4817d0c1a11ea1eec5a907ba16c224ac4530822130c17b849199ca16c223ec1231b5d0136085804d023511de1d48d4688eb0924171443388b20bdc146441982260b3c09f4379816e152c1bc4401876619da1ffc42f1aa10ff62298dd087df11646f443b7882a34b200bc147002d0036154800c86a716643704351895e10621a3c41f0f4d0cfe176833e82d3112c0b443358b66340a197c1131b0d097e237825e861711a42e443058b720a8c6a842e199c60e6436886f70ad90b762cf859b1a3a343c2fa42db877a1c0a146c58d1a9e0f22145c387061e0daa129c5b91c6d0896243848109b2064c26b421f9b9e1c7a10dc40d08aa163435783cc8433163466f41f9875e07e210bc2ef08460f3a10aca3102c906d62a7837a833738bc41d4193876607e20c8c281036905e60c9819102f231540cd8c0484270bbc1788425066906d60a481b48413052c3a44207876207ea101c3a303f70bbc1798dbe83f30bbc1788059084a0cc20f2c3ab03bd0786212830a83bf0bcc17883728323064c6048c650322320a0ddc14f0ebd06de0a68770836b050c3b84199846e32720c7c7e905ee1fc20bfc82910360bdc41b416d81560d1c1ba4169881a11ca0b3c28d08660a2a0b2c5cb0856)))) (q (q (ReplayFast.packedGroup 6 0x111c19744798a4211e2435c155115d0dc61b886ca8c9319144e3463d9a6a1c2a204c51109190ca615c832886bf0e047148bbb0d9505ee24e8308812b145c1af40378072062401b840880df0254037813881bb05544e940198032051c0a281491141006600c80dd10d505ae24c801b02d5000e31e864902f6000c0ae4bdd888e05025edc2c91bcd238e5038bdb029e238a5edca07050205544fc4bbf816a0eac5df4bd9824a04e2308c61110c2054449f461182a6055442b40fd95ba055459040f381e60f1c2c180fd0c2216425ebc4b917ab105c6424bd38d922e8a354c6750d51269e0a489a6938b271411c8241141d1b9e1c68b648b4f105c2618ce30dce169a5e6c5970db52f26389871b0d922dda5e2c2b118e9159603a81bc8ac7158c66185611981158e2b2856319ad16a621185a8978302440774bbf821228e409c80ed024a350a09ac12302060acc09a4bbd8b7e17ec31c4b7588422dd2277c12501ed0dc66b58d0506e106fe27781be9777119c2268da0977311842df85d6976f0ab46dd4bb585be00ea0b9c59702e50dc61b8836f07d20fb25d9c40502712ec62a28476974317f45d0439d821204fa066c0cd07362b7c1ce8b0893df113c1d1455f8706157a33fc2cb13dd0ffe20683fe866f0ecc19b44f1882e19fa1fec40f07f90136212804c80f313c403c4baf8836349a065c05701952eae1bf8d2289c70bb42714ba988d236aa517c37f145d2e8616589ef0a86370c2e2857d0a2234d25cfcd8b0bed2e660e585ce971b0bcc1778362971316cc2e741fb8a9611da034c1fb00d22b820fdc39903f527be2fe8dc087533854074437987520de2387c2b715010efe1df8db287370e6c44c839f15c10e6e1cd839911451c0e28a83ad06b512464538d33113d11de05b846b874a0d041bb43ff88960f221d1c5b5074314042e74373848e093446c433186020f3a18bc3411b690b061a083a11b4907e60d58210823f0d041d1837281530c5c0b2406987322e3201dc0a90836005c01d814700d211ac6998477023e015c0a48a9115fe27d40818597077613243d3870f0e0a0c34187866315ee05cc1d283411712299208fc47700d2005c699814702922a4457f83bb023e2c2435c80a90986165c081841b0076051c2358ba30e1e1c14187866315ee05cc1d28dd914c9047e0a38069002e05246998aff077611dc548811f015105f626182e0815f2e6439340a9892202bc0be814702922c2457f8411028e005c01d8059084a09dc54885970fea324c1d781f90506013411289f506622e8c17d8705002a198c046817301ce02a453241fb871a2b6a057c0170922109402c847700d200ec1d881fb02fa051c2358c930ae605243fa8b0f15222bfc05782c1020610441ff45c9850627ba25bc525045505f60348d33002d031e64a8d0e8077005c0a380691a6600ec06381490fe61fdc5768aff161e12dc2e4805713ea11dc54882c102f912de01d814702922bb400b80691a662bfc0638b090506130c303832109b61c0c6cd8395986604b462743298b722872063c03b0836005c0348d33028e05245768aff05ee031c5d08b0909860e5425b803d00ae0ca44fa868b0e1a2e1225bc147002e01a4699814915fe00ec5768ba11612031c2df86b9072a130c2cb810305ee0eec3fb87f30bb2106c2358b850e0a1c3438786630d161bdc187831102e60ca46cf8af7096e29940ca854b173e09b25d0c069028e005c01d8149018e165c0818d3315fe0eec20d846b0b92015c4fa84c90e1e0c3c3698af68b9301a40a38017007605240638d3315fe0eec08fc6b90b2e040c20d814708d613245c287050e1e198c187817315ee137c53240c784ee2a4201dc01700d234cc0a3846b023e00ec24882770a76052457f8b0f1522104416081030b922c245d480c71a0a04d42f0809f0a4a14a44c78af68b932bfc2088059084a09dc54887f50ff2324c1d980af07ff299435c86830cc60ffc382830d0b921e9a01dc491002e2e8413b811f00d234cc0a3814915fe2c2455b8a9108220acc081803b026a18ac5d2c6c9174900ee0a3801704ee2e840a48a91156e0acc0348d3315fe1044584803b17531c145d2c6b9174713143d3403b813e051c00b8059084a09dc5488597020601a46998aff08220eec5768c9308d6198c35b830d00761ae614189f48077165c08181470fea1fe400b8059098a1e9c0b9826d0e1a29940b786f7174600ec35c82ab0f492e8e1be838306f22bda5d0c01700b209dc03481311b3e2d821e6c0f907991b4e2df86d280e701cc04d4b9f853617e2199c05b06650b7616e85f2973b0c041eb4b9b87320e5c56c4b999a720a425c6c38715f12de61c98a5c8cab195410846e1875e2b7a35cc2450dc119a617b8822855713b407242a7854e0aaa1ffc5950cd2199c35c872907fd1a262618688943b165450e41e188c6024c28d8b78815f01641d98d7103c203bc05480af1b0635ba0f0c059076603bc199808f03c11bae07280ef013e0df41b645ad8bf6150c28a83b10af90f7612784c507b910ce262824f0ad50de618b837886670ebc5b54165816e151412e4069828e01a40a48b0c80d3051c23580690dd60eec2c68411002e10cc0a48b0908ee2a44081859702ca0e941d78af715be0c3c2618dac82cb10442c6845506662b7c2618164866710442c6845500b2) (q (ReplayFast.packedGroup 6 0xed43b288151022203c0b4844b067a1b2c6b58d8f1c0a0fa404f8bd5102a20440b486d10dee10cc3cb86cd0d2e112c1288567197e17ac2f38cb505420a743c387c3082a09f4213425186ae15a403e825101d61d022a6ce03076a13543b28cd70336130c408880f02d2112c19e86cb0d9a35ac34b85631c0a027c66082510ace1d045b9835682ff380c1da876505de1224243854d0c0e3364668852902fd04a610c8463031208b426a876502aa066c6e5883b0d1611bc2df812902a205343a48771021216143dc82d51bed1a2e244848710761d94422854d0c0e14a466e4219831206ec0c4822d0c121a2c26a86a30336210410c88308d4705540c4468b85de1a2c22f83d68d1713541da8e0319ae05540cd45b182022e2a2a8c5b508ce0cf462744d9821220a2251c0b3132908b60c4822d0643055440a422d831205540c482ef107e0c8441183f1040e0ec442085b5024202543d584a30e2a19ac11687b9053e16c2116c3b1040e2104251848900220bbc04a81c10459128e22e85b505de0bcc38985cf0b1a13d41b28830845b1c546828305108a051c2a1879105aa02cc11640958762024c04a43f18fda06221e9c45f042d0c863b28189107e106c2438481064213643ce84c9028e1e441f88b710a4a0f4c512884487a720fc3ce84c906fe106c18783d3181220c43e58b850e1a1a2c6ba803d008a1dc4211810902350fc641f84c906fe106c18786a30d4a1b241fc872b0f4e35d419183050f96011417b8845187e1dc410b883087a7132417783f1094617ec4204321829a0a0c3b841bb82aa20fa0c4c189105a1cfa0c7c58d179106263fc88e7100a1d940c4818f0dfe11440dd418f870e063a0ddc805101a16542dc841714220ad415c88f48313201420b88e70f2a1d940c487fd071a06ec22884730d9e1b245d187c10912121c20c8551181106ee37f8804831300b40c4818f8fca084c0dd41898f2a20141c384c90312202471d86cf0d920fe45c283d30f82011413b875e83131204243832109b21e5440284c905de003c1038bbd063e1f040c487b102e232440c78d33050923d63e084190f61239e47382830ebd1bfe01d87848d8703e436145cd8b9a33f437f48ef881a172a473c14f0ff120b60a987f88fdb05443a447a3849e0b8a3d0c1011b52271a3b2c82d0eca05543f64765905a053c14087648e23108c1ea441588e2044c28343d3882a0f4a029c09100a603ba348ca7d053e2b52341c15311511436289850c8bbb054c42f4311861e0c4434844b388ce0cf435f8c54890b34642c68d5a8883054c42842e9829e2432117c28105d208bc16488e6845f0ba4140826111ce00de23880b31bf637e41178441024e0fd42038037090a12cc0e0822c845f02cc6fd8227045e049c38842e985d6177446c82e904c21e840f4818302e23234158814f143d177646c828105d209843d081e9030605c41758c8d056223aa174c8d905020a6c16682e911d6288c08086830cce1ca46ca8c3285d30b3414082e911f2053c52242e9853623640b882810b32271c394866704da040447a81e911b205c42cc829b138e1ca4333826d05020404364826108e22e1447788f31866177447883bd08420c6c1748c648f4332543d088d902c21e8c1758c64992b058c0b080b30592089a632c17105620b946464c3391ee0a5447b80351866319414188f298cb05343d24371871a14a41b84a438986287218bc0c1062d23de5218c6511ed321614188d898cb319414087a49907136c65e4c6582aa290a62bc2d5073b02cc1ce4c558d2a0d5a627cde507dd0c2e07c830a9757166415f8baa986705543d2417b812205ea336c66d0bc518560d4861490ff054c43f49878292261a137c2f7145d018e137806290fb054c43e4061859a19fc03084471af112d669e8266830b061403184b50bed1c2e0c280630b3e1c2a1dfc13f027a101c2238df0830706140198183090e001c19c41298022004c09483be97f7052c43d46fd8dfa06bc3634b3382aa2cca1fecbfb07f9025e2e7829109ea025a604c32f088e1a6a20cc0b308310dc61b88168980b16e46e94429882e0e1c214881f1ad61a94365872b08e610ac6a84429882e165421884291421068e0b881a28bbb105c2c685950bb9300622e8dde87db38f429886cb1ad634141f6828a954b03e41e5455788ca363c2ab86ba95270ae45f2491b95262a9448d4bfb8d5635ac5b84bf3816628ac70c86df01c92a960a78aa4879b115c1e64b9f8a9637f45cf4b5b88b602045ad4a9397e60a045494bf985722fd63938d3917c92fce0aa8aa496db16d41dd858d0d821c7c5b642fb888a10fc1d782fb01220d725f8c2b90a6216e42f14bef8b2a17824d7c18500c626ba5f6c2d5018217e4221844706f610140a0499b88aa16346a04995821204e24c9c99313ee092c43849938486091445142a7854e26544cd829f1325265614e82a513290a9e15082a69493074462b426394aa265c1598a4a83ff0a1c0ff826314912fae086810905ad28ee2958531147528c605a8e388d8716343898a310d8522be4cc8143120d169e2ca85a6874311741d0489f99d20fba42fc85f115d21ae15c8be30cda36e242fc86b113e0a0442f4be9882a0e4c30686ed8dda38a242fc14f10bd2f9609085b097c716d42d84be18b6a04841474bdf85ca0bac65d4bbb8c72) (ReplayFast.packedGroup 6 0x100c2fb40dd828e0372213c14f1255105633a86d687fb16d40908b7d05210fc6130828481c7038c0f343e9852e18221ecc5c70531075e1ec81d303ae072462f43d987b2306c0e38c2887b3072c0ea8c1487a72ccc57943cd877e24fc0a588a0877f053430843b7889e105c6838d58876b163427e40c58f7203140aa87b0818b03143bf81490f7103161da87b9001602d4172813f021203121dac7b902a61cd2131c2a704c5077e0ef8ba0851b1154146438f88ba2e22029c3af00a501862fe806086cb0b341df436388262a92110c44d11dd018e110806286b3104c1e641b5836a002a0efc1df001507960f2800a8407080c0054357847a08d43d2433188ce1c22192c38309490a36208828c8643118c38142e980b63872015c2af0055067e2b5819f02d10a860848e351455094600f8da684470b9416c41878446061a0dbc14b04a1055e0ab88b1029625a20abc15702a6218a0abc157036d09ee4b8814f169109e61748a7a84a3053c45a422d829e21ea10ec45f066101d605985648023058c004801100ea0ce2093c565037a049c09e42178296053c4564209929e054c42d420791e607060a9884e836f053c45841a187f6112202ac42500aa046a0c9c14b19e5064610e8e128313273c4ea858d13a5034e4df8089936e16344de4017802e034c04441418a962fb208bc54b02120b540608bed0282100c67c40d58b1a1c4442f400b81aa002c0c881490ff103560a3800a808b00ec00c400f898a09142b5400b80161f5c0c484710016122c24381a10382042410482070fa21094283800f0b46045c06a400f8016070402284710412081c3e88425036e114421f8765052a1f7410b87d30b1a003c37387d8801f064c0074209808a002c2cb827b0f79081e00581c1040e1ebc0228765070e042420b845108e60fb436586cd0fc235ac67e82cd052a338409f87dd087e027c10b881f0fa610c44ee42078382002c10c80d48383002c0a787568343002c0aa87ce833714c415685e08313002c3c0412b96e21a8434b845b067a119c17b83fd096204ac1aa40d582a61cda062c14f0ea101163ed800b80160a54022800b0eca0314423883f029e1dd406a8423042e10dc21f8149036e1e4a06ac84b029e1dd406a845d024216d417782f3106a0eec206816906be1b2c36688270cd633f42e784f50292054c3c9874b04320ec404a87bb06b61eb45f1843f0536338206ac38f070e1d2c0c98818818b0114425845d02421d9406280d507a620fc41383ef0aa21c7c1ec8d131c49035602281a0818b01140058765107e212c22e8835081a0e3423986cd19fa0e8c14987ac808b002c14a80c5008a11443b2841701aa0e3423986cd19fa06240cd87130b1a053c3b441898eca011406a80c508a2105c1c684730d9a33f40c4819b07de053c3b14189871a06240cdc14f0ef1062622f8451082e11cc3668cfd0b6a0e8c0a781530b9e1d3439984f501262e3206ac00b052a03543b280451092066c0c48824833716d4090841705de0d7c1dd8833029e1c443b9418981aa01140c4814f0ee5062606a88490b6a002c022827b07a6246c0c48bcc808b031400582950eca002c06a81c10ee2048442085b50d8620c422f820910820bbc1798489090201141ad835d0126147a022c45d10760df41d784d503362054022807d0126038c1ac87ab0742140438f8c0f0c4a04640974045883e0bbc179836309ea173c38f871b0d1a1b246ba8347008a1f2c13c879c83830484244883b0902208c22d82951082147427f855105d62fda06ac00b0eca031411687710286052c3c887490382208c14a845b067a04843b88467108216d406a88310776197c51440d5908216d422d877102961d240a1879104a20a844228d1901aa1c9a0e0c12105de0bcc2448011040e0ec404a884103821eac2da845d0642117c12882a106b6211427a8d1919d2173a190c84108ba1dc4418858d145203e435a8c45188e189c0e4812e85430bbc150425185de094442282a18bfa37cc6fa83ce84a30ad415c87cb08321ee2116c0c500161d94116829508a2105c0a787790b6a09443b180bd0d9a035667e8ddf05260352128c77908a2105c1d882510e0e1b3471e876105f21da42c688ed04e61d4a128c2ef05e633f42e789dd09ea0d943b4422d818a054c0a78732842716541094219821237e2109c4170b72184a0ddc1ab02fd0316140800a801f004400785fd018906de0db82cd19c103161668061018a0efa0dbcd0d09b10626419858d109105fe0b8823118e504a62c685cc801706240aa800a822f09f4109400b8312002c08b814d0ee20a0c10941178d460fc2009c15110bd002e10c800b1a6606240aa81b6801708b40948e03076a06240dd84f109aa1d9423382ef0016205c41d8833104a0c3c1dd81690896348417b85cb0d961b3c66785a507f2132435b83250f3e045c1418772801708b40948e03076a062410c81bb09e213543b2817f0b7e0944292852d06420bbc2618ccf06ae002c71282f70d9e1ed436482d105421f1a005c00b00260044007881d0f6605a416886cf0f8a1b24150c597076d09462a68e03076a13c426a876505de002c0098011001e09442618ccf19aa17ac2f38cc705420a741ab83e90f1220743e28169082a1b4421386f704fa10cc3cc43e99c4a364c5b843578cd220c2128c54d1c06))) (q (ReplayFast.packedGroup 6 0x4840298b3d08120b9c59f86dd0b2a0a4c51e80af14ea1dd46ff44098692013c4af812109122d0c0298b3d167e1b742ca8dff081228f40578a7505ca1dd2244c2810692013c4af8053167a17f41db8a3d081237fa1dbc3b7059a1bb21dbc1c50bfa050c4e7806114ea049c6f185e715450b7628f82dc80a70a041a4804f052609cc5518a3d12be2cfc2cb8831105e050c4e78295168216d41d087150e3619ac3648757029634bc53a885f00a62c82101c12108ba1c820f0cba303c107ee5fc8a5683c309fc501404f8a161c240fd84890d6a080c027815503c1094e28d85bf0d3604240498a3918ae15540f341e1821211443f787f116020edc0f087a50c720b4c2df8b030d36054c20b852510be094c515832f027e11cc17d80e7013e1b2c56e8a0d15e918e65808b0702a616e442f841914c61d8c5fa8a56876f0edc2b1c32f088e182431c43b7960a2c0458385dd04a61064531852b076e2c0a0f0c1e105a6158c08485bf0d360b4c28d815307a2217c2aa86b78126079a0f0cb01160e07843658d0514ae298c1678563873a17720f0c45119c6054c56e81e110bd013e10181fb0d6a122428587090e5605543f787f10f4a158c35b82d3009e177235bcb050b6a0484583875114c61d8c5f18d390e4e177c72081530a4a2bd412e885e8ac704845de8b070ea2298c0578595160510be09d80b9027d080e10184890d6a07ec38481551602158c2ee4315885e16f438b8105062a1ada2b1c75308a22c0c20b825308e61b3c364816d974605b2129c399071a2b746948af483c3146c04981e1075e158c57a833b04a5080e28584890d6a07ec384872b04060a623a8c7f10fde1d92395c72b0e110cb6049851707620cb404a472b8a2e054c42f83b1012a024c196420382aa080c3a981210fde1cac3a887658e1e17723a8c7a514c61d342b98b068e9b1664057472b8fde080c28a81530e56217c2fd83b10e1e024c2b182d9088a3382395c1530eca217a35ac4890b850cb60f380ef01d60cb40c8857a8b8705540a489b68813024c2048b8289130a040fd44098762145c04a832d0b0107ee0a7872b0ea2142c3848409029e17744b087690ece122422881fb12ae0e341a889630dae11cc71380b300a61b3c048894907f203942618b908913053c0a488cd0e9a259c2dc86b480a70b2402944098ea211443848773029e17f416585430bee100c08f800b0b3e164c33f85c30ece258c0ef840906fa2f5c24447738ea21dcc0a781490e9a23323b9c50b0ea20a543b9814f0d691dd61d88bb1001632543ba46b586a211443b38769122e259c6e486b5056a054c1648a1110be0df43baca2b0166007a3b9c5b90b6a2d123a8c751029e09cc3954765876202540498d9d065a03ba3b1c29f05722c1a3a8c50b0ea21cd40a7812108a2241448b896105620a544b287210ec30a4c478472187461c845f147518ea21cd23abc2b117c91d4e0aa8a8e8ea3142c2ee8751052638042fe814f0dae0d9448288f1059a01d46f147519c02053c14a8967052604840a78599120a259443588f08e9b10642ee470f876221e2285c42705021c3a027c3b11456013c5e044098a16102228cc0930a32079a3a5c3af00b22daa3a0c5311ab11cde0468d8280a7014c5154735829e1cae0aa893c8e1f055455a470996561c240aa8aea8e132cac14087088e1b150c16a85f48b4b01642d24709829e2532381c2c5145510b6698842d1af5007e076801f01d51bfe0f9804901d91a8e2a0825d816a0eac1bb825d088a2eca31ec0c70c7900a6019802901c907ce17986a283db07cc64681ed18f107ce0f581f3194d152e139809b84fe152c099407180e2026a0afc57d02be32cc07546ed8286273a255c57d09561602351c2f10d46002a06cc54500160362373c467150d026e00f809a8dbb273c0a1895e8daf053c35ac14911991a960a48c028d470eac1ba449d893a26b2346c96f0c6b050c4eb44f98e1605fa19cc0b906710af620c8037016613e2128c0b50c6901be00f825100dd075e0eb82bc8d1704842ca80ae8ceb04840574565837a1594334c077027102be2dc81ab057202bc6dc465f8a2a2e020e3c1c7039631c20e9c1c703a630aa313cc691942073461742bd857a189c0ec8a488c4f305c0e78c248c27307c63481c918c1126665181d503a630d20c3cc09030e04fa00dc49900361c5a308c39f043d179e08985a11a3d1786140827f00bd124e24986dc8b97227c4e345c58b8a26040aa897d029e0a0445d45c58292051c4fa8143050223822d2c425191d039e222843f01220e9405a835d0042039a15ec1d718ce32740e68c2c854f05545014263854e098c2d282b1057a26aa2d2c70f133907462d285c518b6074460c45c583b2073c61345a5986231b40e68ca48b4705344b5458584720b8a2b3c611029e0f322b1c46306c10d461a884af081a104c4b54551888610f471f45498b8617142a48e16828b0514467454d829e050c4e8454b845e38c2114c16102c608a228fc5c30b8a343c70b40079b4e001c5164287989631141438c488a3b050c0a2c149028a218227ec14b10d912d61588171096913661cb86ed07dd13560a489bc8963053c49744a58296224a24fc171191512760a1892c891317f46f54487893e15e424e83ce889b050c4ea444b82922352224c15310cd10de05a83648867) (q (ReplayFast.packedGroup 6 0x22c1718597031e142c38c8a3904ba25640c6812108ba11c43b8876d009207bc350861b129e0cf41fe84ed05b6252c29c8b7087fb119c22e86eb0aee0f840d483fc8c37024c5c141ef88ce16d43b8876d038a34e467e82910b9e06a40d881ef0c3613d40f3809309da253c056833d171e1af2045c5b5024211743b8876d0cf219ec3358d6b19fa0a442e781a909ea079c049808b129e1c642768049015a03b420083ab1296256425b820516e11b4e16f82848d3f0414136469188be2e72330c45708b61c222c4c3050e5e1a0439486c9054610442ca85af01ba36c423a84c109761624330815c808f011c076459d824a1bfa009c59d00250ab65d1897f0f45061e13a818681e7289c47640dd847e2edc156869e803b007407940d981b221e2046c08d01b916763078062806f0b2401b4549852a1b4a06cc2f101b10d8e22b83628a6f108c10e43118a7a14dc2a0800b09190bb6176831081e7125c079412b86fe04aa01bc419006d060e328869082c305840c1453983fa12da201c4030b3a14e2271c29d054a22020b1c0b302c62fca074c73701d1018e0aa815100c50d0e08682cf085d018e03188b281bb0ec41a1406381ba138c0318549167d122e38c848a8e4b108c251843f1a291bc671181e6896f0cf4378448b821228e46c844818b3216e4331866b1a0a09b414884b70bc50366240848b01b1155616a8543016615522a4c83d107e13be0848a390846046c2778d428a8f15242a346f983562902379c84305b2211415044b782de06a425b45e78b0a23822e9c3b107660eac4a7894b17562562154c2a90bcd0efe16f83bf08ba174a279c4f308763452378c37f1a891bb62968b6e8dcb0bf41ea46dd8a4a094236bcd671ac91ade48d8a7702e2281235aca71153e05c44ff422795aa29f40d58a4482c705840b18226872b119c6d04063872a018a2eec52504b9018e0aa8151116603742718063154e0aa441e883f15a204842dc89c70e4e1cbc340828311c6179c5a382e30bba2efc3878b370dce2cba031c06302aa2d3a157c2a9055e269234ec2ad05522942293c2a905462a0a06cc0d905e6149c005469b810e22b2126c24d047a278a334caab141605c453e434d869a04ba328c2ad05462962325c15512dd19261718645033518e60a888848c6705340aa896880f7039403d80510092346c5ec40b9887e02e409c45f782a2055445a45e78c921e8a2e9c2a3024216cc0aa814d066a172c393894f1a7233f4148838f074606a427a86b71aa90f66187837f1ad61c921e2c4d316c5018e031839584ee138a0ccc14913b1018e06e84e302aa05444598c570bba0e545a6829718ae29e45688b4d0212159452081ab00c617ec650406398ae29e45688a41035604242b28ca1168e315c53c8ad1148206ac08485650ba62a9c16f85b10506238c0cc817f19322cbc03180390a26327c2968b368417027c105439589c605540a888b318ae177456885b50242174c41f883d05be115c1e283d905060b8c33d8cfd0b9e0e541968b2f177e1b9c59b43958b8e18245a384ff165e024c5a388e31b022c9426d84c70729177653c82390506281a2e9caa7053a2b422e1c2d5028204ec005833882830b540a080c1080e04fa2d8c5d30c11168e2d082d30abd15a62818d7c8abf17dc2af85f88aab17dc2fa840717b9138e0aa85a2832315540c8866880df01bc08d433f867e138a2b3c2df0acd158e5b8894a88d702d42354513816a1b92192c52d051502fe21f8ce0817702ec05f8014854f144c268858083f30f94136416d82da014c5808155167905b6029816d1606055459f416d82da05540b681f90b6229d42858aa3047e0a9417186790cfa198c3648283054e094e0b88d65174507e60b680130ad216c40b6850b02aa04344e78a75047e2b2c14f81f90e1209f450182e3098a19e46828a5716860b4c604813f0a4a027c05a8325166907e6565829f047e043402982e30cf2194c6828a571686158c1698c0904a604fc2928a3d013e07e22d8c16d0a1615a40098155139e315c1ce8b4305362b2c182872f0d021e8c1418a028ad3051c0b6455f8b7e18220b6c05302da2c1c57f804f082e38943658d050abe298c52b8ab48abf014c57f804f02da2c1c20b8e250d96341428585690bba0e7440d8ab482db157c285805315fe170c2ee8109009e105c71286cf0d921b2c6b585bf00a616c40b68a8e8b630b4c34d813f0a4a027c05a8e0715e915a602985c315fd146e1c183ef0a5a146a2afc053160a2bfc02784171c4a1b3467e83ef156914fe0608ce686df15a437886f31ad633f437c836e8a3f119c2cb84c3071234bc18787050b6235ac710451b86621c52285c0530e6a014c57f814d12bd122628188f6884f0eac31943b7810e140c0d5823703ba192c328866b0d3a14fc3ab41e1882e1362029c28100a6078414a896483c3053c02982951681014e0f08351076e014c3848273084e053c48b86d70ec216d430687150cd634143ab89c7120a01844b3440999fa30021dbc0530e12109c26c814f12c107865658b3f12be0d44029870903c209cc55183b7052628f21dbc60d0e2a34141db89c7168507864af8709167a0fbc38a871b1ad61b240a5885f0286273c20481e11545102620c8a311c7229d459a809f0abd014e0298349009e2b2a029c2810692013c4af84891686) (ReplayFast.packedGroup 6 0x4dc3048d8109b601444f386d5123503be0aa80630036058c09081e50d4603bc50b8aa108ce05dc551832d08ae2a7c19e8b6d03230a5c55441778f9213ba077c01b03ca0554031816305be165c07787a9006a23dc0c784ef147903be031859703ca05540908051065a19840778a75031e0a5c53d41758822132417b837f0d0d03be2cb86a301de08e4501818f052e2822077c29d05c619e433d867d0d920a5c3318653053a03bc5048b4116622ce40b88b850dce099c5938289041635ca077c663053a165c2da818f14061c2459a817103f20e52028c15501de108c02887b70915014611c805081df108c084811b14721c6406540519b020a7403182e30cfa1b24277879b170a204a00dc16302a2055444584e30506018c0a88155111622144398171003622c415686d70f45006e0a88155110a222c439805100c6165c43d81090ab2006c42f818f052e17da00dc17100c6165c0a881550e8e1d0c09084231a6617dc08d845d0b6a00f42c284b50cf219ec33e825904b6198c335861f19fa18fc077826d052234442e781a503460f9c1f281b1036612fc35e801b069a124a0b1c28302aa296454182a500c6054444987d50fae27b40b18acf09de2b2c20882ac82c705540a888930faa1f5c2778acb14b22a0c4f6817104720a9407985fb0e16322a079c06308222b4c2c680f2826f11c417882f30016141c05a837b0bde04fa087c06305be371c5228ad5116e1bcc5a1818f052e2d42041c5bd03660a42028c24d110a08f411c887280130b7c00b81550ace020c20c892d00a2048400482a30b72018c18287271a720a440d781ad051e1cbc34087290d9233f430f876b0ede159c04180b30b2a11a448c847505c6096412d8633048207240e588e1071e10044a5841b1b6216bc24784bd08f61ba42c883bb08ae04bc07d8717020a0c4c35d408b8b660e82041c063001216540288155120e19d449640098ace020c20c8051011609242ac80830012055416f896f120e24b416985a3053e06ac063cc6b1931022e004808302aa0b7c4b78969177a0a62041c0510116192c0aa808305aa159c059824900c61db448c892d0b2e0a7409084750cf219ec33e86630c9a1b24697894b06f225642e1813d027e10fc17d80ff16ea253c135850b0dce0a2406340838492018c2b38155123224b44838597053a04840d584750cf219ec33e86530cc619ac6b5861f0c9a1b24129875702ce34bc21584310b7a16ec12c894b01de020c4ac80c7016a339c4a740c7810e031a041c0630b2e34bc4a5876b0ede0924296820d042205dc050808307b612bc1b582f90706253a041c0630b2e092407985af09821c5c32180830c6e04bc0b581da81df05d434f40c78a060772045c15500a2002416f896f12d2022c18f8298811724b448381ab0466048448c829d00c6165c2b382e30cf219ec33e866b0c3e193434b86c917c61d5c4b6842b0bf615242b98959129e021c6eb81dd09ea2ee41a8850b0b5616bc1e384b90d4e0df42c040519aaa00260aa8063018e00245da88ce8013031c004805100c61654045841901ba241a045c00900a2246449683bf0115031e16f83cc80a305540318009125a0a8c182872f0d020b7c1e6801700a21064483858504ea2382028c29705be005c0aa83cd0012018c319892d060a1cbc3408051016607a415185b902421c9c69c828f1232096c17182910e521b2467e81510b2a07144b6845d19ea2e242c584e1050a1dac3b7818d080209544a5865d0836148425e85ae80a3246449682a30b721dc43b685d905be241c16c85e70ba628ac0478e2a8013018c16f80090c9605541e680170eda1dc449680c705aa106405985c3123204fc09e808f053a0fd421f80e502c601441a882ad11c1031e16f80170c9600242ac80c707d22eea063c155125a241c14f8009047e0b7c1e6806312320b8c2cb86790cf619f43318cfd0d92094c69788e112960ccc4a783ef01170a5c4b64009852e0b7c0aa83cd02a2005c319876d0ee225bc0048bbb187e1064169811318120cbc5158191027e15d42b78445011e0d8437880ee801324b44b6876d00c624642cb818f0a16002416a85c30166023c09f813d01ca0fd421f86de8013018c49689190b2e063c285829d024211743b8876d120e1b4c0c6808b05c6031c09d8a2b0012023c028802501de039441b861b05fa0eac04f82dd129e252c4ac84b70aea07bc35040c7925a246414e890708ba04842da86d301160b8c3b8876d018e110c2f285ed099a09442bc857f12b213d428b837d0766173c4a7894b0e2a0cf46b5833103fa3512063c92d024216d40318919053a1b4c2cb818f0a161dc43b680c707e6167c2cd85e90bde0cdc2868579129612e4268841b0b5e1234382861509e5031e49681210b6a246414e86d30ee21db40fa85250bd615044ac80c707ea1014088810f026e0ba427680eb0556252c1d8857101c6253c0d48b710d520a42063c92d0322031c35083c10a82256429e85250ee21db4188850d0a320f142b1894e818f15044ac85b508ba1dc43b6869719fa173c27a80c703ce0a9c28c84d100fa0df44a78b87094107d60318919053a241c22e81210da6022c171818d0b2e1dc43b685f104ba256416d80ff0222043c09b84ed03de03ac350866506fa0ec4136894f03ea07dc70242db80c6246414e89070da6))))) (q (q (q (ReplayFast.packedGroup 6 0x16e450e84b909921b644e1403580c6004c3c8878d0036002416f89d508ba33fc19a801903121ca439784950d921a0422f8b850f46270c4e887e900b2262c02684e909d9006e06a814700120a0c0098009003634cc4e7845700c610444eb815110da00d44d287910f1a26044d6829d055a27442a184cb0bf616b42a48509139227342be83b302ea270a01ac0090506018c00980091a66273c20889a513320a9416f8981047205c415689d10bf61c2c16b8c7c803703540a3803502a2004c00489d710da27544d280dd135a014400980630b2e063c4e787910f1a0024120824f131a27442a180e301e6041c085801b09da272426f87e901ca27344e1809f170a102c25b40f38012004c0318597031e273c211811a81c7002400980630b2e063c4e78423053a16d4090845d00b2270c5c287050e0e19ac67e82910b9e345c38881a909ea0c1c071857a81bb018c00989a50b2e275422e815110da275c3c7878b006a07a400489ad024216d414e818f05c6273c33c867b0846198c3358cfd17c20a4438985cf04b613842c58d17092a272421d83ef13a2150c21389cd072a0f945e5826d095211e201ac03501ab09dc0044035806a051c0098009133208e40284035828e004c4ea8013134a2664004801302a221b401a80518506260201ac0090026018c2cb82a505c619f43648b77139e108c33c866302e22e1413689c301fe35fa00dc093076214dc1d4401382aa006c004805104ee004c01a8283073a0a6c03180d51506279c5ae830481ab00d4251811d087e0e7414d80b30026018c23480d51a6603742dc83050e5a1cbc34082e308ea0904502879d0f36280c3878bbf0776115c4ff8ddd140103762518125073a0a6c05981091472018c3eb87d513da2b2c6a1824105c604dc33e8d710d922e1456040d581ba27b412080f2806b149c009806302a2224c182872f0d020b8c12081768027004c06a84a3087e0e7414d806305be0a0c24a8035147a266c47b40d58946049408e843f073a0a6c05981091472018c06a87cb0f922a0c1418d43092a16e418289e701ca2a8c393809308222a7c50e86e70972132455085a515350356251843f0166018c06a8283052e037603183050e521b2406e8a0905522e145a48d73164d0376031860f092a05b45018d73170a2c8206ac4a3087e0e7414d84951596266c14b8ad28027149c0f4806308d205443a187490e8e1d144458893024216e418287270e521cbc69c86c90d020a3c14882e304b6004c2fb8d3310be0eec20884570d7a28746d884e700d6123c2c4815d0c8e18a42908659097e0952009c063060a1c9c67e810900261c4c065c42301aa046c38c84950173008405c405180c6006c00480cb038a043c0bf865100a22964182872f0d020b8c13e89c480a3018c119859501ba0b8c322805082ff18e403185950cea0544449410f838a018c2ec810905be1a7416c810f1472058c09d813f015a02d40bf8a59060a1cbc1418681138a0b8a0bfc17f00c5043e31c869d02a2043a0bfc28304661654171817f0cfa2804550882b0d922e1400a8055163d05fe11986488197006c00482770195058e00580b503e606d2065c15100c6176408482df0d3a0b6406580c50f6e296444282a10b720c1451c8a750e5e04fc09d8d4308221a041418a1d05c6278c019819681970b7c34e8151021e0a0c21c82df0bb20b64031869d021204fc05a800b19c2047409d8a390b2a037402887270e5e1a042c2879b13da032c5008a05054216e430d8a030dce27fa087c06311260c1439786810b0a05da028c595060a2fbc0cd8acf0a4a0974564401b82aa006a00ec29b0739006e00d800900a2315c0a8801d04ee222a00ec06318ae007418f88b11a66217c2088893053a05fa00ecc57022e002c16a88b504ee222c00e889280a304240318843108a054445b841914720e7425180b315560a6c21f8445024a350c24a8b430822115c1418a0b055a2d2c38784271ae22ccc0288b3a803b018c2cb87450212063c42f842f19c210fc2d4401b82aa006c004810f02c600241418009003a09dc0318109036616fc0e289c50aca34cc0b6818303461c2c6c084db19161adc0c886d513c5068e08481c50aca27140c181c9034604dc14d89ae839329440d58a8283470b7c2d88109038a15944e2818318b2314c0ff8191026e29420c1cd8109b6326c7068618803b002413b81b30bf61c2c08481c50aca34cc2df85c70d4627140e48d5f1b02060c0d18c2118f6322461d8d9b003a31fa0e4c5fb038a271465041b3838a0b7c14c41af94e206ac56241a38cc2018c35a819113c629cc53a817514dd06460d58a8302e227b20c1c12d010e073435a8c3881e72a0c24a80f31595058e53e8233038a089c0c181090aca0b7c13b82d91931043e0a881c50212018c16f88b7021e22142b28893053e06ac0b188b119320a641698d33111605b4208817f855a05de141887282c704240e2856504ee054416f82831116221444981ab038a21cc0bf82990bf61c2a087c233048e2212077c07f0d35006e0048277003501460ba8b28803705440aa810f0506006c0b182df01de10e40aa806300a205b40bb8a5113ce246c14f83dd0b1a06420bbc9df053a04de2cb841105c619f436485af026e28146c08e0c826f10441568b851b022c8a028c1550212018c16f84231a66) (ReplayFast.packedGroup 6 0x1d5c4e98bbb154d057e2aa814313a5047e172800700c201c40a18505010e17f4149827f04e6047c0c8819300a606240c2815e831337cc6fa8d1482bf22bc4d281bb1301047e2fe85551c36014c0c480f90326304c0f18c5080e3001c03081e50bfa0a4c08f8b2f107a0ec4038814302be274a08fc1e50bfa0a4c08f8ac50faa0ec40388143135a057e1668e27024e0b74048851103ad047e149814302be0b941d8807103ca17f414981910326014c08f8d1705ba37d43c6419381f21634143415f8bfa2724166855517760d94093827f14e206bc54f80330d6a2f120aac67702bd01c61658070823f117c28882ff0aa237b41e7407183be150c1144061800e0a4c0308349010e1414064807115a21f5c3ea821500a6050c4d68e2705d630d46f98df51c3101c603082eb02420a4c1a480c90a0a021c3068c350e3e18946eb8119182201c466281c7196101860038061159e2b443eb8ac50faa140410a805308be050c0c989ac80c3001c14985b500c22d1c37d82eb17760d94553809f016602d453c8155166e08dc3ab82b10a5a1954338406182860184175811e83272e74713411f82860a4c361805305f2047c0c9883b107215347138df50439064e2da812108ba0e8438d86c903260a6c16687211331064e0c8827304fe136c7068347195e06ac528411f828609fc01b84db1302137437a854c80c316d45968821104627241d08e270d861c6c02986c905d637cc5dd8b75153e2d5c58e40078526001c1048206800f047c704811f0526001c1a48099032607442fe808708b60184232841702a62dec42a81210b6a18345f4835f0e2a216410d885c80c317f4043892d026201845dd82cd120e064411689188327047c0c981d1889225b20c9c11f000e064c431886103c221520c9c11f0326054c4b441938326047e003808705260d2404c811f029617f40a7813100c22eec44982cd110a0644116888a823f001c0438293069202640648157036e13fc1758c34800f0a4c003820705260824003c1dd0bfa0a4c0e8800710aa147442682cd00c22eec09388511bc6214a003c1d103ba085c0a9807f0bfa0a4c4968131059a01845dd8365023e241c0c88919000e08b60d582b1184d085e0a9894e83a307740a58217029e17f414988930e921d1409882cd00c22eec1b2811f05ba22140c8888b000e144415881d0823f1504219811e84370b6c19d825e83bb07741498207052608260a5822c83bb055c10482e305e2219c430886510aa1174280841713de16d438f871d1a26193c239814919c60e34426885910ba0be429f804f10a2086c11b81ab025a0772178c19302a625b20c9c1530a021174125807f125a25ac1d1871d0262193c37b81dd0356241c0a08959072215b4262827f03250b8e0a581b7029e140422e88b3112608541d180530e360be436488ab16ae09cc4454209842e082216fc91b1512130c54a4241867a09020c8cc6b0321090622d80871bae140c31140d185ee103c040824116b603441ec869485b716d409086be855f0dfc1ca86950d4d0ab617b80f906c618846eb42ab872a1a545ad42a980122c5a153c00916250a9600489be8547165c0c742a19a32365454a429f8a0214144e5429d8b720a4210ac58d04290a26175860084e32e8c4384253933a099c4d585970836130c129426f801226da135c0091121099e00489b084ab11a43d042538b6a1732128c923138e244a036c2bb0572265a015c923056a244a006c00d00da2a62006c02b0019085610a8a28849f09dc443424d82760ce20fdc5b903f50036006899c8493165c5e34187806a044c1698186828b13fc0a242479a560a12120c45304dd010602088a6847f251c4a2899b127900ee264803b136108f656e8ae715c6183c572423994d229b45358a6308aa1044094423387e6121a0ffc1ff07260e0456d422794be2de453241ef801207ba108c009162108360a78942841700243fa41f3893607ca0ffcadf06fe2bda0f9cd3503e507f60a5896e83f3053c48441f782a622920fac277002d07ce26685f083df053c4a041db829e215a0e6c153079907260048a66837f002445141b982a6229a0dac28102ad06ce0048a6502a6220a0d1c0091611066e0048a64832f06fc2f84191837e17d20c1c37306ae090c4f0417f961a2c5c5828ae515fa02945784177952229940b889f48083266c42f403f807e01020aecad515560ac453e4041808227f20aacad10df229e20a2c459171104de09b8b4909122cc209bc137147e13fc51b413182620512011c52306b60d84011830908fe14ca094c5950b6604a2008c01109d502ae55d803b1355011e055804682a300244dd85cb1365053655a8abb0b1a2af20a3c009137e26ac4ce8dc5037104de2808505165904c60a184fc821f043c4b8850512a1043e280850312a5042e19e8afa820f002403f8087113503fe085873681e7011458540e981262dfa022c1310089038e071852b0a522982071caf90a62299a06ec389083a1664294830f085903561d384030c6102c616781090d5a16a41a1406385922f6c0608e1e80a30ae415f8a80809b11746a04009829a002201ac11305a61684138400982aa002200dc58d092a05b2009c0b101d100260a380090506002413b80131302006c15789a500c6004c00d8009006a34cc4e7841102a20ab443689d1135a)) (q (ReplayFast.packedGroup 6 0x23dc228805d162602561cc84c317a901765728b0502a6229c0a489bf0d460cb40bf8af1025a348200ac0090029011e084842309de1c4471a8d171b02120a00ac015014605cc3d2808908de005c022803104ee2672018c019015601142cb8031031e26da018c26105ae01144cb801901560ac42cb81210b6a1e143c18017082e0ef42118283063617140b886db174e30f464680d3025a182424a89b3184610fc1af808f01ee26d41d58046802b028c00a86e3014605cc3d287cf0f9a054c448827709de2a040a68ab5004b165c227841711da11f41468b670e0e0df41a78ceb19fa2ac4049811e802b028c0b987a50112053c02e8015030e244a00ac597002a063c2854015814602240a7815310ae05cc3d28417012a23fc15881210eb61d7c2da844f0e3200540128a390272012421f80e501da0f5c03e809306fa0bd449c847309b21b344a086970d461a9c49d402587ea044468a84ed087601ec07581a906fa0a4420a8472802b1d6c3af809f016a02b4053893b09da00540248031004a24dc180830f1c7a24e46c98534812b028c1f8405d82a616d4227805d0276093c13b8a8f0b1a276c38f8d811a261acc54483ff076a338c17a8a8b012a246a09dc42304ee064c3e087bf091501760a981210b6a113c20b859702760a6c0178197031e0484027816d14c61a8c57a80bd07020d7c36583e10cd635ac1988291040a14d2017c1090846125408d843f08be0a0c09c87190e220bbc010802f147236042418d42805f0084177802f04c200cc0d9873b113621c402e80bb02e20cac44e8381175a0d7a09dc59704c204242da841719c204fc21f8447031612540cb818f021204fc05a800b07a204ec090804f0fde298c57a8d4305060ac41af8bc316be27cc0ca8ba6832f165c0d7419180122c32044c1910112028c02282a48323002416a80a303221fd458681970212045c1ce8af7114233842e1843f088e0a0c02a8495135227d456f84f115fe164c2648d630b1a260a0c8c0a305aa06ec0c8839d037106ee05182d503220e74670843f088e12544d485930376071e0a9826a8377054c0d7c18f10bd06460518191016606760e681da83230b540c841978146022416a83cd0166064609e813f088e101c4d4410f8cb61c4a044c00902e6028c3d2810f032e105c0c8819d008a02ac4ce81af137600ec3898d4b11d900ee4ce8597089e02240698495050626cc21d85c5084e26d41c08bd509721b6401d41af8156105c22784d91366034c3a58252833b09dc0c841978146036a0c9c153110d06460518016831331ac2b28407032d061622789ef071a087a0b9c1c501460a62069cd0b01a5047e208858d14660f22087c0a30031036e02289b881470a0400340758b1a01d204dc44f0c2227ba03acd0b00a501c63ab8d3b02e501862c6869100a500c621086e4800f001c0188061052601d403888bc80eb0a4c06d4061829e001c018829300c22634038c2eb1776026a030c29301b600c6003829300c201c449980750bfa00c446a82cd0aaa2eec1b2819104fe243448f80330376239203ac06100e225b44ba841708a224cc003829300ea235416680a3121a049c1758bbb1bc6247a051c7770ef2389c1668971057a050403e809112b6043c4a9838d1c4a0cf46ea407580c200c4038c061000e0a4c03885fd0312047c03a88c311fa0b345dd8365024e09fc488803311ba07b424f40758146062408f85fd052606bc2da81210bfa11740c2829b058e0b3445f80750c0a19cc33588c91a261c541d889dd0b9e014c27a82f90afa231c2a08e3d119506162fe8293032209fc139818511b6185c47d41858b2e378c0c78185117d047e0f285fd0aaa0b2c6e1811f11a6230c2c9818f00a506260a480a38bfa0a4c496896b0146233c166855517760d94093827f120e246401981bb11c1028e49685b5024207942fe8189120e06ac15b82910cde19cc333862d014609cc48c40a38eda07940b9813511c2027c0518959075615044bd857f0afa0d140f941898eda24b42fe8b530596047c2a3891900a609fc159858d11c231bc65c819d03aa332424d8cca80e30bac0384075917e1d5c460407180c2001c149818900ea01c40c98931035f234c48582cd1776049c6f1891c832711740c9892f118623f42808365046e027c05a89290a5a0e341b741938326234448482cd1776049c6f1891a832716d420b845d13de1c5438f866b1a2611cc1c681af0eae09cc0c941af917e10dc4814193918210dc48a407180ea0b2c038827f04e600dc2e288c111a623444658245098a165c20b8501071a153a03ac92d119e0b345dd8365123202cc03a8de3120d06260308149125a25a40c482cb04fe09cc4708919048a0acc65d4189925a25a448382b7040501860038061029e0a4c56981890bfa06bc53d81ab028627541668127177609fc5548a090462064a0d7c5fd0aaa11320c4cad305262d240c48a7b046e06ac0a189d5059a049c0c982731551064e1588c9883130a4c0a189d502bf09fc01b4061829e018208fc543059608a408f4071816e2e7a030c00700c217f40388ad1028626b42aa8df31bea09fc52c8d1513da014c11880f90b1a311a08fc5fd0a8619fc1658dc30a8e10f4119407180e201842fe8007024216d408f815f0c3a375c37d80f9030b0624029415f8bfa19ac0af8a790286) (q (ReplayFast.packedGroup 6 0x57c04581fb0e2a34144e38a7914a235745188a72802b007404d801502920a9200ec0070136005400e80a780122c6a00ec09b002a0a9c00e809b002a002455e401d813600540048451014e06e458b8595100e20242dc800709de36045728399098638cc109801d0471029e004806481370a0400a827b002a00f4003801500b600dc149809a8147343420c811d015e09e204dc8f7029e07ec224815f04f102260db844880eb0df4508405b829e25e201bc14f1265005601b8277002900de02d803703dd01060048940806f016c258800700b6055c00a8037083228c42a98113052615940fc82c500820ae403a8ccd194e06ac51d4075800e0a2202ec9b31a4a26d202dc01500b609dc00482730dc5016e004801504ee00541398041002a113c0a789430292105c46284d91272054c42b8419010a084c47f4041800e01040048b15029e029a020c009000e016c0208281157d011e003804680b700540038277008e1a94149814f11f225dc0a9841710d20614518895c808f053c4a3401580120052020c14f126900de0a48bfe805305244ce40259272022449b4015802a0094014814f02920a044614029804a00540554025802a001c2278025052600a401b80411236271c393814f19fa016c31d8b8900ea09a40a4829e8083105c14985b5089e13640208987030a27bc38a871f1a0a344c2e8869319c626844d185250582267a020c417138e1c9c3948cfd0d9227bc5d18c85026500de4c889a7138e1c9c67e89ef033100a601482810292235a014c1150d4900960038015001a113c00b80d705421c9c67e863b09aa01144ce80d302a100560038015004a00a40a78281125d00a6149844f029e00a42d980370b2a105c020850117121c5438f871b1a0a344c36485db08e615842d74041850223aa01bc93114422a1404581530e2a2254682821906a6296a014c2811269009600a8a81053200540a7892315761f3c3e68153112213bc0b6814d004900560a785b5000e113c014891b00820a4c13f8015006e22342ca841709b221dc04d885310de222426280750b9900de14985b5006e011c2ca841709b201744f781850e2a341452b85db149e2934292846a80bb0a4c22788e9142a360403a85a71425011e50c81fb14a50056227892114362ab44f480151b021404122817d15390106227891315322a543df87c1082e064c6c084ef05be04a40b64029829e16d4003844f00520a4c13f80a3014e16644e3872719fa01044ed8053036a1664149822f006e058c023867503f1010602e8041006e29fa053c28112e5028e05189c70e4e1ca467e86c913de2364117887d082e2e8a051c0a3082e029c43f89ef02a61c6c5e98874814f105c2da822f006e27bc38a871b0cd61b243ab8ba313c9028e140897680bb054c45c40418cea291a014c14f000e00a41088b1512821fec3fe8153037e183c277816c8053053c2da8007089e017415a8599138e38cc393872d19fa344c1f78041005201e46c087e5008e08f203cc007128635a411f405d963220344a3859702a6063c454804702d90106227847302d2105c58180a3128500a61cf839b114a226c17c8040802b054c44740078012001c14080151616001c13b801509aa005400380a702422c5c2da844f02e61e9403c805d017607dc38c8109050627e440288010d4628e46c084ef15f6350c5718b03065a05e41dd8aef00520bdc03e82ae8177005454a80a7000e0a0c4fc8b170b6a01e40b9805d14d205c43d280cf03ee29a4084880510021a8c51c8d8109de2bec57184e516060cb40e18aef06060bdc0958c7f03e231da03cc01500f22c2a056c1490f05009e2068026815705244d540a7802a2aea03cc079002a135203cc00704ee001c00a8b0b0ffe2c5c54a8b111576017453482b101462c0c1dd840d09b20a0c4fc823b02a622946c08ae3098e01e2051cb0b100a200427781f680bb315c0fb4007800e017204ec5b7009d025e1218c0a810b0e641c68085126d02260a9847310ae0e34042cd29127502061c6852d033d01e609085b5089e11941cc8ce305c21b2c36686d109f613dc33582db19fa1bdc5f082911a221bb42b5858303620cfa02ec015041a2c2a010c14f0041016e0a488d0807b053c22540218292230a00ac009002a09dc00a80a3030e005a00ac01501462adc5868089007a016c54881210b6a05dc2cb845d0ff21fd42378045031e26e457f8109014e0ef421184951142046c18d8719087e117c388813915da0bd401080bb1c46020457b8b690555016e141803d81460a140518015161a05cc3d28ab7152224fc087858b0d862bfc20f83cd002e022453282b10b2e04842da845d007a2c24304805b15da024c1998adf16ae1c14383866b19fa025a02dc2b1024216d41f7805d0e2a2bdc331866b016a0924148820103d630da01ec7a50d462bdc01e83b10126145c22f81e700f20d8201ec05b15be0c3c2338559156e2a4409081010ff21fd4576833d086a06340a58719010a027401e8049145e28e417a83f507a9027604e82570cba182c0ac8b9502322d5204ecb9702322d62042c12d010a2e5c04e8b9480b7108402d40a78ff21fd413b84ef15220a8c57f405d824216d422e851a80b7016c17484d30632069a00ac009002a028c0a489bf029e25140a988a71b022b9413b8a970b2e201c40484ef02e6) (ReplayFast.packedGroup 6 0x16cc22e8121012e02c438a860d0b9e1bec0a185d1090a253c48c872700a62ec417c8d3912b2252c14e830f0836072c5d48bcf05ce2f0a04bc12108ba022c2d989d31a321c9c5ef8d3919fa2e6414e408b856a0aec4d2405f893a04845fe8595015e22ba00ec2930002057c00e88f3143e283c52081210572346439387291a72199c14e8273142e2f7c0f58248803b0a4c0af800104e6007452c8a83057e2f7c118827f13d9007600a80010526057c003816304e616cc00e8a79120e29443db8223196e271c51580610e4e1024538401d85720072027c0090ff1011e0048a90807f058463a403b8a4a14c412e8af68063040c2cc83bb08d2022c6774029894a24b2010c05f1232222c4f3803f012d00760908a930e9a34e43938e410bbe177455040018012007400080210292262414989aa80430714014801d0002008200ec01d000e00040188153112d00c600e800700021f7c3f08015029e24d46c084ef15862b5c566858d04422b1c196802985020a6200ec00900520004003801d006201e40e3403180021b8c00ec28100020074149802900020054003815f02c6053c149815f0b66113c498875511d623f42ca84170062244415f8d95009a2844393872906fa33f43648b89180213d4493806105f2117c492808d070e2e1468d892911ba02d42ce813880631d541628a310e061ab44948b7507da2492014c0290002071c0008281003900a60008029156a183c55d40298002014c149815f029e0a0449888fd00521634518804d057e2442014c5b3126223f449489dd19d21d0200ec153029e2152000c009000e034c00080d701a6001c000801d0f4a20344058047002a00a4277868280532c64406880b0b6a2c1c4ee81530e3e22a46898d81065a2efc0b481ff07a50006004814901a6013c4de801d0f4a00040238015003209dc0148147007600c203cc725017d013e02381090242034c2da8153017a013c39f873b110e229415a8417032e0134065802e809f02f400a80d3008e00743d2844f1b02013c1ce84a301660a6c21f844501d20a8424a84270e5a009c6898473013a07fc2428aee809f011c6c08015003a034c3d280bd021216d400380bf02c60b641968027027e01e405a8a8f01fa013c5318bab15e902f613b804680f316d42278465077601e423986cb0d9a0b6c67e89dd10022bbc5df810a80f3089c15c848510022bbc5df81fe808f034c00b800900f2034c023407980f2159c069819d00f300240a78015000e034c30185b5089e250c2ca841700f200ac489825114221c9c394837d19fa1b245c484f50b0212e43d3407981a6250c20b85950ebe1d6c00a80dd000e180c2278113083223fc15c82131b7208fc1be87270e5a33f46898b8909ea160425580e500f224dc05e84cf01aa24ea047c08f03cd039671e8393127624e405a80e881bb0a64069c281003a0a4c069814f0381034e00e82930a9500760e2801d0531031631381d30c25007614080c5003a001c35240c5838a0a64062801d038a001c0af814f02a621a2062c1c50532053c062801d038a16d42278015000e24843bd877d121e04840a981ab0eae0ac430288690cd625541d887150e26173c4bb806114560b9c0aa8ca103aa3182062c1c504e60a6200ec1c505320054139801d029e03140a4844f11820ad44e387270e5a33f4689860d1192054c4268bb1119638f446382f911a6121402940c5824205240a788c10e9a22fa00ec273029e071400e815f02a60b9442987330e62219415a89c7049a0134393806119fa183442d401d9b9219d4172801b0e9e03144858441009a3424515872700c233f4306890080370ad415c88fa802b005400d8ad3002a006c0c8801500360074064c28112d9007600a801b052623dc5a4800716a2050c0fd89d514f6057c0db401b802a001c00d8ad5000e005400d80c90502001c00a801b003a03260048b0e803b006c003801512de18d400d8007002a04845a58293148a25bc2da83a10e2a19ac0a588b702be29f45f1827302b9006e00a801b003a024e049800901e5024e00489b8803b007400a801b0a9a0a044b4408b82060eec091840f061e1aec21a862b06d204d200ec2810036005424e80070bfe0a4c00d80150266007404587151a0a271c0588093134902c668285d10df5024e161808b0e2a341428089d3119e35646ae814b0a4a273443680b708ee263c0c080c90d5d007609981fb115d006e00a801b0126068a00dc0150126026c0698093003a005400485b31616165400d8a91056a172c05d8d0b15d9006e22e87f90fea09d405882cf0d5a27d457f801b098a10442e640d38126007400a80070136033e0cd82b9019e02fe13b849505b202fa067c00901772bfc2428b0a8137002455b40938502007600a801d00122adc00a801d0532002449f81a30b660f340498a6514ae0ae45858727090a107c67e8aff028a2bb417c8a4315bd024e00485b3083202cc54885cb15da024c07583a5075e2bdc06e8ade803b005400e8293147e2b3c0ab8b470b2a057c33a8a76803b005400e892d0526005450f808b0e2a34140a5889315a235640af852b14b100761498015003a290447987a90f560c2c0a5845d00a621ec0af8a0f14ae0ae43938729009a33f43648b89026e018417c8703146a2d5c718401d803a022c38a8d05138e09cc64b401d8526)))) (q (q (ReplayFast.packedGroup 6 0x42fd8549052a0a5c3d28a8d050613e44f84033800600a40008d33021236040108037052a0a5c3d2803100161594019403d81861f9a01cc573000100ce00085fb0a920a5414b87a5035611440198039007a0e1c1878e3d195a1b2c1d880df01c219ac6b58a8b0dd610c43ab403d80020a542b98ad88073021c1c08c2b01be32b2019c0010bf60a5414b87a515ea2b6c2b98ae9010e0bdc6158d9b1951002e0008295052e1e940d581090aca0b64084813f15320a0c15889fb0066002a00dc03700020a5401382970f4a119455d87ff10062c0c54a8ae308a206ac09083bb0562006c2df85490bf615cc57d8aef070e0c3c19e808705ee0d5415786b10d2a1a642dd866b1ad60fe467b855702ce0a2c1b6832307960fac07a852f0142123c07d831480372aec54a82b105b22c6409f8599053a02d469c801b15f500de0008295052e1e945348a6314ba00dc2a4857314c2030c52f40379496295416c8a6d027e0ad404f80b508522982010c0031b0200a40008295052e1e94699803908a205b40108ab915762abc11b84c302fa02042818ab3156202d41a0804c8043000c01480011a6605b42288039052a0a5c3d281ab0212159401b8a391b0200f402380b502721114010804d0506136c4c289f70462326a026c2370986338c0be86cf0da2140c37b86890a4a0ddc1d28a8b0b2e2eba010c12515c22a243f287e300422b6428980e70639011e0008295052e1e946c0806902d21b3c36886c90dee011c026805112362e1414189f680a308dc2968688809b000414a8d331b02009c57c8c811519011e6c08001052a01a40b486cf0d9234cc0138ae115122e8c2e4403d88a206ac1088a9515c60084158839919c62bbc365866b1ad62f94218832515f602d41d28341027e0ddc2f58cac8073000414a8d81039229a45258a5d08a2165c04a40378c0e0b6409f809f016a154c01b8039157e378c54c403981c601446664037839229b4531837114c100d634181b30f4a054c135868b114900c62288465035616e415c81210cea0a741f185950ce634e45718d130d821c9c71e833b0bbe1b7457d402984ee000a003c67503f6165458840038012000414a8017033a001c001814f00020a5414b87a5128e1d7c3ad89430b7e00a42a485fb0ae624ec49c8087050a34ac49b80a50a1600be6c684610b8218f2014c001052e005414a89431226165c49188ff0562105c09084510f4a06ac0208285031a008449c808508e61b2c3358be5010616ec000829508a21d743ac8b6517aa123c26184bb126e0ebc3638c4318ba18bc0b54021872e0eda00ac5bf08e2148c0c48565037a01dc2ea81a0801705c463a400780020a540ce80170dc6000c0a7811300020a5414b87a5128e23fc4a18c09177a0b4c01a81ab08a2105c2928041027e05bc11b809f016a083c49d8c630cad000e00082950dc60a5c3d2814f11fe1a2c4a140018002000c0c88001000600540018001000e0a4c0af800a800f00040018007002b06dc06440078002000c003800b93aa050c06440078002001c0018b5115a616e414988f714f62a4c69c8727002a002c2ca8b4c80170ae42dc85e317e2149412e8b388007001c0018001014e001c00180010502016a001c0090002000c01080668007002c000802108a206e40008abd0b72201c0018015000e10641ce8d8100f2036454b829b004e0df46e9400b800611940008015000e002c0108809100e29ac14c8abd152e0b64154860308a2048415c85b917ce105c0a982131aae229c01787271b020cb435e8bbf15e20d2c0bf40218502000a00dc72717e1002e13b800380120004032800b000600040328001007a0054000829311ee053c499891f121a006c2dc85990eae34e43938bf10bc6256c292815304ba219a001c00300020194005c001007a0a4c0af80010111000e000800300ca000401e8001052623dc01b85950016028c0db400b8cea2432001c001029e25d2000c0090006001c0008b0f0502000c00380010d1a000c0038001161e0a04001800700022c3c00581fd116d002e140800700020a4c001815f14fa2d3c56a85b5148a25bc1398aab02ba1d5c3378667049209fc33440038006002c000809280070004005809b00160004105804f000e00240018109019e09dc02382b50176108c38c8495023602e43884003801600041e680010016002458582990416013c0038603002a008400184ef073a0a6c05d4003816607a42ca80090fe61fdc090845d038a16cc49f8419008e32dc0ad8101056a271c2c3858b0972120439387290e2a34e433385cf053a09b427a84e1094e2d8c3218adf0992000a010c01500160a64000800916161654090845d0416013c00386030b66066c15c8db901761c9c03c8d3919fa24fc14e85cf035213d4047802113ea09d416c8a2a8043107c19484b909922d8c56f401d89be109c0b280b70a8a015c291803904550046207803080170a04000801d02620074000801505020a4c0058bfb11e5002e014808b00be09cc164829300c2002c1758021013203bc61780c500221262010c2eb04fe025c02982c905f2013401085e1056a303408c8c4c80c31514031404d85921db448c824d056a018402640978d86121415a89188117048402f8595015e38b202fce0b12d500761408293003a04cc00e8001002a017c24e82730116) (q (ReplayFast.packedGroup 6 0xc5c57b82970f4a22846998aff161610441dd8599156e0ad42dc812115be1ae41c58d630992010c12186850d1e0c9c3358641051e09940d240058822115c1dd8599056a16e42348121138e1c9c394861f1a721af436486bb025e0a4414784e700d603c408283df01f6096c0028a1d0b1e12f43624013800e0034005800f000600240008295161634cc57f84570416013c6c0870f00260a0c56f8aed15ee05d44fa400f800600240008295052e0a0c007400b801a0024000829500062c3c0038a910b322adc15a8121052e1e9400b83cd127e0404585800b0336004c0598af709021c1430e86950d56007457f8461003e2bb422d808707ae1bbc17a81ff0d4d007e0008461052a000c105804f0a2a0ec417c808d003e2b7c68d8139170a049437f89f4803b002422b80f906c6375c09782f515da01f432f400b8b7200240058a92801f2c3c55b8a91056a1e940cd82d902ee049c0d5803e801b0024000829500062c3c0038a91156e068c0068d3315fe2c2c20889c7174a1ca2006c001052a000c0d18009161e001c5488599156e0ad42dc8121052e1e943f987f70b8e0f3449f8101161632dc4e3815b001a34fc39384bb0982096c69c85910dfa0a42006c0f90826115c1dd82b50b7211a409080090fe6271c12a87270c3e34e467586bd1bae04bc148828f06b20d8c19d84e700d62bb403e825b05ea125c231835d05da1b82003c001052a000c0048ab7161e0a5c3d28b0b0b2a001c13b85b90012005c1e6841903362a4c15c800b807619b2003c0030012000414a8b0b161e2adc14b87a5000e01140cd89b9083209dc1e640038012002c000829502920a5c0018019001e26ec01089b5002e00b4056801b136234cc137845101561e944de80c31c7a26cc36585ad1a0a27046ab801d001900862368bb102ca0eac21380b707ee10ec22180eb003e01ca00ec001052a002c0fa401b80020a5c2128d8913161fa402c8c9301fd003e00082950016005c0a48451052e1e9400189bd003626c41cc8ce30d9e1b4436486f7004216fc007899d170a0072007c2d104fa1494007897c8043338c36784c3138216545d7401b801605240008295137a005c699826f081a00640018d89021a267400d81690d9e1b245d1801d850625f200dc38d072e0172005c0090015004e2a2825c8017000414a82970f4a000c23285c708a2054c0058013063e006c0e387390e7a12444548121077610342dc88a50b2a09dc44382b5138e284439387291a7233ac35e86c9053a0a3c19d84e7003a06b412c825b11321c8c141889d10e20d7c1b387a711da226c35d84bf091e0c8408282f50e2e03ec1e5401d870e0e4c44e83171135006e000800300260c7c0058d3308a20a5414b8d810832009c00e801b00460e7414d8001052a34cc6c080270832008423986cb0d9e341436480251aae2a041418b8513d5009620c8a9905062e4a011c37d070e1fac06c402195f62aec58c8a95070e301200dc39d0536106457187e3155e2b9c29d80d90b7201d2009c00b02a611440018001052a171c0098491037e1034452801b073611cc36786c9049e0a0c138401b80020a5445281bf0e76042414b87a508e21094141899310e2131400d860700aa170a00dcbd1198612b4634870109ae331423f81cf03b232842998c2e8027002c08480011a661144001829518ae3604059839d0832128c51c802705361114092801b0a76004c0118021012a2ae2011c41918ae14ec04a8b148043000414a8d331b02009c0848a390b722844719837d00d21ff43fd83751a860892009cae115ce1f943f18aaf0b7228446a1837d00d2004c5cd401b95762c4458c8ae3152a0e64602400b829e11440008295052e1e942388003033a1d7c3ad80b30832244c00589470b7e170c0a082d5063e24ec4a1813f027a010420b83fb080e10fc222838d0abe11cc1e186cd0d9e1a5c3648ba311be01ec03e80910ad224e2005c14f00020a54001819d0832244c49180b308a200ac2dc85991286105c6ab8a110e5a0df4689800b008203b40758719003624dc1c3839312762ec449c401b8eb61d7c054804b12761cdc1c08938801711447198e250049000e004801b00020a5400580ab00320a5c3d280031a6605241378021138215244de89b50ae626cc06182671b1209dc2038b608043000414a82970f4a265c0d5812100da0a7469c87271aae26f200dc00300020a5414b800b0156006c00c87a51a6611440a4816d1376265c4de8237035600846c48277080e2fac13180c70abd00863d282371362130c1cc817d010213d428189b513660e941a084630046321c1ad817b1955006e3d28149138226ec0fd89968017000414a800b038e006c14b8003006a06cc3d281ab021215940a985730132041c14188710462309200dc00b00020a5c14a81b30052000c08485650f4a006c3d281ab08a2054c44388a5037e0ac42cb8237193232842d885eb193a327c2ad855d17a9006e0d5860705b232846f182371235002e00080031a6604240148d810042006c01b8295052e1e94228800b155e2a0455a8597006215242b98ab301862ac2018c2d9157e04fc1f680b51565002e00080031a6604240148d810042006c01b82970aca0a543d281ab0062002c0198139087e00e4023804d0fde00f43f1404d800217ec0f285bf0bae1704287863c808f) (ReplayFast.packedGroup 4 0x2c57f82ad048e2b7a005c0010bf616fc14a80030416013c01740078006000414a8009127e0f3400b80050b7e2adc09082970f4a082c02781a3000e0b54059824d02821064585813f027a2bdc5488407087e17e4292851f15be2dd417d8aff15da03e41c18240800f000414a8297000600240d1819b000a005c1e6893f002a1e9455b81ab030e001c57f828508c208dc105804f1a2a1c641fa8a390092301a003c00900020a54001893f052e1e9455b819b0356068c11b80f91881001600082950006002455b820b009e0a5c58785b9000e2a4415a800d001634cc57f8457000a26e400c800f00422bdc00d801115bd003e001800900020a545858ab7152216e414b87a5033601c435c400580020a540048003001634cc57f8457077600345878ab7000e2a4415a85b908d2048414b87a5001e004c450807f003a2bb404c800515be1c8c57b8385072a0cf415584b30c3a1b046eb8673078e0a440e78c1c800b000c000829500122c3c0038a91001a002c0078013003a2bb414b87a5114201fc0848b0b1a662bfc55b87f30fee034457b8545018204e4222837b061a001200ec001052a0a5c00480031a662bfc585845707762adc15a85b908d204842318515003a10941d6801f0e4e355a00fc1090d7a0cec0378360803b002400082950006))) (q (ReplayFast.packedGroup 3 0x115c2a48af702ea1ae2005c007000a000414a80030416013c0058011001e006408482d500aa0932008c00b00020a5400181a3001200140038b0b052e1e9456f84c3001e228400c824b019a045c14183b91905003e00082950006002400280071616002c62b80da8017000414a800300122c2c00580da801b101c5f585f28017000414a829700121e940018ab7033606ac0028015000e04240d18237001610946c488a100fe01bc612400b80020a5414b80090f4a000c55b819b0356001400a81a3046e001c5858adf09860a0c26d8c9a800f001400082950006002455b8121052e1e9400b83cd127e001c5de857315da) (q (ReplayFast.packedGroup 2 0x3c576400d800a000400585fb000e16fc14a800300122adc14b87a5033615cc00681ab15da021c0098d890506228400c809903060042009c001052a0a5c00487a500060014005857315da021c55b819b0356003c4508019013208d4008c0151849003e0048001052a000c56f800b000e34cc57f80051616) (ReplayFast.packedGroup 0 0x240018001052a00142df8007001617ec006870d0996006401c84071b12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21568 : (runProg 6 (evenMask 217) (s21568,get4 s21568 0) p21568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 18] [40] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u89 := (R u94 (R u92 (R u90 Z1334 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1344 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1345 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1346 90) 92) 94)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4578 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1160,(R Z5398 u112 112),Z1160,Z1160⟩,⟨(R u107 Z2237 107),(R Z6788 u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u14 Z262 14),(R Z4815 u93 93),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z5653 u93 93),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u113 Z2509 113),(R Z7506 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R u43 Z522 43),Z4971,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1775,Z5775,Z1775,Z1775⟩,Z2749,Z3848⟩,⟨⟨Z967,(R Z5203 u112 112),Z967,Z967⟩,⟨Z2051,(R Z6124 u88 88),Z2051,Z2051⟩,(R Z2892 u88 88),(R Z4212 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4630 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1192,(R (R Z5461 u93 93) u124 124),Z1192,Z1192⟩,⟨(R u107 Z2270 107),(R Z6947 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3454⟩,⟨⟨Z316,(R Z4863 u112 112),Z316,Z316⟩,⟨Z1575,(R Z5688 u112 112),Z1575,Z1575⟩,⟨(R (R Z2574 u82 82) u122 122),(R (R Z7577 u64 64) u88 88),(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,Z3682⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5001,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1837,(R Z5802 u112 112),Z1837,Z1837⟩,Z2784,Z3879⟩,⟨⟨Z1008,Z5250,Z1008,Z1008⟩,⟨Z2076,(R (R Z6348 u64 64) u82 82),Z2076,Z2076⟩,(R u107 Z3044 107),Z4314⟩⟩,⟨⟨⟨Z159,(R Z4704 u112 112),Z159,Z159⟩,⟨Z1212,(R (R Z5500 u112 112) u124 124),Z1212,Z1212⟩,⟨(R u109 Z2324 109),(R (R Z7215 u74 74) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3515⟩,⟨⟨Z346,Z4925,Z346,Z346⟩,⟨Z1591,(R (R Z5720 u93 93) u112 112),Z1591,Z1591⟩,⟨Z2639,(R (R Z7677 u64 64) u88 88),Z2639,Z2639⟩,Z3733⟩,⟨⟨Z776,Z5017,Z776,Z776⟩,⟨(R u109 Z1918 109),(R Z5855 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2821,Z4016⟩,⟨⟨(R Z1093 u93 93),Z5276,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6452 u88 88) u89 89),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109),Z4476⟩⟩,⟨⟨⟨Z193,(R Z4746 u112 112),Z193,Z193⟩,⟨Z1360,Z5544,Z1360,Z1360⟩,⟨(R u109 Z2361 109),(R (R Z7422 u64 64) u82 82),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3559⟩,⟨⟨Z386,(R Z4947 u112 112),Z386,Z386⟩,⟨(R u16 Z1633 16),Z5757,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u49 Z2688 49),Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5043,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1993,Z6000,Z1993,Z1993⟩,Z2846,Z4088⟩,⟨⟨(R u94 Z1130 94),Z5330,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u43 Z2216 43),Z6616,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3236 u64 64),(R Z4552 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4584,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z5410 u112 112),Z1168,Z1168⟩,⟨(R u107 Z2241 107),(R Z6824 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z270,Z4841,Z270,Z270⟩,⟨Z1484,Z5663,Z1484,Z1484⟩,⟨(R u113 Z2516 113),(R (R Z7510 u88 88) u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩,⟨⟨(R u107 Z545 107),Z4975,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1781,(R Z5779 u112 112),Z1781,Z1781⟩,Z2762,Z3860⟩,⟨⟨Z986,(R Z5211 u93 93),Z986,Z986⟩,⟨Z2055,Z6148,Z2055,Z2055⟩,Z2949,Z4224⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4648,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z5466,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2299 45),Z6967,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3460⟩,⟨⟨Z329,Z4867,Z329,Z329⟩,⟨Z1579,(R Z5700 u112 112),Z1579,Z1579⟩,⟨(R u49 Z2588 49),(R Z7617 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5005 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1863,(R Z5810 u112 112),Z1863,Z1863⟩,Z2795,Z3883⟩,⟨⟨Z1042,Z5257,Z1042,Z1042⟩,⟨Z2082,Z6372,Z2082,Z2082⟩,(R (R Z3074 u28 28) u64 64),(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z173,Z4716,Z173,Z173⟩,⟨Z1216,(R Z5521 u93 93),Z1216,Z1216⟩,⟨(R u109 Z2328 109),(R (R (R Z7246 u74 74) u89 89) u122 122),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3525⟩,⟨⟨Z351,Z4929,Z351,Z351⟩,⟨Z1606,(R (R Z5733 u93 93) u112 112),Z1606,Z1606⟩,⟨Z2648,(R Z7810 u122 122),Z2648,Z2648⟩,Z3756⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5023,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1943,(R Z5864 u112 112),Z1943,Z1943⟩,Z2831,(R Z4032 u112 112)⟩,⟨⟨Z1098,(R Z5287 u112 112),Z1098,Z1098⟩,⟨Z2176,(R Z6480 u88 88),Z2176,Z2176⟩,(R Z3179 u64 64),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4750,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1382 u28 28),(R Z5548 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7433 u64 64) u82 82) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3578⟩,⟨⟨(R Z402 u88 88),Z4954,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1658 92),Z5761,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u113 Z2708 113),Z3817⟩,⟨⟨Z906,(R Z5047 u112 112),Z906,Z906⟩,⟨Z2012,Z6045,Z2012,Z2012⟩,(R Z2864 u64 64),Z4100⟩,⟨⟨Z1148,Z5362,Z1148,Z1148⟩,⟨(R u43 Z2222 43),(R Z6628 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3244,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4600,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z5444,Z1172,Z1172⟩,⟨(R u43 Z2245 43),(R Z6880 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3326⟩,⟨⟨Z286,(R Z4849 u93 93),Z286,Z286⟩,⟨(R Z1490 u30 30),(R Z5667 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2526 49),Z7547,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3665⟩,⟨⟨(R u107 Z556 107),(R Z4991 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1792 43),(R Z5783 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2772,Z3866⟩,⟨⟨Z992,(R Z5219 u124 124),Z992,Z992⟩,⟨Z2059,Z6160,Z2059,Z2059⟩,(R Z2971 u26 26),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4676 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,(R Z5470 u124 124),Z1202,Z1202⟩,⟨(R u45 Z2309 45),Z7012,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3489⟩,⟨⟨Z333,(R Z4894 u112 112),Z333,Z333⟩,⟨Z1583,(R Z5709 u93 93),Z1583,Z1583⟩,⟨(R u113 Z2605 113),(R Z7629 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩,⟨⟨Z724,(R (R Z5009 u93 93) u124 124),Z724,Z724⟩,⟨Z1885,(R Z5830 u112 112),Z1885,Z1885⟩,Z2807,Z3974⟩,⟨⟨Z1056,Z5268,Z1056,Z1056⟩,⟨Z2091,Z6384,Z2091,Z2091⟩,(R (R Z3078 u28 28) u64 64),Z4384⟩⟩,⟨⟨⟨Z179,Z4737,Z179,Z179⟩,⟨Z1221,(R Z5527 u112 112),Z1221,Z1221⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7288 u74 74) u122 122),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3533⟩,⟨⟨(R u16 Z358 16),Z4933,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1616,(R (R (R Z5744 u93 93) u112 112) u124 124),Z1616,Z1616⟩,⟨Z2667,(R Z7822 u64 64),Z2667,Z2667⟩,Z3761⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5032,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1959,(R Z5868 u112 112),Z1959,Z1959⟩,Z2836,Z4068⟩,⟨⟨Z1105,(R Z5303 u112 112),Z1105,Z1105⟩,⟨(R Z2203 u74 74),(R (R Z6490 u64 64) u88 88),(R Z2203 u74 74),(R Z2203 u74 74)⟩,(R (R Z3184 u30 30) u64 64),(R Z4520 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4789,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1412 u89 89),(R Z5561 u112 112),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7485 u64 64) u82 82),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3594⟩,⟨⟨(R u1 Z408 1),Z4960,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5766,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2726 113),Z3826⟩,⟨⟨Z941,Z5052,Z941,Z941⟩,⟨Z2021,Z6070,Z2021,Z2021⟩,Z2869,(R Z4104 u112 112)⟩,⟨⟨Z1152,Z5375,Z1152,Z1152⟩,⟨(R u107 Z2228 107),Z6656,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3258,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4612 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1188,(R Z5451 u124 124),Z1188,Z1188⟩,⟨(R u43 Z2249 43),(R Z6938 u82 82),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3382⟩,⟨⟨(R Z297 u78 78),Z4859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z5671,(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u49 Z2531 49),(R Z7570 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3674⟩,⟨⟨(R u16 Z576 16),(R Z4997 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u107 Z1818 107),(R Z5787 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2779,Z3875⟩,⟨⟨Z999,(R Z5230 u112 112),Z999,Z999⟩,⟨Z2066,(R (R Z6188 u74 74) u88 88),Z2066,Z2066⟩,(R u43 Z3018 43),Z4284⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4694 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R Z5489 u112 112),Z1206,Z1206⟩,⟨(R u109 Z2314 109),(R (R Z7188 u74 74) u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩,⟨⟨Z340,(R Z4898 u124 124),Z340,Z340⟩,⟨Z1587,(R Z5713 u93 93),Z1587,Z1587⟩,⟨Z2628,(R (R Z7665 u88 88) u122 122),Z2628,Z2628⟩,Z3718⟩,⟨⟨(R Z772 u80 80),Z5013,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1889,(R Z5845 u112 112),Z1889,Z1889⟩,Z2816,Z4009⟩,⟨⟨Z1065,(R Z5272 u112 112),Z1065,Z1065⟩,⟨(R Z2100 u112 112),Z6420,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u45 Z3121 45),(R Z4404 u112 112)⟩⟩,⟨⟨⟨Z185,Z4742,Z185,Z185⟩,⟨Z1266,(R (R Z5537 u93 93) u112 112),Z1266,Z1266⟩,⟨(R u45 Z2337 45),(R (R Z7412 u82 82) u89 89),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3545⟩,⟨⟨(R u16 Z367 16),Z4937,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1620 u93 93),Z5753,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2678 u124 124),(R Z7841 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5037 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1985,(R Z5981 u88 88),Z1985,Z1985⟩,Z2840,Z4081⟩,⟨⟨Z1114,(R Z5307 u124 124),Z1114,Z1114⟩,⟨(R u43 Z2210 43),(R (R Z6532 u64 64) u89 89),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3211,(R Z4540 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4803,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1444 92),(R (R Z5578 u112 112) u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2495 49),(R Z7500 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩,⟨⟨(R u14 Z472 14),Z4965,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1768,Z5770,Z1768,Z1768⟩,Z2737,Z3830⟩,⟨⟨Z957,Z5056,Z957,Z957⟩,⟨Z2047,(R Z6096 u122 122),Z2047,Z2047⟩,(R Z2888 u88 88),Z4116⟩,⟨⟨Z1156,(R Z5379 u124 124),Z1156,Z1156⟩,⟨(R u107 Z2233 107),(R Z6700 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263,(R Z4572 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4579 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1162,(R Z5403 u112 112),Z1162,Z1162⟩,⟨(R u107 Z2238 107),(R Z6794 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u14 Z264 14),Z4816,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (R Z5658 u93 93) u112 112),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u113 Z2510 113),(R Z7507 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R u43 Z531 43),Z4972,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1778,(R Z5776 u124 124),Z1778,Z1778⟩,Z2750,Z3854⟩,⟨⟨Z983,Z5204,Z983,Z983⟩,⟨Z2052,(R Z6128 u89 89),Z2052,Z2052⟩,(R u49 Z2902 49),Z4214⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4632 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5463 u93 93),Z1193,Z1193⟩,⟨(R u107 Z2272 107),Z6951,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3455⟩,⟨⟨Z320,Z4864,Z320,Z320⟩,⟨Z1576,(R Z5693 u112 112),Z1576,Z1576⟩,⟨Z2575,(R Z7584 u89 89),Z2575,Z2575⟩,Z3683⟩,⟨⟨(R u45 Z634 45),(R Z5002 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1858,(R Z5807 u112 112),Z1858,Z1858⟩,Z2786,Z3880⟩,⟨⟨(R Z1010 u28 28),Z5251,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2078,Z6352,Z2078,Z2078⟩,(R Z3047 u124 124),(R Z4326 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z4706 u112 112),Z160,Z160⟩,⟨Z1213,(R Z5501 u112 112),Z1213,Z1213⟩,⟨(R u109 Z2325 109),(R Z7221 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3517⟩,⟨⟨Z348,(R Z4926 u93 93),Z348,Z348⟩,⟨Z1603,(R Z5724 u93 93),Z1603,Z1603⟩,⟨Z2645,(R (R Z7681 u64 64) u88 88),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z5018 u124 124),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u109 Z1925 109),(R Z5856 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2822,(R Z4029 u112 112)⟩,⟨⟨(R Z1094 u93 93),(R Z5280 u112 112),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6461 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109),Z4480⟩⟩,⟨⟨⟨Z194,Z4747,Z194,Z194⟩,⟨Z1371,Z5545,Z1371,Z1371⟩,⟨(R u109 Z2363 109),(R (R (R Z7423 u82 82) u88 88) u89 89),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3572⟩,⟨⟨Z392,(R Z4949 u124 124),Z392,Z392⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5758 u124 124),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2693 49),Z3774⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5044 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1994,Z6016,Z1994,Z1994⟩,Z2847,Z4092⟩,⟨⟨Z1131,(R Z5335 u112 112),Z1131,Z1131⟩,⟨(R u43 Z2217 43),Z6620,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3237,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1169,(R Z5411 u112 112),Z1169,Z1169⟩,⟨Z2242,(R (R Z6828 u64 64) u88 88),Z2242,Z2242⟩,Z3322⟩,⟨⟨Z276,(R Z4844 u112 112),Z276,Z276⟩,⟨(R Z1487 u30 30),Z5664,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩,⟨⟨(R u107 Z547 107),(R Z4976 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1782,(R (R Z5780 u112 112) u124 124),Z1782,Z1782⟩,Z2763,Z3861⟩,⟨⟨Z988,Z5212,Z988,Z988⟩,⟨Z2056,Z6152,Z2056,Z2056⟩,Z2957,(R Z4233 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4654 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5467,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2300 45),(R Z6970 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3463⟩,⟨⟨Z330,(R Z4871 u112 112),Z330,Z330⟩,⟨Z1580,(R Z5701 u112 112),Z1580,Z1580⟩,⟨(R u113 Z2602 113),Z7618,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩,⟨⟨(R u14 Z676 14),(R Z5006 u93 93),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1876,(R Z5823 u112 112),Z1876,Z1876⟩,Z2796,Z3884⟩,⟨⟨Z1044,(R Z5258 u93 93),Z1044,Z1044⟩,⟨Z2085,Z6376,Z2085,Z2085⟩,(R (R Z3075 u28 28) u64 64),(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z174,(R Z4724 u124 124),Z174,Z174⟩,⟨Z1217,Z5522,Z1217,Z1217⟩,⟨(R u45 Z2330 45),(R (R Z7270 u74 74) u122 122),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩,⟨⟨Z352,Z4930,Z352,Z352⟩,⟨Z1607,(R (R Z5738 u93 93) u112 112),Z1607,Z1607⟩,⟨Z2651,(R Z7813 u122 122),Z2651,Z2651⟩,Z3758⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z5024 u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1947,(R Z5865 u112 112),Z1947,Z1947⟩,Z2833,(R Z4040 u124 124)⟩,⟨⟨Z1099,Z5288,Z1099,Z1099⟩,⟨Z2177,(R Z6481 u88 88),Z2177,Z2177⟩,(R (R Z3180 u30 30) u64 64),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1383 u28 28),Z5549,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7440 u82 82) u89 89),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3589⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4955 u93 93),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u94 (R u92 Z1664 92) 94),Z5762,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,(R u113 Z2714 113),Z3820⟩,⟨⟨(R Z907 u26 26),(R (R Z5048 u112 112) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2017,Z6048,Z2017,Z2017⟩,(R Z2865 u64 64),(R Z4101 u112 112)⟩,⟨⟨Z1149,(R Z5363 u93 93),Z1149,Z1149⟩,⟨(R u43 Z2224 43),Z6632,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3246,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4602 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1185,Z5445,Z1185,Z1185⟩,⟨(R u43 Z2246 43),(R (R Z6915 u74 74) u122 122),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3328⟩,⟨⟨Z289,(R (R Z4854 u93 93) u112 112),Z289,Z289⟩,⟨(R u94 (R u90 Z1556 90) 94),Z5668,(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u49 Z2527 49),Z7552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3668⟩,⟨⟨(R u107 Z557 107),Z4992,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u43 Z1793 43),Z5784,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2773,Z3868⟩,⟨⟨Z993,Z5223,Z993,Z993⟩,⟨Z2060,(R Z6168 u64 64),Z2060,Z2060⟩,Z2999,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5472,Z1203,Z1203⟩,⟨(R u45 Z2311 45),(R Z7030 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3491⟩,⟨⟨Z334,(R (R Z4895 u112 112) u124 124),Z334,Z334⟩,⟨Z1584,(R Z5710 u93 93),Z1584,Z1584⟩,⟨(R u113 Z2614 113),(R (R Z7639 u88 88) u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3713⟩,⟨⟨(R u16 Z732 16),(R Z5010 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1886,(R Z5831 u112 112),Z1886,Z1886⟩,Z2809,Z3976⟩,⟨⟨Z1057,Z5269,Z1057,Z1057⟩,⟨Z2094,Z6388,Z2094,Z2094⟩,(R u45 Z3108 45),Z4392⟩⟩,⟨⟨⟨Z180,Z4739,Z180,Z180⟩,⟨Z1223,(R Z5529 u124 124),Z1223,Z1223⟩,⟨(R u45 Z2334 45),(R (R Z7399 u82 82) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3536⟩,⟨⟨Z359,(R Z4934 u124 124),Z359,Z359⟩,⟨Z1617,(R (R Z5745 u93 93) u112 112),Z1617,Z1617⟩,⟨Z2673,(R Z7826 u64 64),Z2673,Z2673⟩,Z3762⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z5034,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,Z2837,Z4076⟩,⟨⟨Z1107,(R (R Z5304 u112 112) u124 124),Z1107,Z1107⟩,⟨(R (R Z2204 u74 74) u122 122),(R (R Z6492 u64 64) u88 88),(R (R Z2204 u74 74) u122 122),(R (R Z2204 u74 74) u122 122)⟩,(R u94 Z3199 94),(R Z4532 u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4794 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z5567 u112 112),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R Z2456 u64 64),(R Z7489 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3595⟩,⟨⟨(R u1 Z414 1),(R Z4961 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5767,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2731,Z3827⟩,⟨⟨Z945,Z5053,Z945,Z945⟩,⟨Z2043,Z6072,Z2043,Z2043⟩,Z2872,Z4108⟩,⟨⟨Z1153,Z5376,Z1153,Z1153⟩,⟨(R u107 Z2229 107),Z6664,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3260,(R Z4569 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1189,Z5453,Z1189,Z1189⟩,⟨(R u43 Z2250 43),(R Z6942 u82 82),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3418⟩,⟨⟨(R Z298 u78 78),Z4860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1572,(R Z5675 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R Z7573 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4998,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u107 Z1819 107),Z5788,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2780,Z3876⟩,⟨⟨Z1001,(R Z5247 u93 93),Z1001,Z1001⟩,⟨Z2067,(R Z6204 u74 74),Z2067,Z2067⟩,(R u107 Z3037 107),(R Z4294 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4696 u112 112),Z139,Z139⟩,⟨Z1208,Z5490,Z1208,Z1208⟩,⟨(R u109 Z2315 109),(R (R Z7203 u74 74) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩,⟨⟨Z341,Z4921,Z341,Z341⟩,⟨Z1588,(R (R Z5714 u93 93) u124 124),Z1588,Z1588⟩,⟨Z2633,(R (R Z7666 u64 64) u88 88),Z2633,Z2633⟩,Z3719⟩,⟨⟨(R Z773 u80 80),Z5014,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1890,(R Z5846 u112 112),Z1890,Z1890⟩,Z2817,Z4010⟩,⟨⟨Z1071,Z5273,Z1071,Z1071⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6436,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3124 45),(R Z4412 u124 124)⟩⟩,⟨⟨⟨Z186,Z4743,Z186,Z186⟩,⟨Z1267,(R (R Z5539 u93 93) u124 124),Z1267,Z1267⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7415 u82 82),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3546⟩,⟨⟨(R u16 Z370 16),Z4940,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1621 u93 93),Z5754,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2679 u124 124),(R Z7845 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5040,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1990,(R Z5984 u88 88),Z1990,Z1990⟩,Z2841,Z4082⟩,⟨⟨(R Z1116 u30 30),Z5317,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u43 Z2212 43),Z6604,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3232 u64 64),(R (R Z4544 u93 93) u124 124)⟩⟩,⟨⟨⟨Z244,(R Z4808 u112 112),Z244,Z244⟩,⟨(R u92 Z1445 92),(R Z5579 u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2505 49),(R (R Z7501 u88 88) u89 89),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩,⟨⟨(R u14 Z477 14),Z4967,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1770,(R Z5771 u124 124),Z1770,Z1770⟩,Z2745,Z3831⟩,⟨⟨Z958,Z5194,Z958,Z958⟩,⟨Z2048,(R Z6097 u64 64),Z2048,Z2048⟩,(R Z2889 u88 88),Z4118⟩,⟨⟨Z1157,Z5381,Z1157,Z1157⟩,⟨(R u107 Z2234 107),(R Z6708 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3292,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4580 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,(R Z5408 u112 112),Z1164,Z1164⟩,⟨(R u107 Z2239 107),Z6801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u14 Z265 14),(R Z4821 u112 112),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R Z5660 u93 93) u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u113 Z2511 113),(R Z7508 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3652⟩,⟨⟨(R u43 Z532 43),Z4973,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1779,Z5777,Z1779,Z1779⟩,Z2754,Z3858⟩,⟨⟨Z984,(R Z5205 u124 124),Z984,Z984⟩,⟨Z2053,Z6140,Z2053,Z2053⟩,(R (R Z2942 u89 89) u122 122),Z4216⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4636,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1194,Z5464,Z1194,Z1194⟩,⟨(R u107 Z2277 107),(R Z6959 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3456⟩,⟨⟨Z321,(R Z4865 u124 124),Z321,Z321⟩,⟨Z1577,(R Z5698 u112 112),Z1577,Z1577⟩,⟨(R u49 Z2576 49),Z7608,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨(R u109 Z657 109),(R Z5003 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1859,(R (R Z5808 u112 112) u124 124),Z1859,Z1859⟩,Z2787,Z3881⟩,⟨⟨(R Z1014 u28 28),(R Z5253 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2079,(R Z6356 u88 88),Z2079,Z2079⟩,Z3054,Z4330⟩⟩,⟨⟨⟨Z161,(R Z4708 u112 112),Z161,Z161⟩,⟨Z1214,(R Z5502 u112 112),Z1214,Z1214⟩,⟨(R u109 Z2326 109),(R (R Z7225 u74 74) u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3519⟩,⟨⟨Z349,Z4927,Z349,Z349⟩,⟨Z1604,(R (R Z5727 u93 93) u112 112),Z1604,Z1604⟩,⟨Z2646,(R (R Z7684 u64 64) u88 88),Z2646,Z2646⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z5019,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u109 Z1930 109),Z5862,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2823,(R Z4030 u112 112)⟩,⟨⟨Z1095,Z5281,Z1095,Z1095⟩,⟨Z2155,(R Z6464 u88 88),Z2155,Z2155⟩,(R u109 Z3145 109),Z4484⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4748 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R Z5546 u112 112),Z1374,Z1374⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7429 u82 82) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3574⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4950,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u94 (R u92 Z1652 92) 94),Z5759,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,(R u49 Z2694 49),Z3800⟩,⟨⟨(R Z904 u26 26),Z5045,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1995,Z6020,Z1995,Z1995⟩,Z2850,Z4096⟩,⟨⟨(R u94 Z1141 94),Z5339,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2218 43),(R Z6624 u122 122),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3241,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4588,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,Z5421,Z1170,Z1170⟩,⟨(R u43 Z2243 43),(R Z6862 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3324⟩,⟨⟨Z277,(R Z4846 u124 124),Z277,Z277⟩,⟨(R Z1488 u30 30),Z5665,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2521 113),(R Z7545 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3658⟩,⟨⟨(R u107 Z548 107),Z4977,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1784,(R Z5781 u112 112),Z1784,Z1784⟩,Z2764,Z3862⟩,⟨⟨Z989,(R Z5217 u112 112),Z989,Z989⟩,⟨Z2057,Z6156,Z2057,Z2057⟩,Z2958,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4656 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),(R Z5468 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2306 45),(R Z6978 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨Z331,(R Z4878 u112 112),Z331,Z331⟩,⟨Z1581,(R Z5706 u124 124),Z1581,Z1581⟩,⟨(R u113 Z2603 113),(R Z7622 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z5007 u93 93) u112 112),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1879,(R Z5828 u112 112),Z1879,Z1879⟩,Z2797,Z3885⟩,⟨⟨Z1050,(R (R Z5263 u93 93) u112 112),Z1050,Z1050⟩,⟨Z2087,Z6377,Z2087,Z2087⟩,(R Z3076 u28 28),(R Z4360 u124 124)⟩⟩,⟨⟨⟨Z176,Z4734,Z176,Z176⟩,⟨Z1218,Z5524,Z1218,Z1218⟩,⟨(R u45 Z2331 45),(R (R Z7271 u64 64) u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩,⟨⟨Z353,Z4931,Z353,Z353⟩,⟨Z1608,(R Z5742 u93 93),Z1608,Z1608⟩,⟨Z2661,(R Z7816 u64 64),Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5030,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1953,(R (R Z5866 u112 112) u124 124),Z1953,Z1953⟩,Z2834,Z4064⟩,⟨⟨Z1101,(R Z5293 u112 112),Z1101,Z1101⟩,⟨Z2178,(R Z6484 u88 88),Z2178,Z2178⟩,(R (R Z3181 u30 30) u64 64),(R Z4514 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4779 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1385 u28 28),Z5550,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7464 u82 82),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3591⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4956,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5763 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2720 113),Z3821⟩,⟨⟨(R Z908 u26 26),(R Z5049 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,(R Z2866 u64 64),(R Z4102 u112 112)⟩,⟨⟨Z1150,(R (R Z5368 u93 93) u112 112),Z1150,Z1150⟩,⟨(R u43 Z2225 43),Z6636,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3252,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4604 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,Z5446,Z1186,Z1186⟩,⟨(R u43 Z2247 43),(R Z6933 u82 82),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3337⟩,⟨⟨(R Z294 u78 78),(R (R Z4856 u93 93) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z5669 u124 124),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u49 Z2529 49),(R Z7555 u122 122),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩,⟨⟨Z565,Z4995,Z565,Z565⟩,⟨(R u43 Z1802 43),Z5785,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2774,Z3873⟩,⟨⟨Z995,(R Z5224 u93 93),Z995,Z995⟩,⟨Z2061,(R (R Z6173 u74 74) u82 82),Z2061,Z2061⟩,(R u43 Z3005 43),Z4276⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4684 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,(R Z5476 u112 112),Z1204,Z1204⟩,⟨(R u45 Z2312 45),(R Z7033 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3495⟩,⟨⟨Z335,(R Z4896 u112 112),Z335,Z335⟩,⟨Z1585,(R Z5711 u93 93),Z1585,Z1585⟩,⟨(R u113 Z2616 113),(R Z7661 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3715⟩,⟨⟨Z750,(R Z5011 u93 93),Z750,Z750⟩,⟨Z1887,(R Z5838 u112 112),Z1887,Z1887⟩,Z2813,Z3996⟩,⟨⟨Z1063,Z5270,Z1063,Z1063⟩,⟨(R Z2096 u112 112),(R Z6400 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u45 Z3115 45),Z4400⟩⟩,⟨⟨⟨Z182,(R Z4740 u93 93),Z182,Z182⟩,⟨Z1224,(R Z5532 u93 93),Z1224,Z1224⟩,⟨(R u45 Z2335 45),(R Z7406 u82 82),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3540⟩,⟨⟨(R u16 Z361 16),Z4935,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1618,(R (R Z5746 u93 93) u112 112),Z1618,Z1618⟩,⟨(R Z2675 u124 124),Z7834,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3763⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5035,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1965,(R Z5969 u82 82),Z1965,Z1965⟩,Z2838,(R Z4078 u93 93)⟩,⟨⟨Z1108,(R Z5305 u112 112),Z1108,Z1108⟩,⟨(R (R Z2205 u74 74) u122 122),(R Z6504 u89 89),(R (R Z2205 u74 74) u122 122),(R (R Z2205 u74 74) u122 122)⟩,(R u94 Z3200 94),(R (R Z4534 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4798,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5572 u112 112),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u49 Z2490 49),Z7493,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩,⟨⟨(R u1 Z420 1),(R Z4963 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,Z2734,Z3828⟩,⟨⟨Z953,(R Z5054 u124 124),Z953,Z953⟩,⟨Z2044,Z6084,Z2044,Z2044⟩,Z2874,(R Z4112 u124 124)⟩,⟨⟨Z1154,(R Z5377 u112 112),Z1154,Z1154⟩,⟨(R u107 Z2230 107),Z6692,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3261,(R Z4570 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4626,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R Z5454 u93 93),Z1190,Z1190⟩,⟨(R u43 Z2251 43),(R (R Z6944 u82 82) u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3451⟩,⟨⟨(R Z299 u78 78),Z4861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1573,Z5679,Z1573,Z1573⟩,⟨(R u113 Z2551 113),(R Z7574 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩,⟨⟨Z618,(R Z4999 u124 124),Z618,Z618⟩,⟨(R u107 Z1828 107),(R Z5791 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2781,Z3877⟩,⟨⟨Z1002,Z5248,Z1002,Z1002⟩,⟨Z2068,(R Z6220 u74 74),Z2068,Z2068⟩,(R u107 Z3041 107),(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4698 u112 112) u124 124),Z141,Z141⟩,⟨Z1209,(R Z5494 u112 112),Z1209,Z1209⟩,⟨(R u109 Z2316 109),(R Z7207 u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z343,Z4922,Z343,Z343⟩,⟨Z1589,(R Z5715 u93 93),Z1589,Z1589⟩,⟨Z2636,(R Z7673 u88 88),Z2636,Z2636⟩,Z3721⟩,⟨⟨(R Z774 u80 80),Z5015,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1892 45),(R Z5853 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2818,Z4011⟩,⟨⟨(R Z1089 u93 93),(R Z5274 u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6440,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3125 45),(R Z4472 u93 93)⟩⟩,⟨⟨⟨Z190,Z4744,Z190,Z190⟩,⟨(R Z1278 u26 26),Z5542,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7417 u82 82),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3547⟩,⟨⟨Z380,(R Z4941 u93 93),Z380,Z380⟩,⟨(R Z1622 u93 93),Z5755,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R Z2680 u124 124),(R Z7847 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5041,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1991,(R Z5988 u89 89),Z1991,Z1991⟩,Z2843,Z4083⟩,⟨⟨(R Z1119 u30 30),(R Z5322 u112 112),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u43 Z2213 43),Z6608,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3234 u64 64),(R Z4548 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4810 u124 124),Z247,Z247⟩,⟨(R u92 Z1447 92),(R Z5580 u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2506 113),(R Z7504 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩,⟨⟨(R Z483 u26 26),(R Z4968 u93 93),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1772,Z5772,Z1772,Z1772⟩,Z2746,Z3842⟩,⟨⟨Z959,Z5198,Z959,Z959⟩,⟨Z2049,(R Z6100 u64 64),Z2049,Z2049⟩,(R Z2890 u88 88),Z4120⟩,⟨⟨Z1158,(R Z5385 u112 112),Z1158,Z1158⟩,⟨(R u107 Z2235 107),(R Z6779 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3299,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1166,(R (R Z5409 u112 112) u124 124),Z1166,Z1166⟩,⟨(R u107 Z2240 107),(R Z6806 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u14 Z267 14),Z4839,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1477,(R Z5662 u93 93),Z1477,Z1477⟩,⟨(R u113 Z2513 113),(R Z7509 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3653⟩,⟨⟨(R u107 Z542 107),(R Z4974 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1780,Z5778,Z1780,Z1780⟩,Z2757,Z3859⟩,⟨⟨Z985,Z5210,Z985,Z985⟩,⟨Z2054,Z6144,Z2054,Z2054⟩,Z2947,Z4220⟩⟩,⟨⟨⟨Z88,(R Z4640 u124 124),Z88,Z88⟩,⟨(R Z1195 u88 88),Z5465,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6963,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3458⟩,⟨⟨Z328,Z4866,Z328,Z328⟩,⟨Z1578,(R (R Z5699 u112 112) u124 124),Z1578,Z1578⟩,⟨(R u49 Z2579 49),(R Z7611 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3686⟩,⟨⟨(R u109 Z659 109),(R Z5004 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,(R Z5809 u112 112),Z1862,Z1862⟩,Z2794,Z3882⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R Z5255 u124 124),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z2081,Z6369,Z2081,Z2081⟩,(R Z3073 u64 64),Z4332⟩⟩,⟨⟨⟨Z172,(R Z4712 u124 124),Z172,Z172⟩,⟨Z1215,(R Z5503 u124 124),Z1215,Z1215⟩,⟨(R u109 Z2327 109),(R (R (R Z7236 u74 74) u88 88) u122 122),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3521⟩,⟨⟨Z350,Z4928,Z350,Z350⟩,⟨Z1605,(R Z5731 u93 93),Z1605,Z1605⟩,⟨Z2647,Z7803,Z2647,Z2647⟩,Z3739⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5020,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u109 Z1931 109),(R (R Z5863 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2828,(R Z4031 u112 112)⟩,⟨⟨Z1096,(R Z5282 u124 124),Z1096,Z1096⟩,⟨Z2175,(R Z6470 u88 88),Z2175,Z2175⟩,Z3158,Z4492⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1381 u28 28),Z5547,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7430 u82 82) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3575⟩,⟨⟨(R Z401 u80 80),Z4952,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u94 Z1655 94),Z5760,(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u49 Z2700 49),Z3810⟩,⟨⟨(R Z905 u26 26),Z5046,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1997,Z6032,Z1997,Z1997⟩,Z2853,Z4098⟩,⟨⟨(R (R Z1144 u82 82) u88 88),(R Z5358 u112 112),(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u43 Z2221 43),(R Z6625 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3242,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1171,(R Z5426 u112 112),Z1171,Z1171⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨Z285,Z4848,Z285,Z285⟩,⟨(R Z1489 u30 30),Z5666,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2524 49),Z7546,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3660⟩,⟨⟨(R u107 Z551 107),Z4978,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1789 43),(R Z5782 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2771,Z3863⟩,⟨⟨Z990,Z5218,Z990,Z990⟩,⟨Z2058,Z6157,Z2058,Z2058⟩,Z2960,(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4674 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5469,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2307 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3488⟩,⟨⟨Z332,(R Z4889 u112 112),Z332,Z332⟩,⟨Z1582,(R Z5708 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2604 113),(R Z7626 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z5008 u93 93),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1882,(R (R Z5829 u112 112) u124 124),Z1882,Z1882⟩,Z2806,Z3886⟩,⟨⟨Z1051,(R Z5267 u93 93),Z1051,Z1051⟩,⟨Z2088,Z6380,Z2088,Z2088⟩,(R (R Z3077 u28 28) u64 64),(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z178,Z4736,Z178,Z178⟩,⟨Z1219,Z5525,Z1219,Z1219⟩,⟨(R u45 Z2332 45),(R (R Z7286 u64 64) u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3531⟩,⟨⟨Z354,(R Z4932 u112 112),Z354,Z354⟩,⟨Z1615,(R (R Z5743 u93 93) u112 112),Z1615,Z1615⟩,⟨Z2666,Z7818,Z2666,Z2666⟩,Z3760⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z5031 u112 112),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1955,(R (R Z5867 u112 112) u124 124),Z1955,Z1955⟩,Z2835,Z4066⟩,⟨⟨Z1102,(R Z5298 u112 112),Z1102,Z1102⟩,⟨(R Z2202 u122 122),(R (R Z6489 u64 64) u88 88),(R Z2202 u122 122),(R Z2202 u122 122)⟩,(R (R Z3182 u30 30) u64 64),(R Z4516 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4787,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1391 92),(R Z5554 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7466 u82 82) u122 122),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3593⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4957,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5765 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2725 113),Z3823⟩,⟨⟨Z936,(R Z5050 u112 112),Z936,Z936⟩,⟨Z2020,(R Z6056 u88 88),Z2020,Z2020⟩,Z2868,(R Z4103 u112 112)⟩,⟨⟨Z1151,Z5373,Z1151,Z1151⟩,⟨(R u107 Z2227 107),Z6644,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3255,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R Z5449 u112 112),Z1187,Z1187⟩,⟨(R u43 Z2248 43),(R (R Z6934 u82 82) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3378⟩,⟨⟨(R Z295 u78 78),(R Z4858 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u90 Z1563 90) 94),Z5670,(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u49 Z2530 49),(R (R Z7567 u88 88) u89 89),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩,⟨⟨Z567,Z4996,Z567,Z567⟩,⟨(R u107 Z1815 107),(R Z5786 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2776,Z3874⟩,⟨⟨Z996,Z5225,Z996,Z996⟩,⟨Z2063,(R (R Z6185 u74 74) u88 88),Z2063,Z2063⟩,(R u43 Z3009 43),Z4280⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4692,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1205,(R Z5483 u112 112),Z1205,Z1205⟩,⟨(R u109 Z2313 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3496⟩,⟨⟨Z336,(R Z4897 u112 112),Z336,Z336⟩,⟨Z1586,(R (R Z5712 u93 93) u112 112),Z1586,Z1586⟩,⟨(R u113 Z2617 113),(R Z7662 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩,⟨⟨Z767,Z5012,Z767,Z767⟩,⟨Z1888,(R (R Z5844 u112 112) u124 124),Z1888,Z1888⟩,Z2815,(R Z4008 u93 93)⟩,⟨⟨Z1064,Z5271,Z1064,Z1064⟩,⟨(R Z2097 u112 112),(R Z6404 u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u45 Z3119 45),(R Z4402 u112 112)⟩⟩,⟨⟨⟨Z184,Z4741,Z184,Z184⟩,⟨Z1227,(R Z5535 u93 93),Z1227,Z1227⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7411 u82 82) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3542⟩,⟨⟨Z365,Z4936,Z365,Z365⟩,⟨(R Z1619 u93 93),(R (R Z5751 u93 93) u124 124),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R Z2676 u124 124),(R Z7836 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3764⟩,⟨⟨(R u16 Z795 16),Z5036,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,Z2839,(R Z4080 u93 93)⟩,⟨⟨Z1111,(R Z5306 u112 112),Z1111,Z1111⟩,⟨(R (R Z2206 u74 74) u122 122),(R Z6520 u89 89),(R (R Z2206 u74 74) u122 122),(R (R Z2206 u74 74) u122 122)⟩,(R Z3205 u122 122),(R (R Z4536 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4801,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5577 u112 112),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u49 Z2491 49),Z7494,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3613⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4964,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1742,(R Z5769 u112 112),Z1742,Z1742⟩,Z2736,Z3829⟩,⟨⟨Z954,(R Z5055 u124 124),Z954,Z954⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,Z2880,Z4114⟩,⟨⟨Z1155,Z5378,Z1155,Z1155⟩,⟨(R u107 Z2232 107),(R Z6697 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3262,(R Z4571 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4628,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1191,(R (R Z5459 u93 93) u112 112),Z1191,Z1191⟩,⟨(R u43 Z2252 43),(R (R Z6945 u64 64) u82 82),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3452⟩,⟨⟨Z300,Z4862,Z300,Z300⟩,⟨Z1574,(R Z5682 u112 112),Z1574,Z1574⟩,⟨(R u113 Z2554 113),(R Z7575 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5000,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1833,(R Z5797 u112 112),Z1833,Z1833⟩,Z2782,Z3878⟩,⟨⟨Z1005,Z5249,Z1005,Z1005⟩,⟨Z2069,(R Z6320 u82 82),Z2069,Z2069⟩,(R u107 Z3042 107),Z4300⟩⟩,⟨⟨⟨Z158,(R (R Z4700 u112 112) u124 124),Z158,Z158⟩,⟨Z1210,(R Z5499 u112 112),Z1210,Z1210⟩,⟨(R u109 Z2317 109),(R Z7209 u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3510⟩,⟨⟨Z344,Z4923,Z344,Z344⟩,⟨Z1590,(R Z5716 u93 93),Z1590,Z1590⟩,⟨Z2637,(R Z7675 u88 88),Z2637,Z2637⟩,Z3722⟩,⟨⟨(R Z775 u80 80),(R Z5016 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1913,(R (R Z5854 u112 112) u124 124),Z1913,Z1913⟩,Z2820,Z4012⟩,⟨⟨(R Z1090 u93 93),Z5275,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3134 109),Z4474⟩⟩,⟨⟨⟨Z192,Z4745,Z192,Z192⟩,⟨(R Z1279 u26 26),Z5543,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2360 109),(R Z7419 u82 82),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3553⟩,⟨⟨Z383,Z4942,Z383,Z383⟩,⟨Z1625,(R Z5756 u112 112),Z1625,Z1625⟩,⟨Z2681,(R (R Z7848 u64 64) u122 122),Z2681,Z2681⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5042 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1992,Z5997,Z1992,Z1992⟩,Z2844,Z4084⟩,⟨⟨(R u94 Z1129 94),(R Z5329 u93 93),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u43 Z2214 43),Z6612,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3235 u64 64),(R Z4550 u93 93)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4812,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z5581 u124 124),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u113 Z2507 113),(R Z7505 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩,⟨⟨Z512,Z4969,Z512,Z512⟩,⟨Z1774,(R Z5774 u112 112),Z1774,Z1774⟩,Z2748,Z3847⟩,⟨⟨Z960,Z5199,Z960,Z960⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,(R Z2891 u88 88),Z4200⟩,⟨⟨Z1159,(R Z5392 u112 112),Z1159,Z1159⟩,⟨(R u107 Z2236 107),(R (R Z6781 u82 82) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3311 u112 112) u124 124),(R Z4577 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21568 ok21568)
