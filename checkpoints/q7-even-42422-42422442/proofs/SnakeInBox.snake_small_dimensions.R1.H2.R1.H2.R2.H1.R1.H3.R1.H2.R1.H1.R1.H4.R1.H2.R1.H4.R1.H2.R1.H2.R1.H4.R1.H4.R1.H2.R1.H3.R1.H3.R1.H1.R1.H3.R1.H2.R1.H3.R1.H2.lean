import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s13238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002776810074652622884) (lf 57349) (lf 57349)) (lf 94300641436780481776877608) (lf 7584194665) (lf 16912449594)) (node (lf 1171593) (lf 1613893) (lf 16980599019) (lf 927840490828185652)) (node (lf 125906229469349) (lf 1777815) (lf 3211577) (lf 1004392886386851854)) (node (lf 16174817449) (lf 15638257831) (lf 136349643374616) (lf 6936723444023752441864))) (node (node (node (lf 872488965) (lf 1098992669294493732) (lf 872488965) (lf 872488965)) (lf 139101174472885) (lf 9224480056519836713138) (lf 138555109113976)) (node (lf 10182981059645284720644) (lf 128107668971721) (lf 1139548160517701820) (lf 1135043457082949752)) (node (lf 31338833174565) (lf 1810643) (lf 3514795) (lf 1062972118612672548)) (node (lf 64325255864371) (lf 136905372803241) (lf 9150449835259330035736) (lf 936856483759947784))) (node (node (node (lf 11208351879) (lf 8560090984400371990570) (lf 11208351879) (lf 11208351879)) (lf 35738356146207) (lf 139104664461525) (lf 864777994169171998)) (node (lf 31337759285257) (lf 8707854109071898083468) (lf 991345) (lf 7527091336166825705524)) (node (lf 1044928033423917192) (lf 1826975) (lf 3187075) (lf 116010422566962)) (node (lf 134702859460773) (lf 16846250155) (lf 1409070) (lf 1098956382189060110))) (node (node (node (lf 11476787339) (lf 114361826246712) (lf 11476787339) (lf 11476787339)) (lf 105565935550622) (lf 2039929) (lf 9372026945722454507560)) (node (lf 999903581552459926) (lf 1990867) (lf 3293461) (lf 9372081028500401651824)) (node (lf 15906349229) (lf 7315693637) (lf 107213927727134) (lf 1044957721847988286)) (node (lf 31339772813353) (lf 9298240007367613317292) (lf 16643981358) (lf 855765297222058004)))) (node (node (node (node (lf 1106053) (lf 8560090981101837107236) (lf 1106053) (lf 1106053)) (lf 34638710399019) (lf 16175194345) (lf 116561118134336)) (node (lf 1712265) (lf 8412670172896167502018) (lf 8389566573) (lf 900819992575541302)) (node (lf 8412490009117514285188) (lf 1826967) (lf 3178813) (lf 950362884998135822)) (node (lf 92484965266054652776169490) (lf 16577781927) (lf 7084306412609045069848) (lf 936842190108573704))) (node (node (node (lf 4630683653) (lf 8560090982201348735014) (lf 4630683653) (lf 4630683653)) (lf 138551351550132) (lf 68727329169461) (lf 819749700785061918)) (node (lf 954862087049461892) (lf 8560262138234951729288) (lf 1148555360443547838) (lf 864791188308672558)) (node (lf 57728185999399) (lf 1827019) (lf 3178861) (lf 122606687027238)) (node (lf 33538930286613) (lf 9150666052579047833768) (lf 10603675678) (lf 1098992667415445512))) (node (node (node (lf 40134926082057) (lf 936852087995072554) (lf 40134926082057) (lf 40134926082057)) (lf 34638576148511) (lf 9298276040563618382004) (lf 864783491727212584)) (node (lf 119307280490633) (lf 8781650092566125297862) (lf 3187075) (lf 1144014369366425654)) (node (lf 128654404575394) (lf 1925349) (lf 13087522846) (lf 122608163455032)) (node (lf 34638441930803) (lf 68727060930637) (lf 12886310976) (lf 8781496933888400261134))) (node (node (node (lf 1155085) (lf 1071961172301299768) (lf 1155085) (lf 1155085)) (lf 1144019871287656606) (lf 8121032761) (lf 100067101294638)) (node (lf 532511) (lf 1531287650685304900) (lf 3490079) (lf 1004396184519131144)) (node (lf 25841409253391) (lf 16443580645) (lf 1116985077504344104) (lf 6936606350433440595976)) (node (lf 66524816023607) (lf 140203907735783) (lf 136351522422836) (lf 1098959680723943444)))) (node (node (node (node (lf 1597573) (lf 114360215601188) (lf 1597573) (lf 1597573)) (lf 35738222026805) (lf 16175145169) (lf 139650862661696)) (node (lf 12013707411) (lf 5302198343) (lf 139105067245805) (lf 1080963977670688822)) (node (lf 88859811120685952419553314) (lf 9076798002143725928598) (lf 3227973) (lf 1004396186398179364)) (node (lf 819754100241744018) (lf 108807751456828358694338600) (lf 819749700382408728) (lf 114358336552968))) (node (node (node (lf 11074117765) (lf 1044926379994841126) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 139104933028083) (lf 1135001674701570078)) (node (lf 10671562903) (lf 15772278987) (lf 8523849841) (lf 1116998268757737518)) (node (lf 57727112224777) (lf 2056403) (lf 3482023) (lf 1044957720237375526)) (node (lf 64325255864341) (lf 7449960491) (lf 136350046027806) (lf 936852085981806604))) (node (node (node (lf 13490135177) (lf 846774590507515954) (lf 13490135177) (lf 13490135177)) (lf 69823216705567) (lf 17114800375) (lf 9150395800859894513704)) (node (lf 118757524684936) (lf 114912858317001) (lf 3285391) (lf 9150666030031676768320)) (node (lf 11611234469) (lf 1990891) (lf 1335342) (lf 129757338239032)) (node (lf 105015642841255) (lf 139104396091621) (lf 14228488276) (lf 936838892378947604))) (node (node (node (lf 11610988677) (lf 1044949475376562236) (lf 11610988677) (lf 11610988677)) (lf 4362575929) (lf 136905708437736) (lf 131952938975278)) (node (lf 352291) (lf 8117540287063797563540) (lf 3162411) (lf 1004407179635572744)) (node (lf 34637770711055) (lf 15906676933) (lf 86871619387416) (lf 936830095480487944)) (node (lf 66524816023605) (lf 1144046262788374758) (lf 116560447045686) (lf 747687701855387684)))) (node (node (node (node (lf 1204363) (lf 8560136017098110894116) (lf 1204363) (lf 1204363)) (lf 11658900736126696767540) (lf 16846332147) (lf 136353669906516)) (node (lf 46732801155093) (lf 1646665) (lf 139104664395965) (lf 1117005968829251662)) (node (lf 1035920284480454790) (lf 16711885001) (lf 3457359) (lf 1004406082002976804)) (node (lf 1482805) (lf 136905372803301) (lf 819738698689396760) (lf 8560136001704948105224))) (node (node (node (lf 1105927) (lf 8707709970787567370278) (lf 1105927) (lf 1105927)) (lf 69823350956091) (lf 139104933028069) (lf 1144001175226794014)) (node (lf 12282224791) (lf 8117504253868195217548) (lf 1040449) (lf 1135039055815114798)) (node (lf 15637749927) (lf 16980353237) (lf 3277173) (lf 122606955462698)) (node (lf 99517816152213) (lf 15906726059) (lf 131952670539816) (lf 6936723447322287325198))) (node (node (node (lf 2885787659) (lf 1098976173398360114) (lf 2885787659) (lf 2885787659)) (lf 106115691372703) (lf 16577880247) (lf 9150449844055423057960)) (node (lf 10671579275) (lf 1080978823360118984) (lf 3244301) (lf 9372062987713613070400)) (node (lf 12684992677) (lf 7315726437) (lf 16107462768) (lf 950367286131720252)) (node (lf 1107989974220161174) (lf 9298240007368016167084) (lf 17047060606) (lf 801722101290909716))) (node (node (node (lf 10671480971) (lf 8781695117560772362300) (lf 10671480971) (lf 10671480971)) (lf 12953567420) (lf 136905574121688) (lf 819754099771097140)) (node (lf 1400995) (lf 1777875) (lf 3227955) (lf 1071979315988381704)) (node (lf 1417385) (lf 15369543845) (lf 98966247473176) (lf 7010501413119470108680)) (node (lf 35737953443865) (lf 1144045712696983758) (lf 12885426234) (lf 8560036937906308562980))))) (node (node (node (node (node (lf 155655) (lf 801730897383931940) (lf 155655) (lf 155655)) (lf 94300641436780481776877592) (lf 132507192107241) (lf 109964048269376)) (node (lf 1712271) (lf 46734412161093) (lf 17114816755) (lf 954862088592457780)) (node (lf 99517413499013) (lf 2023635) (lf 3277113) (lf 1004393985898496014)) (node (lf 1974465) (lf 16577847527) (lf 138548666662936) (lf 936839991085285384))) (node (node (node (lf 1409392645) (lf 6936741474914936373286) (lf 1409392645) (lf 1409392645)) (lf 139101174472877) (lf 2007157) (lf 139654620758136)) (node (lf 99516071190675) (lf 128107132035209) (lf 9335178535360133824700) (lf 1144050656337707128)) (node (lf 22542605918217) (lf 1810635) (lf 3178857) (lf 1071979317867429924)) (node (lf 29140480991253) (lf 136904835670185) (lf 92369580261406) (lf 1044949471886901256))) (node (node (node (lf 11208417415) (lf 9002812842170206535722) (lf 11208417415) (lf 11208417415)) (lf 69823350956079) (lf 139104664461493) (lf 1144001175226892318)) (node (lf 3825410057) (lf 1504262753983447054) (lf 991297) (lf 9150449850652492824628)) (node (lf 10994736874783047434250) (lf 942187) (lf 3416479) (lf 950363986925699122)) (node (lf 134702322458773) (lf 15772246187) (lf 12081004596) (lf 936852086116024334))) (node (node (node (lf 13624270987) (lf 1044938474622779448) (lf 13624270987) (lf 13624270987)) (lf 139650863194294) (lf 8121131113) (lf 9298275998224501112872)) (node (lf 999903581552427150) (lf 1728659) (lf 3490073) (lf 9372081032898448162936)) (node (lf 130303739076749) (lf 7315693605) (lf 92369915854888) (lf 1062972120357503038)) (node (lf 31339772813337) (lf 1957999) (lf 100067638165556) (lf 882786895388934164)))) (node (node (node (node (lf 1138821) (lf 9002812838871671652388) (lf 1138821) (lf 1138821)) (lf 33539064487979) (lf 16175194321) (lf 131954281152576)) (node (lf 1204243) (lf 8412634141899923931268) (lf 8389566525) (lf 918834391085056054)) (node (lf 8412526037914533249156) (lf 2023623) (lf 3195197) (lf 122609506304014)) (node (lf 92487031319406406334308386) (lf 15503777959) (lf 9150341748868272947224) (lf 936846588155150344))) (node (node (node (lf 10000343173) (lf 846767993437749286) (lf 10000343173) (lf 10000343173)) (lf 138551351550124) (lf 112434676557187077582389300) (lf 94568603664414)) (node (lf 954862087250813060) (lf 8560262142083443769480) (lf 1148555359906676926) (lf 105557411708974)) (node (lf 57727112241161) (lf 2056415) (lf 3195245) (lf 1004406082137194534)) (node (lf 64325524332597) (lf 9150666052578913616040) (lf 105563719991326) (lf 666609714423037964))) (node (node (node (lf 10268778631) (lf 8560136020396645777450) (lf 10268778631) (lf 10268778631)) (lf 69823216705591) (lf 9298262528114529304756) (lf 1134999473395974184)) (node (lf 84122707067016) (lf 8191291231262545068174) (lf 3195139) (lf 9150449851752004452406)) (node (lf 1053936882281627786) (lf 1990885) (lf 11275624488) (lf 116011227922488)) (node (lf 31339772796967) (lf 13429788191944845590604) (lf 13423181896) (lf 6567779561946705330196))) (node (node (node (lf 147335430619140) (lf 1098982770468175928) (lf 147335430619140) (lf 147335430619140)) (lf 1581121) (lf 136905775554793) (lf 11543199790)) (node (lf 532505) (lf 1531287650685304852) (lf 3227941) (lf 122604673761288)) (node (lf 61026049810471) (lf 15638241477) (lf 112161730093132) (lf 936825697433911304)) (node (lf 66524279136281) (lf 140203907735759) (lf 138550545711156) (lf 7231970434992514236436)))) (node (node (node (node (lf 1138823) (lf 1044925280483213348) (lf 1138823) (lf 1138823)) (lf 68723839311931) (lf 1085498367919587536) (lf 136352864600136)) (node (lf 12013723795) (lf 13893181639) (lf 139105067245757) (lf 1116992774689718326)) (node (lf 88859811120682653817520134) (lf 14564368585) (lf 3260741) (lf 950357388916310052)) (node (lf 1089971177462849698) (lf 136905372803303) (lf 94568201011224) (lf 1044909887320424456))) (node (node (node (lf 11074183301) (lf 1098969576328593446) (lf 11074183301) (lf 11074183301)) (lf 35738356244535) (lf 136905641320661) (lf 819741997224280094)) (node (lf 10268893319) (lf 1679437) (lf 1040509) (lf 1135012667535654958)) (node (lf 57728185999369) (lf 2056395) (lf 3178869) (lf 1062972118746890278)) (node (lf 64324987297813) (lf 16040960235) (lf 138549069316126) (lf 666610813934665742))) (node (node (node (lf 7379454317793297612932) (lf 855781789896474674) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 34638307647519) (lf 16712130791) (lf 7084369471799921393704)) (node (lf 118757524668552) (lf 14027448525) (lf 3318163) (lf 9298239982621621616704)) (node (lf 12684992683) (lf 1925283) (lf 12215148598) (lf 130856849883192)) (node (lf 105015642742935) (lf 139104127590573) (lf 16107536496) (lf 9002749779680795328532))) (node (node (node (lf 13758734477) (lf 1062963873886076988) (lf 13758734477) (lf 13758734477)) (lf 532541) (lf 136905708437720) (lf 136350985551918)) (node (lf 417827) (lf 9003002018649834406036) (lf 3244331) (lf 116012436488200)) (node (lf 61027123585063) (lf 15906676901) (lf 92369177608216) (lf 6125057697579801018376)) (node (lf 31339638497305) (lf 1080995317913796814) (lf 131953610063926) (lf 6936723459416915230756)))) (node (node (node (node (lf 1597587) (lf 8781496945983028166692) (lf 1597587) (lf 1597587)) (lf 11658900736126696767540) (lf 16443662515) (lf 136355548954736)) (node (lf 10182836929063844724740) (lf 1477237857281687620) (lf 1139548161054703836) (lf 1135020367338766414)) (node (lf 8486322021408760414342) (lf 14564270233) (lf 3391829) (lf 950363985986175012)) (node (lf 33538930286643) (lf 136904835899593) (lf 7084360455804573614104) (lf 8707709954294892953608))) (node (node (node (lf 2617368583) (lf 8781496947082539794470) (lf 2617368583) (lf 2617368583)) (lf 35738356211759) (lf 139104933028053) (lf 819741997492781086)) (node (lf 6715326495144419672198) (lf 8707800064226900869260) (lf 1024121) (lf 1144046255204073518)) (node (lf 128104447402121) (lf 16980353229) (lf 3309941) (lf 1004407181917274154)) (node (lf 134702322573477) (lf 16846282987) (lf 136350717116456) (lf 6936741461720796839950))) (node (node (node (lf 2885804043) (lf 8781505960878864318514) (lf 2885804043) (lf 2885804043)) (lf 140200686117047) (lf 17114783975) (lf 9298023796645367906344)) (node (lf 86871821664394) (lf 696403) (lf 3293453) (lf 9372081002112122585152)) (node (lf 11611185293) (lf 7852597349) (lf 16644595832) (lf 1062965523153518652)) (node (lf 1107986125593821334) (lf 8855504637150434525356) (lf 12080021550) (lf 7010564470111323176980))) (node (node (node (lf 13892837519) (lf 8781713131959281877052) (lf 13892837519) (lf 13892837519)) (lf 565315) (lf 2056315) (lf 98967589699636)) (node (lf 1466531) (lf 1827033) (lf 3506485) (lf 950362884863918092)) (node (lf 1581229) (lf 7047274535) (lf 100065759117336) (lf 936838891573641224)) (node (lf 66524816023593) (lf 1974385) (lf 14227767354) (lf 6567806592340562624548))))) (node (node (node (node (node (lf 155659) (lf 7010564478907416199204) (lf 155659) (lf 155659)) (lf 94300641405253634983526424) (lf 16175194349) (lf 112163071557696)) (node (lf 1155209) (lf 97926681079912863791333380) (lf 17114816747) (lf 1080962878159061044)) (node (lf 6641602578041397330052) (lf 1827015) (lf 3309881) (lf 1004396184921784334)) (node (lf 131954281644200) (lf 16040911047) (lf 6641584554839210524696) (lf 8560036922513145774088))) (node (node (node (lf 2483134469) (lf 801731996895559718) (lf 2483134469) (lf 2483134469)) (lf 139100905971885) (lf 68727597867061) (lf 139654889193596)) (node (lf 810731505810817156) (lf 7969930299079227113608) (lf 1139544861982818492) (lf 819754091852234798)) (node (lf 57727112241189) (lf 2056413) (lf 3211625) (lf 1098994318561935396)) (node (lf 64324987412517) (lf 9150666052579048063144) (lf 11544018974) (lf 1062963870396416008))) (node (node (node (lf 13356032135) (lf 846770192461004842) (lf 13356032135) (lf 13356032135)) (lf 69823350956063) (lf 139104664330421) (lf 9371810767442782191646)) (node (lf 10330428896601853558792) (lf 131405532717255) (lf 925761) (lf 9150503893848021368884)) (node (lf 10994736881380117200906) (lf 942147) (lf 13087473688) (lf 1004407182454145074)) (node (lf 846776247694688404) (lf 9224444023324234301610) (lf 12215222326) (lf 8560136005003482988558))) (node (node (node (lf 13624500363) (lf 1062952873400696888) (lf 13624500363) (lf 13624500363)) (lf 1144019871287656606) (lf 8121131065) (lf 9372080988917983051816)) (node (lf 8191210140077751713934) (lf 1744981) (lf 3440927) (lf 1004380791356112904)) (node (lf 8707709974640019669132) (lf 7852564549) (lf 864783498371137576) (lf 1071984269629177960)) (node (lf 66524279136309) (lf 69826438094895) (lf 105565196386356) (lf 114359141859348)))) (node (node (node (node (lf 1204357) (lf 846766893926121508) (lf 1204357) (lf 1204357)) (lf 34638576115755) (lf 16175177961) (lf 136352327729216)) (node (lf 3422724115) (lf 8412670170696942895236) (lf 8389500989) (lf 927841590339813430)) (node (lf 8412526040113556504708) (lf 1630359) (lf 3244349) (lf 1044957718626762766)) (node (lf 92487031301390908245950482) (lf 1908841) (lf 94568200912920) (lf 846751500763332616))) (node (node (node (lf 11074084997) (lf 855775192826708006) (lf 11074084997) (lf 11074084997)) (lf 138551150149804) (lf 112434528969722038816768052) (lf 1080958479173025822)) (node (lf 3691192343) (lf 8560262142083443753096) (lf 1148553160883421374) (lf 139646432919598)) (node (lf 31338833158153) (lf 1826971) (lf 3244397) (lf 1004407181648838694)) (node (lf 31339638464533) (lf 1925227) (lf 116558836432926) (lf 6936642381429482881036))) (node (node (node (lf 10268778629) (lf 8707709972986590625834) (lf 10268778629) (lf 10268778629)) (lf 34638576082975) (lf 9298276040562678857908) (lf 1144006672784932904)) (node (lf 118757524684948) (lf 8781650092566125297806) (lf 3219847) (lf 9371810780636921724982)) (node (lf 1053936882281627786) (lf 1925351) (lf 1409187) (lf 122608297689144)) (node (lf 34638441930791) (lf 139104396091627) (lf 13691617356) (lf 738671706507608084))) (node (node (node (lf 1207006482449645572) (lf 134154378182712) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 35738356260921) (lf 136905641238745) (lf 112161729380398)) (node (lf 303139) (lf 134704470204565) (lf 3162407) (lf 950362884595482632)) (node (lf 34637770743823) (lf 15638241445) (lf 131952939393136) (lf 6936615357632695353352)) (node (lf 35737953542185) (lf 140203773485263) (lf 139650057355316) (lf 8707709960891962720276)))) (node (node (node (node (lf 1204359) (lf 1098968476816965668) (lf 1204359) (lf 1204359)) (lf 68723570860085) (lf 7852679219) (lf 131955086458956)) (node (lf 7748434236364146507923) (lf 15503843527) (lf 139104664527069) (lf 131952938975290)) (node (lf 819747502366670982) (lf 16711885013) (lf 3408201) (lf 116009483042852)) (node (lf 8929043885775664726162) (lf 136904835915977) (lf 1080958478770372632) (lf 7231970428395444469768))) (node (node (node (lf 13221666949) (lf 936852087726637094) (lf 13221666949) (lf 13221666949)) (lf 35738356244527) (lf 136905641320629) (lf 86865311285278)) (node (lf 12282175639) (lf 59928551661581) (lf 1040505) (lf 1144019866924613678)) (node (lf 11342766245) (lf 2056347) (lf 3195253) (lf 1071979318001647654)) (node (lf 93091568025198314593337364) (lf 16846266603) (lf 11544100904) (lf 738668407972724750))) (node (node (node (lf 1138699) (lf 114361155125298) (lf 1138699) (lf 1138699)) (lf 69823216672799) (lf 16712130743) (lf 9150404808059149271080)) (node (lf 3959676955) (lf 14027448521) (lf 3178765) (lf 9372026958916594040896)) (node (lf 11611234445) (lf 8929278100447367282850) (lf 12886237248) (lf 134154579509304)) (node (lf 855784546461073558) (lf 139104127393965) (lf 16644407416) (lf 747678905762365460))) (node (node (node (lf 1171471) (lf 1071971073140834364) (lf 1171471) (lf 1171471)) (lf 532537) (lf 1121531563521933528) (lf 138550008840238)) (node (lf 1351843) (lf 9002984002601856041108) (lf 3162419) (lf 1044957718224109576)) (node (lf 61026049777679) (lf 16443547845) (lf 11543969816) (lf 738665109437841416)) (node (lf 66524279119913) (lf 1144046262788374734) (lf 136351656640566) (lf 7010510435711887654948)))) (node (node (node (node (lf 7158066364012550996100) (lf 8781505953182282924068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1423205656265465908) (lf 16577880243) (lf 138554572243056)) (node (lf 83418980840614172431630340) (lf 128107132035271) (lf 1139548161054703804) (lf 1117024660526923888)) (node (lf 1035927981061849222) (lf 16711884953) (lf 3490133) (lf 1004407181514620964)) (node (lf 31339638579237) (lf 136904835899561) (lf 9150395792063801491480) (lf 8781496930589865377800))) (node (node (node (lf 11208302727) (lf 1044949473900167206) (lf 11208302727) (lf 11208302727)) (lf 35738356211743) (lf 139104933028021) (lf 7084369466302363254814)) (node (lf 1253401) (lf 8707854109071898132620) (lf 1024113) (lf 1135043453861691438)) (node (lf 15637749925) (lf 1827023) (lf 3252619) (lf 1044957720505810986)) (node (lf 134702322573461) (lf 16040943819) (lf 138549740404776) (lf 801718802756026382))) (node (node (node (lf 11476770955) (lf 9003056040948131495986) (lf 11476770955) (lf 11476770955)) (lf 140200686117023) (lf 17114783927) (lf 9371810772940340330536)) (node (lf 10551816850382935736334) (lf 1745107) (lf 3178773) (lf 9298276037806919712880)) (node (lf 15906218149) (lf 7047258181) (lf 17047249022) (lf 1062972120223285308)) (node (lf 1107989974220062870) (lf 9298240007368015970476) (lf 12885426222) (lf 936846588960456724))) (node (node (node (lf 927828394254614662) (lf 8707908142365311565886) (lf 927828394254614662) (lf 927828394254614662)) (lf 1614019) (lf 17114833147) (lf 900818893063913524)) (node (lf 1351717) (lf 1777863) (lf 3424567) (lf 950363984375562252)) (node (lf 1974445) (lf 16040927463) (lf 105563317338136) (lf 8560027915313891016712)) (node (lf 66524816023577) (lf 7584211053) (lf 16107044922) (lf 765702100364902436))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 936846590034198564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638710399027) (lf 132507192074449) (lf 113262583201856)) (node (lf 1712269) (lf 97926681115943859833552900) (lf 2072701) (lf 1116991675178090548)) (node (lf 8412526040113757855906) (lf 2023647) (lf 3506491) (lf 122605076414478)) (node (lf 32439284441139) (lf 16040911015) (lf 6715371531134182948888) (lf 6936741458422261956616))) (node (node (node (lf 4630618117) (lf 7010564480006927826982) (lf 4630618117) (lf 4630618117)) (lf 105565801316524) (lf 66528305913909) (lf 810742501530304542)) (node (lf 954862087250813074) (lf 8560226109437932765320) (lf 1148555360443678942) (lf 100059450884142)) (node (lf 31338833174537) (lf 1810587) (lf 3260777) (lf 1004396186532397094)) (node (lf 64324987412501) (lf 8855486620552901755048) (lf 100066161770526) (lf 1071971069651173384))) (node (node (node (lf 1122313) (lf 1098971775351849002) (lf 1122313) (lf 1122313)) (lf 34638576148527) (lf 9298276040563618513076) (lf 918828893258481704)) (node (lf 84122774184073) (lf 131405532684431) (lf 3162371) (lf 864791188308705334)) (node (lf 94569476931722) (lf 1892581) (lf 10940039198) (lf 1098994319501459506)) (node (lf 1499191) (lf 1941613) (lf 1409082) (lf 8707709957593427836942))) (node (node (node (lf 7453250302387237781643) (lf 1071960072789655608) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 139650863194270) (lf 66528306077753) (lf 98967589650478)) (node (lf 253977) (lf 64327135043605) (lf 3473695) (lf 1004392885984198664)) (node (lf 34637770743847) (lf 15906709733) (lf 1080956280485314600) (lf 1099008066416705644)) (node (lf 35737953558553) (lf 140203907735787) (lf 131953475846196) (lf 1062930883168108564)))) (node (node (node (node (lf 1335429) (lf 855774093315080228) (lf 1335429) (lf 1335429)) (lf 94905178124558541550665754) (lf 16175177937) (lf 138551351017536)) (node (lf 10403094675) (lf 8412670172895966150788) (lf 68727329366077) (lf 954863188104085558)) (node (lf 30239724216359) (lf 2023575) (lf 3178821) (lf 1004393987374891044)) (node (lf 133602945179827) (lf 108807751488355205487820840) (lf 810742501127651352) (lf 855758700152291336))) (node (node (node (lf 13221568645) (lf 114360349818918) (lf 13221568645) (lf 13221568645)) (lf 1135012671898681516) (lf 112434676557187076642734132) (lf 1116987276192055326)) (node (lf 3691241495) (lf 13893214411) (lf 9408965512754617893054) (lf 1080969471201902638)) (node (lf 57728185999397) (lf 1728715) (lf 3309933) (lf 122609506500646)) (node (lf 64325255864357) (lf 7315742763) (lf 131951999451166) (lf 846753699786588172))) (node (node (node (lf 11342651529) (lf 8781496949281563050026) (lf 11342651529) (lf 11342651529)) (lf 69823216705583) (lf 16712130803) (lf 7084360464600666636328)) (node (lf 972861642219094152) (lf 8781650092566125265038) (lf 3252619) (lf 1144019866924613690)) (node (lf 128654337392778) (lf 1990887) (lf 1597612) (lf 127558314950712)) (node (lf 93696104730989123407757334) (lf 139104127639725) (lf 13825835086) (lf 7010501419716539875348))) (node (node (node (lf 1207006482449645572) (lf 936856487249608764) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 4362575929) (lf 1121531563521933528) (lf 116559775957038)) (node (lf 319523) (lf 9003002018649834406084) (lf 3211559) (lf 1004406080123928584)) (node (lf 61026049810447) (lf 16443613413) (lf 131954482970736) (lf 936826796945555464)) (node (lf 35737953542169) (lf 140203773452495) (lf 105565330604086) (lf 1098992668220751892)))) (node (node (node (node (lf 1597575) (lf 936852087592419364) (lf 1597575) (lf 1597575)) (lf 1423172670715281460) (lf 16577896691) (lf 136353267253326)) (node (lf 1220629) (lf 8486430125394151096454) (lf 139104664527037) (lf 1117004869317623884)) (node (lf 1035927981128999074) (lf 14564368537) (lf 3408207) (lf 122606552809508)) (node (lf 1089970077883973778) (lf 136904835915945) (lf 810731499300438040) (lf 936852085713371144))) (node (node (node (lf 13221798021) (lf 8560136018197622521894) (lf 13221798021) (lf 13221798021)) (lf 35738356244511) (lf 139104664576181) (lf 864777994169073694)) (node (lf 10671546515) (lf 130305886822541) (lf 1040497) (lf 1117024657037197358)) (node (lf 11342766217) (lf 9224371956932425629850) (lf 3228021) (lf 1099000915765919782)) (node (lf 103915996995749) (lf 15906726091) (lf 105564391079976) (lf 6936714440123032567822))) (node (node (node (lf 1006739467) (lf 1044932977064607794) (lf 1006739467) (lf 1006739467)) (lf 69823216607263) (lf 17114783987) (lf 8855301938875533361192)) (node (lf 10671579283) (lf 16174948559) (lf 3195149) (lf 9298276011418640646208)) (node (lf 15906218155) (lf 1876069) (lf 13087801408) (lf 1004407183125233724)) (node (lf 1107989974220161190) (lf 9298240007368016167116) (lf 16912842876) (lf 765693304271880212))) (node (node (node (lf 43433863667727) (lf 8707908141265799938108) (lf 43433863667727) (lf 43433863667727)) (lf 12953575613) (lf 136905708339416) (lf 139649520484398)) (node (lf 1368227) (lf 974919) (lf 3195187) (lf 1062972116733624328)) (node (lf 12953428137) (lf 16443547813) (lf 10200924184) (lf 6936714436824497684488)) (node (lf 66524279119897) (lf 1144046262788341966) (lf 138550679928886) (lf 936839992964333604)))) (node (node (node (node (lf 1089541) (lf 1044949473765949476) (lf 1089541) (lf 1089541)) (lf 106115557138605) (lf 16846315699) (lf 139654083887216)) (node (lf 10182981059645083369476) (lf 128107132035269) (lf 1139548161054572732) (lf 1135039059036438640)) (node (lf 1384489) (lf 1827037) (lf 3318163) (lf 1044957720103157796)) (node (lf 31339638579221) (lf 136905372803273) (lf 7084369463003828371480) (lf 936853185225015304))) (node (node (node (lf 13355786375) (lf 801734195918815274) (lf 13355786375) (lf 13355786375)) (lf 69823350956087) (lf 136905641074869) (lf 9371765731446508404766)) (node (lf 3825410069) (lf 8707854107422429315212) (lf 1024065) (lf 1144052852273938478)) (node (lf 128104447385737) (lf 2089183) (lf 3449251) (lf 1071979318270083114)) (node (lf 103915996881045) (lf 16040943787) (lf 139649252048936) (lf 846754799298215950))) (node (node (node (lf 10403045515) (lf 882808885621522488) (lf 10403045515) (lf 10403045515)) (lf 140200551833759) (lf 16577781943) (lf 9298239969427482083368)) (node (lf 999886538786652302) (lf 1728707) (lf 3195157) (lf 9372063014101892137072)) (node (lf 12684992653) (lf 7852630117) (lf 94568940027934) (lf 1099000917242314812)) (node (lf 35737953558581) (lf 9298226494919463764140) (lf 16107044910) (lf 9002812830075578630164))) (node (node (lf 1171597) (lf 1630403) (lf 16980599027) (lf 918833291573428276)) (node (lf 10773348927598900822020) (lf 2023641) (lf 3178809) (lf 1004407179904008204)) (node (lf 1581225) (lf 15638257863) (lf 131951596797976) (lf 747672308692598792)) (node (lf 66524279021593) (lf 7584211049) (lf 16643981370) (lf 6936741473815424745508))))))
set_option maxRecDepth 524288 in
private def p13238 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x133427684df02260004001809c813f053409e87a306f61e44233835b023e03bc0348771005205dc1fd838f0a46149426484cd09da137c0898003013d05de034877100520a040a6813d0f460dec045879108ce0d6c08f80ef02ee1324276811101e614042668535035610ba079c0f30f2106ae045879108ce04043c5842300d21bcc24381ab0f4a123c3cb81b70d0e1a0c18a82f483570dcc1ec83b307720ea20bbc27b06b6143c2918533050e0e3c21782b30792121c0df414d80d21dc4045879111261e8413d836500520b9c0a687a308ce0dec0948177085e121c0d584ed0992143c2918287071e0acc1fd83c9037f0f743d241ab8f2204a41bd80ef0ee2044c00181ab07f60e3c29284cd09be027605f809c83571dc43c8818504d6080405f8505013a134c270417782520dec29a84cd0a021494100838f04d60fec0c2414d8116224c3d0836502021e2c07a836d0212041c00580310ed605dc081814d03561e24243805907c20acc28841038ed6040c3d041ab8116224c3d080690ee20b9c1b681010f1603d4083810900621dac0bb800b06ca03bc0a6878900b2144415983db069a0eb41d983a50f4e11840b5842f028614cc0cdc54109e105361dc814c83171e5c1b2879104e2122c232842f0a6e133c286821c82ef1dac3d0840d02071e9406782b50b99040607780690ee2022c3c8808d082a072c0c684f5099214cc08088930f420d941738465085904063c881cb01de10540348771011a063427a84c909fe047c09e87a308ce03ce05f820480d3022c07a803300d21e941b98109021a04f40cc81bf0372070c3d187970f161ea41ad848b02ed01a6019808b0f2203d4034876b020606640df81b903861e5c3c587a9091e03cc20a835f02ee04241a3834906da1e8c233842b0a66132427684f503361e0c0d4818b041604043c441a9838e045a0cdc0f30252072c0cd4177882a03cc0d48790820701a43b5803301161e4407a810d020a0d2c1bb81350f521e0c081878902ee06843c5809110fe02a405280b5062e03420bbc07f0ede05a42ed4103811603d444080690ed6040602e814a80d30f1c019808b01ea01a4080810d020a22341a5836d06f20ddc09a87a1019e0ad437e87a90f221e8c23386c50f061e2c0e581770d81040608187890066022c3c88199037e06e40e187970f161ea424780f3082a0d7c08088930353047c09a813d0f061e8c0e58467085614cc26484ed09ea066e0898003031904063d4878b00d20f1c045879101ea1e8406782b50202042409a813d0f061e8c0e584670d161a5c0bbc45503b60c0423a410181161e4407a834706920db408087a30c8e04a43c181190026052a081c059020607a40df8796820701a41e3803301161e4407a810d06960de41bb87a10f520ad406786ff0cfd033e16083230575022e07a815d02b2056c0a887a50f2e1dac3c483af00b2040c29487a106f2147c085811f026a04f40bb87830f221e8c1bd80cf0ee2022c054835904fa0b9417687a9091e06ac233842f0a6a14dc26684cf0a4a14b41c883cb05320acc145408b81e2022c048878b0416072c0a284f30a7a066c27c8188819f1e8c1ac879104fa1dac3cb8097004606a410982b305160a3c18982ab061a033c05f8578842701641d780f100de135426d84c909a613c429781450796084c2f2451f8a521e841bc815d0f4a05643cb815b0ed605443c4810300b20ebc0cc81e90ee2225c3c581bb0f520d7c3d4848f0f221dc40118059075e1bcc44c83cb00de14bc28f84da913309f4159828b051e0c4c179833902f609bc3074897804609f402c80f1041602340a284f10992135426e806f013e0acc172828e83d306641d780f10372070c3c8878b0f52082c1af848f082a051427884f30992133c284853309f2086421581e9031514a60ad876b02a21e2402c815d0f4a0ebc07881590f2e0d8415a80270a5214443c5820b028a13c426484d500dd1446013827b037206ec3b887a905ce01bc14384d989b214f4288452982b61dac013815d0f4a0ad41b0827b02b21e5c0a88789020601641d780f101ea05e4085834b06ee1ea424783cb0a5214b426484cf09e214440a2828704160b9c3c586fd0ee1040e02c83af01e203d4006801f006e040c01987a10ee209ec1b082b500de135426c84c9099e13c42888145050e082c173878b11221ea244ac0330ee200c43b5801f001609ec07a834906ae0dcc1bb87a50f520ad417382870a22133c26c814b0f120164037489381ea00dc1bc81088cdb016c3b7805900fe1daa2b5c66d0ad605ac0ba87890ede01840a344eb8a7a13aa448c41b032d223644687710f22223e0cf81b10f161ea41bb841b032e0034086488d806604341a583770f221ea437fc1a10f161bf604881968cdf1dbc3d38061077e052a2c6c191032600341a5810c87bb0f741a483e084e31e5c138879080c7118c20084890db9017e17d82f900be018c19b43ab8b1a199c04c866e87531e240b587a685fb0eac1a383a8855b1bf437f831082270dec08942a7855a0bf4153488b877a0eec19b40cf8636033a444c31b01a1221e2a1851a85a30cf414982af05a20b2a1fbc3bf029d0fd61fb834d07e9034e18e80d08197034c18080ca910b05fc084800b0295220e1e783d306a902fe3b880bf0f2122061a983490066043243fc0910329) (ReplayFast.packedGroup 6 0x5c203dc34107d601ec253830b040d075e18a81d684e311dc1bf831084db1144239422f8a4214720ebc2dd03ad087619d849a84070cfc22884a883af10ec10141cf821e073a0eac1d5061e075a106c45d009b0cfc106404b80a2222200ec04d0096007210dc31b0199085e22b845b06a9084e2988518841b11f4254420987020e9a103c2d7059d08161cc8355079a120424d420386720bca100c53f09f907a6229844f06a9073619f825d09520cd407041cb890a120c1aa41c985ba0bca0e0c2d3055e0ae20dfc2dd05dd06f6048819083370e640cd406f86fa0d9c037419788a20cfc218843908fa129c1f383e906a9036618e819680f3036403c80de836f0c641cf8476836b061c0da41ab8a36150c28a41a986fa129a0cdc451067e0e4c1aa848507ce129a0cbc0b501990636218843906a9062e29084e88313114421f8177862a11ca0b9c38b07120c420b8c45d095101a607b838b00d105361a9834d007a04620a5c52109c5044e1b383a482230c6418840ef81f603ba086c375088d040e20483a482030e0409c802881e70df41f840ef812206f444840bf81f6074408b409d824a1e0a04dc091011b03ec0cb408b86d20e9a037c403074d01a6022811a80bb11c417f847880b70ccc15e4055893a0c94252403b84fa0a3a01cc37d074d00a60208118803f045408b8013069a053a003c0f5006e0de40854003876a0edc19b400181ea022c3c880690ee200040cc888e800301a43b8808b0f2203d4000813511261e8401d80ef019e1e24001879f000e04240048119022a0e040e381d10f461e2c1ae808d003e082c3cb81c10f520b9c2338415013a063200fc08b0002033c3c4813500061e7c07a80070212002408c83870f4e0ec408a81d10f1600c43b58059038e03bc034877100ba13e426784f30289000e00080ef026a00ec02a8002800f01a43b883770f52022c000813511260db4153809b0f221e8c2338357068e033c3c480ef00761e84014827b01ea045c08c803900821dbc02d80bf003e1e7c0e8878b011a1054003842d00de131a05fc1c700d21dc41bb87a90116000409a889306da0a9c04d87910f46119c1ab80ef0076000c3cf81d1017d033e09a80f5019d03be09a808b01ea03c43c480cf819e04241a48148819f00240058119069a052a02ac1350076022c07a801f0f1205240a383490016042200fc209041a007a01dc08b11261e8407a8107112a041200fc78b036e1e5a001c0690ee2022c000813511261e8400187a905ce0d943c880f5003e00c4084836d06e61e8c3d28467007601543cb81b7017f1e2c20a805d013b10b427a806f8a8214ca02ac77105ce0d943c8826d091e10bc29a84cd0a0202fc101403b868e000409a80f50351007e0458001026a224c07a801f038e040c1b981090012045200fc0690ee2022c000813511261e8400187a905ce0d943c8801f036e1e5c136810306e6122c10d850d099e14dc217846108ce1e8c1c0840d0749007e3b887a905ce00a43c5808d00ba13d426484dd0139000e000813500d21dc4045879101ea0ddc08381bb03821e2c3cb808d040e0724136818909ea13242848216800301a43b8808b0f2203d43c180ef00021ea41bb801f0f3e073400187970382041c086811f027a002c00687a306f6015401d811109de133427b805d11221e2a02ec08d031100ee0b3803b0f110156448878b041a0402001c08b0f06007c001878901ea1e7c2e0803b82e605c433740238336142200fc0010f521e0c07780690ee2022c3c880f30f4a05343cb80230f1200ec00f8031006e1dac3d080cf00b20d8415a867f0a2201bc3c584d5011a072c10584c909ea062201dc0010f5203cc0a687970f4a008c3c483af06ee1e0c07780690ee2022c3c880f5021a06ec3c5808d0396082c0c484f9099e13cc3368144804700043d480f306ee1e0c07780690ee2022c3c880f502ee0424086811f027a06ec3d1878b011a072c0a3805500c201743b7876b0076008c08984ef099a132c27b8007068a06320bbc7a501ea002c018803702961dac3d080cf077e0ad42b587a6829b1e941bb808b01ea07040868031006e1dac3d080cf056a19fa080c1470f1103ce00087a9011603cc3cb81c1092e09dc11740f3811603d40018789013f0ee40a4400380021ea4034808b017e032c2c781bb0f16082c2c940018f0601a43b8808b02021e2c00081c7013e000c3d1813d11261e84173818a8143066c26a4003811604043c581c7013e1e5c2458002813f03d40db858c80071e44233835b00d21dc4094837b00060e4414c809b085e14ec26984e10a721344289838f013e022c05084010f4902861fd837307b60ecc1ff87a6813f01a43b882b3013e1e8413d8029050d027e034877108021e9415b876b004602fc050409b85ca0b9c3d0800584fa00dc1bc828c8007022c3c8846706b604043c580690ee203d429284cd09ae137c285852b0a6a10bc21582e505ce0d0c3d0827d006e0de4147810d056606dc00183cb0f49000e3cb82b3056e1dac10e80230f22079c04d800500d900063c180690ee21e440a6811f027a1e8c1ad846706f6000417282e70f4209f401b8379051a0a641c8852709a2140c07940018f06053409e87a301161e44233811f02021e2c07780690ee203d404f87a1006e0de408681b704e2080427f85010992)) (q (ReplayFast.packedGroup 6 0x39c2d941bb860e0c241e581dc804705ec1e581bb02f60d5c08f83070612008c0ee82510e9a1c74105c12f025a1d8421a86f0837705ec1ab833f068209a40118251028b047c3a6871d024204bc0968448804705ec1e4815102b6057412887570e9a1cec137830705f60c1418482ad00b21d8c1d78757033206ec3a2820b0432008c0a241bb86560c7c0dd84a30c1d094619f83410486118c1f7825089170e1c08b4489867e1afc25a86bc8903047c3a9812f025a1d9421a86f888f3047c3838701025e04b438684350dc911d623a817502d61c1223ac70302de1c9a238c1750e0e048438044678e6a1d4c090872288cb010408a446388ca090e121846288cb0cfc1a082510c82095c36743c982fa05ec24384bd097e0f22127c24f04ae190212ac24504aa1aa2231c33f0682118c35682450c69118e19f8341046e08e431c444988921cb2230c461026604b438f44618dea04bc373443f887e1bba22bc03d023110b62168748889b1c6424687208893045c08a8381007a1bd2220c03d022910fe24686f6886b00f4217c381023110ae215875f09121d72216c48d0ea110ae246848b0ecd1086395848d0e65106625984b50cc50d5e0bd841906120bec2db841f01ce0d5c2be441f868216aa20cc179068203a42d14415848a08fc11c863a84970954125864084a30cfc1a086ab0c6e094435a43f784921b3a1f7c24d049e19121f0c13707a300f41e6c3870231090e19f83410486090411a864287970cfc1a0826687930cfc36a83c789661b4a1dfc3bf0682168a1dfc0e70ae50ede1c38028875b0cf41a08061008201f21d5c31d08ed014e18c831d00a501b626c806c86e3011402082ca85fb0bf43f288110346215217ec2fd0fba06b440342fd833a067c3e84103820616c2172c2e510261fe4093877c85cb0b94090812d0f090b963c9812310610a8e19c833b0075088e1b8837500a907ae16583f282db01fc04382ca8227100c089416786e60422083c377020d047611783a480a309e411185c700a2088c110820d0b8a061c2e141058bd217fc0c385f48207039c2c04051844611f41728051077e0bba028c20d04420ea4111847d05ca080c028817f0b6a1a1c34981e110a620fc08e8672803300640544051809a116c106817f022e040c0bf804d05fe083411083a904460c3c23e82e504060344066802b020a059c028840902d90146015810500a205b60b685b5025e0484414416d88d22022028c05105f9059e41288030b6a049442b840905fa0a8c42a410382fe083411083a90446013422d847d05ca080c0b3800d020605b40f583ab0fb107ae106847d05ca088411183a902da0eda081c83f08d21194420884306d2040a0b3c22102fe080c10683ad0752088c026845b08fa0b9419c849b0882059c0b6883f08d2040c420416d83d6047442941678446170208ec16702da209408e87bc83d70f1c0fb81eb0cf10f1e2c781e50b210ede1db81eb03ca165a1dbc59903ee1a921d6c49708fa0b94026820d04420ea4111845b040610140bf8113075a17521d8c3b1076e202c0d887ca876f06bc0d687de876321643ec81b310050eb61d6885d08ca215a1d6c46908c621621d1c373020d04761c3811c837f06fc1d181c88753064c20f841d05810e8e01a80a485530a2c25040d786020c3415440b781ae02dc070409581ae02521d0c33b07aa12821cfc2ff060207321cec25d05810a8603b8213842603720dac1b501550a76150829d06210e46145822f86d20e420dac22f09f502ae10a81b4814f0e4c02e400d81560034053439186ce0152109c213058500be017803a871f0df40e5437b89820dea1bfc3a308ed0dee25e86a086f30fbc1f6835486cb106422342b787a20ada1afc31d074211da146c28d06e20af208ec04102390d76228847686b711f41acc45105cd0d5e02780d086a70e741aa434586f200ea1a1c30f01a1031612f80e0815b02b40f180c485db026421482da857f0ccc15f42e988ba097c17642138426139a0c7c459031e0bca0d5c1ab05d10c5e14982ca86270a2c24f430b86de0f62164c2af05910bae226834b0891025605b8094851f11f41734285855e0b2a13dc02b005e0bc201fc03f062108161c98204840f0c74147407b80f6081a0a4c17b1109007e07c801e813f03e404f414381ee0522078c0f102850516078814481ff09ec14240ed81da03fa16dc2db05d50ba616d82e885eb02c407041a9867e06a2143c31d050d06f607d81bc805303dc014410b81f20fda07ac0f502150a2613e8288851b09f414642f385c2108204ac2e30129041e07a8106821303d4084410581ea041208dc0f70235047607b811c828f03e40a3411981ee046208bc0f7022d045607b811485e30b7417842cb867a0b2a14bc27f052d053e07c814e85df03e40a442cd867a0b32164c33d05910bb619f84ae85cf0cfc25342e5867e12aa000c0010ef5065607d8194832303ec0c8419381f6064a167c0b501a5038e1a080e281bf0d0406f40e186820382160c33f09510aee19f84ac840711f4101420d84b60832080c0f70201033e0a880ce81cb0d0407241a988b606a215bc3cd042d0ace18780cc80f30d0403c42a780a202c4444428f88a211cc23b843503350a2e240847f06a90a1e22a8476850310f402e4207867e0fac25384ab08ba09820b8c34104be) (q (ReplayFast.packedGroup 6 0x6dc0cd83c10b6a105408383e307d610cc20d82c30c5218ac20f86268587108433c86690d1a1a24347807705220b0c17e82db0a2d1086210866b0cf6043c0f0882e88430354057841f0cce1a04150867c883f061c0f08854883312f42e9438f88a20cb41c782c0829b11440a683aa882b0cfc245830506620d62205c0eb0ae90fe608b848b08b60a3a1fbc4bb0d390fbe26085d287af130c2ea436786ce100c1ec430b8766101418543418d5e130c25f84b90d6e1ae41ad86ba8413192c25f864881a704e4104404f809e034a174c0c5066a0ba20c7c47f031d0aae18c82aa80670ddc019423b909620dc0b487c481fb03f43fb812b047903f607e8131047908de1b383d6846b0d0425d84c10da508ce0c381e30326214206fc0b101bd07260e482330c7608d43194233846608ec31a413f867e04fa01fc0b3007d072611b81c887cb1aac31b82490d510f6e05a80b104c104461d383a508aa04421e8c07f01bd0f2e204814c879304b409387f2878f20d40908816823b11f408e43c387560da4051437f863a0dfa1e0c4070299073e0f081ce85430a4415042b7856e101414743ad866a03121aac045023105360cd848306b103be16780d9016a0c74228847d04da0d641438431087203bc1be835503b604ec0a6435786ce0172196c45105750b7e16f82e1065e0cc41ab42b9865a13041d640e5866a039201ac03505710b6e443809705b50efe12e805087730da42358446865b0cb426284b90dbd0eb626184b50da9036e04780da839b02c422881cc87370db407a42e385c60b7405443998836064a0e1c0d5015e092406e4033838600ca1cbc25904f10ace229844f06aa06341594395863a11ca0d3c7cd034e20521b5c33908fa126a0a7c45d029e0f04173436388a20d7a1a9c40905cd0d1635984bd0d5d03ee05a845501f509161cd8395039508e6122823880cb0f0c0324343872a11ba1a0c6d7097a1b42196c6d9096e1b42195c32b0db612f436a432b896e0f1a194c329097a0d8a194c6dd096e1b8a159c39900b9093612686c6851b117412d82ba847b1e8c40f8123107907fe0ff858903ea166a0ffc1f703fe193a0e4c23d039107f617f834283f707c40fd81fd0b09091612282b2839f02bc12981ce850b0b4c142414581d20512120c28d0571072612086a6821b0bc408681c885270a4c16a803a8613110c21b8354859b21bc15a87b08513117417341dd87d60b32018c03105ad07560ee81d508b2023201bc0370689088e1118288823b06a408e4033806603d2182c115022e010c0b9406580ca053a17dc2ff0602076a177c45d05750b5e1bb80f4859b0b5c16642b3847a08dc3644239882a08e4321427f84fe0b7c188429b81d2152212bc2ff056503ee07d80f703b5094605a825101a108e611b823880770aac152836b007506ae0d5829a84970b5418b4239846608e431f423f847e092a12ac25704a90ab619f82ac82270df408940c58172031204fc157013d01e605880d100f20072156c2df04fe0c74228831084d321943d782b510bd099e21e805484a30bfc0ed421988a20eaa0ddc0c7062106e61d887e9033a1f4a0c0c335094105260bd854e827f117405a8310826f10f4051c31d04d9019e434881d033a216a031c39706a5018607385748047018c011807f010e1c2a011c06100460cb4194830906820bec2a785a50a9a039c2ba80cd01a2028c04080670039018e030826900460cfc2e480630cee060c25b867080c701d419e8307067e0bec031813702de11d439c813f08ee1cf4234869907ca1a8a09fc381027204fc08c85b50e2200f409686e8826f1cfc0b48735026e04fc09c8723090216d209fc381026a0db40848009023104de3a9833d060e0d0417d876508ee11a434c80770c5d018e19e833f07ea060420584090b6a04dc03181690e7204a439e4137860a0f4412840638e5e0cf419f838702320fe400482ac80c3018c030827881f3043c2bd4063804609a42e4406181f20184067813700460cac18f84a100c611342da842d025a10fc0a682ee80c7018406783ad026e008c19e83410b6a19d4318869b00ee11e2030c02300c601840a340f98046027a031c3cb026e008c0c18063013e0cf419f83f506560c7c25085b508ce03e4238873308420ff434f40f98cea19c4258867680c7060c18f802306560c1c18482fb01f212840a480cd01a206e40e1813f03b611cc21585f7091206ec08787370e66018c39841bb867e10643324149863e0cac2508219077e10b4210842b024e0ddc133843e81f303e41b983b9029104de19f8341026e05fc0dd43af8dba0d8e25986de826f05fc18482fb026e03441348145083d0d5e1e28354860b0c141ab871f02421cc21abc129025e1c3a182c7290e9e049438b41678062059a156c349021109a6011834101d216920ddc1bb04d109be1c08116827f0db409f8267805a0422128c4610e2e1bac098874e849f0d341ed424389721b82105c60d096a18420a2c0e70af9046e1c0811a81e30fdc32240ed875e03c2011c357023e0c1c19f83090682008c10f826701da093c3a68159028a1c7410581dc81db0d0419f8023043e099c0cc8305060e0c2417d85dd0486054c0ac815f02c21cec38e82ad0ec601641d7802501e213cc275836301d9093e1a08243049e0cfc1a08645049a1b3a10cc3410b06) (ReplayFast.packedGroup 6 0x120c0ea424d8c1e12cc3084249875e12ec25a86e0848f130c25f866281430abc169837080d7028403540fb88760032046c259011903be07d80ee836b09ac0da41f983f20caa013c2b5004d090e1ad83e707d208ce05d818c81fb011c07e422d81760ada114c867108a05bc3df421990d6203c0d28852842b0c5421d826c8007000c1ec420f90e2205c0928834840305cc0ed41c1867607020b9c31102e60d52045c473011611da0fcc4c5097e090a0eec34f03b907de41b8401107107761a883f283930ac41e241c78c1205ec2e841c3824a1dfa055c0ab0af906fe25c84bf0c4906d60da819e833716ec261819a837706ec0f781df0b0d06ee32981e30b11041e08387d4837312cc32e41a38fc2203c0d18852836b07ec0f781ed0b15067e0fd859d03f21b0a0cdc659096a1972053c43d014d02be18e80af031a0acc1ca40c981920b8c0dd40a9802a002405440db8032036a0c5c1e908e503ce1d9840301e500660058018829b0684389414b90d61f840d9880e8293052413c87da829306740cf87ce827f053418240e3827e16ea05bc5b90b7a12c42df408d816e02e40718149011a00a209ec45100220b02086c2d507e503fe0e4820101fe091c129864081ff093431e402786c2009c07f41038396051206bc347049d03560be8050818b0cfc19e83f4817b115413140ad86da04f41d340a586da04f41d2407780ee1abc26186b680ef130426286b080eb0c641524063868a12fc26286b880930a7c3c04011802202940bd85c6802302941568483066a02b40248193002206e406b80bb00c6040c10a833308f6061c25d85b10c360354124820f0a0e062c0e1807503ba185c03b85e080c7114418e80630aa615641af8551038e152a031c31d0432120c24280630336177c2dc81c70be500461568011017a12f42bf40bd83060292024c049014b0a4415680a5052200442be85570aaa120c18e80d70c16066c1ae4011815a0ab414880110bf2085423e8229017a120c19a8145018a08cc2f7401188fa004407385a904ba08b2008c0110093096c23e822c8023035c05682ad0092120c0c9801104ba040c0f18187021a060c2ef410d848e214a081c1830be5004600881b501ce169a008c10d08a202f4241810300220c5407385af033611da086c0e70a8d040e07385ac81af12f415640ad855a02b425e85e6815b0a440c185e4815702643044049855a0a4402480a589761832024c04902f6170a024c2ad097602f419a804903c617d4062810280930b0c15685ff03ee02f4241847d066a0c942fa80e70b6209740df8423088e0dd41b480e1016e0c040868097014a02ac13d84fb01ae052c30980ad009216ec113c17900a106fe05e8335064a038405b8301037d07de05e82ad090611f400682eb05b6064c16e81f70bea041411381e310b107de21281f7057a21642f881870bf50b7615684bb0bd10b6e15684bb05870cd407380c50b610af60fb8099084e1fa2156c47d0522183c0bd85d684f306b4402422d84f205ec116429188fa0a4425f85ea854303ac2bc4291897e0a4214fc29f106d033604d80cc853705a40b7883a852311f414d826b0452120c30082a1032617dc0ef829085430eb423e80e90b650a7e09887f2853708443004291830e214213fc32f05ba0c8401b8005053e0af2122c40507660fca0fcc1f90ca108c61a3834907e1089e31084290c31088605a81da840307241f241ff87660d9a0b3c4170771058e0b1816683f707ec0ff41d5848a112a0e7c81302561fc20a4c0b903a905160a285ab01d615c205dc149017506e612e82f4827f12d40e740e5863604fa05dc2010aae130c2ad401b84be05c405c80e48023004400d80bb0312029205dc451067e09f418a82f1064a0b041ce825b0175069e0dc83b1034206940d34201840205242ab4213866a126a100c29b09721574075854501620ab20dcc3b10372067c0d1881483030c9c0c041d9872212820e7c4c10cc1072e0bd8050835710ec24f418f886e063a0cbc0b104c603820a6c2ff05cd028e14182910355014605180510bb212e40a640a380a2028a09dc13b086904de41987f1034a2092083c7f10346209206ec325078902be229839308ed028e2ec84b70ba502361a7845f011a0762030c221072d01460cb85c90306041c0cb85c9041a171408381970b9201841138051046202bc0e5845106b6028c1e1813707c617042e3854f0a9a10c42e180d506f2173c03b82a101ba084c2e584e505ee0dfc10081cf0b69089e1df85a480c3041c0cb85c9077e01820cbc107098613140cb869d08a2080c074862d04be089c1ca80eb0b29089e26286950d22130c34e826b087a0e64342818703be08441138850832f0f5c083827f0a9e15340cb427f88a20e542054107820e175a0e5c3ef0ba9041e2438107097e0dec0a683f6820f114425e84bf0b92041c13f82c3073a0974196840906fa15b42b781cb06d20e7c13642c38abe15841e5862c84ff17242288477073e060c3164107820e039c25f85c9097a060c2ca406180c2169205dc017003602ec13f41b58852026417681e30369091618a8476840f114418c824508ed07361e48780838f071c08781e1030e1054412414d83061722083c10709761752083c54f0a9a11441ca8423097e17241e181cd063a08641c7825b083208c41b18207029a)))) (q (q (ReplayFast.packedGroup 6 0x7e40178125056500e600380f3003500de003801b0062038c12482b902260ecc0bd83f507e20a5406b82d3055e0b2c0b680810382224c0244031800e101400dc007013e001c00d815d00a100be140815d0745006e113801a805b0dbc1ab401b8396006a00fc01f005e159200fc19b042e016a00dc01f003601c4011401b800e00b400d82bf05660d6c116802f898615a2016c007081e10340b5820f0c91009e0c68312803f05d400f8023868201dc031835b098a07da00fc00700360bac10485630459006e003840d081e083a003c227000d004e1c0842f008a0bf2003c031000e042c00d8051002605ec0e68031000e0554067801f025a00f422b8089068e0e24011833f057609340a7828f03a605cc00580530469008e0fc82b900aa10ec01c802f0255004e028801b0062001c07b8381027610bc13780bb0012004c0228043029e05ec08e81f908aa015411781d9010e10ec23680d3063e0c8414e803a803705f400d4021825a06e200fc031003e001a00dc031000e006c0188021000d006e00d811880430d340a1401b8026051a003c031010a059409a801b01aa0084028800707c20edc245879b02f6009c01883870232010c00b8009091621dc3ad875d01ee015401b803306ee0b5c18482b90fda0a2c13c886507da11741238469026603040b9812b0b160c6c16c402181aa006c3ad875d006202140b281350702029405683190046122c2178455008605ca00dc031010a059409a8007070e0edc2458119008a010c028804701aa0314010817b0036009e11a81f9050e09d200dc05102f602140b28031026a001c1c383b7091604640228043008e03540628021002e002407b8055006e0ddc16b82b9051609e40c783790036091c250812b06420b640728144804302b4016829904fe1c2437d8759004e015c01082b500d9011e0288031010a059409a8007070e046402180450012122c1f086ef0dda05f40168799080205ec12e8037053d00b61b68110800f00c40428165026a0354016802304b601440bd81cd053e05ec12d824f008e059409a80550066030c0998229010600e4003812a805b0354018808502ca04d40a8825b00a205ec127815b007a00b422b838904c608d4029847684c700dc14782b882b70b6c041879682a303540428165004600c2061c0cb0186218a011c0f707020db416f8135085e09bc004804500860e6c0118110827311741fc408786760762042c1cb027200c404283e101aa021c113815b0399021609c8151044e02140e6808702b706140ad82dc82a304e404384128273072c01881390702115c01881390202098c1fd811d05360542131c05104c600c409c81010812047414dc48b010e0bbc167827580360512131c0870536093e0be85de848f0a8c25040c38f32030c13a857c847711f41d04031844e00c20a8c087058503d601682d680b7091c147819a806f0aa402a4007800e111401b403980720e82018c1cb0061001618a8319000900e6192805a806300c414880d5053e00c611d80d5007201541bb803302a210f421d8031000e03d4016824f01961314131424f8c2a032c127857e83ef12dc35a41518476035401c82b9023a11f42508339067600dc0958083030a01dc0a881f704b904ae176812b0c290a4626282a48477035411d81cd8b6e13142dc4181824a0ab2039c081039901c6041816a8073072c042808701aa0a440ad807100e60b8c159827b08fa01540c084a1067200e417685b8807309ec1598085010e0474117846d06b600e401d830d07a222240a2429181aa061213dc2f70521047615c811d046b08d413d424985ea092217ec04302210bde26284bd0cb5042e1c381190026042a11dc1cd01120bc20fbc23b03ed0bd6260832884b7096c43b83fd10f108ee11d8401109a05a43e3425b87fe100443d413f851a04fa0f5c387076e122c08c825b08ba01141608333077607aa178c3c710c10bbe1be83f507e208c41de831700710b8e171879682d720d4424816b10e9073617781cd10550bbe177812307922032177c77702421e32176c873080221c2161c87507fa21ca092c2c3024a218c090881885c7205c091883485bb21c440b81310f2d06e616e84bf0371049609282c2825b04b440c877702662032096c2e3025a04bc3cc42eb8c9212e432642e783f606d40f985a085c7218c098878c85ab21e4425816f0f890496094812510190b3608b8115068e0024084412b859a21ca024c04905aa0494095877685bb199425c865a85b71e1c3ce816f0ed90b5640c8799024620da15dc24d067e0bbc15d82ff06090b0e41b87f3025e20aa0b2c16500a105d60ba883b104605bc3dc429b90ea21240b7816b0f86040441a417582ea0a6c0b587c882eb213c0ba87ba857f16dc25f85bc856f17cc26085f4856716dc25c85be84c7003430285e50156098a105c20b098612e431142b1896e1842156c5bb098616da154c43d05ad0a9625e860e853f187425f860a84d30df41c18476846b131411a424f849e09a2148c657097e197a13dc235098612fc36e4247848e196c25d86588063001c19d8055094200c415f427986760aa2126c30306620b9a0dfc1bf0499093e13180c1049d098e3f687ad056a1faa12ec60b04b3130c30d40a38c0a180c30380a3038d094e08e82b8849f1da43cd82b50f29075602e835908a2) (ReplayFast.packedGroup 6 0x179426280d50bcd00ce1ad826d04d20fb411940278396065a00dc1f10035007e19c8034800f001c0cf401b83be17d200bc1e50bdd001e0cc801f009d001600b807d044e003c01381cb000e10e424c843b011a0e6418e80750072008c1d5835d06060c1c12b806904ca001406d888b00ce0224209803300a1005e03e8227001e009c0e580070926126421d808d07320c7403a802308d6098407f8093012e031c06d804b003600fc00b401b8e3a1d140ce874c802f031c18e80390036005c19b82970466019416281c880fb089c00780270396001c249808d07320c740fe80d1075602cc08d80d10396004c13080ff00fa203c3c7882d02460aca03ec02300fa06744138121056501f603e8779024e0aca04bc1490345024e3a1874b033a1c6a046c2270396001c218843b050e115400780d9013602a42178220811702e4018401583a20052043c01102e100a618c8028810b131412c407f80fe1f4441081b1102101fe03f87ef035e1f9203fc1ad036621b203ec71b0e3a0c143fa40238046003c0e585e4804709ac003800f004612e42f640238986003c2f48039098a179c01182a080b7016c1604009801215f42f281e30bdd01460e5860b0972187a014c02900a101e611d805080eb0584028407382b20142038c15f00a101be0a9805080530f4c014404380861fec40081a10ff900a605d802880db02ec0574069817607a2031c0bb01dd018605d807880bf02ec102401d8176007202dc0bb042d015e0f081f50d95014e0dd81e103da07cc2cf404f83f606d432c404980921c543aa81a50e810126024814d0e4901260ce81af0e8d011e05a8144808b05dc1ca800c8087010c423819d1085010e0d781a5107d010622880bc8073072c01c8554807b072c0034039898a03542ac403784e6000a01ac47d035500ce1fe83ff10f900be30585e7042217f2000c0fd047a0274000402b85061f8a014c3cf110607a41a14015822e04541a780150329009e01980f50195008e18e824304d90086058804f08a20c7415384770352022a00fc11f05cd006e01580c8802f114c1384013861e0f6c160400f801e0894028400f801e001e003803a801f087c0284009801215e40ef857a8017025c0eb80aa8013079c0f785e2800f05f411540058472001407886cc800b095411f863c8007003c0408005001e0404003800b002e000c20280bb044e00a41a3834d003600140078227000e005c03f8003081e1014009800b020200840be80088007004c00b800b000a003c0808003025a09ea001c017002608d40fc8451067e00140078101000e11dc01682f9003e0d64192833502f2000a00fc007002e004c11a8005001e040402e81790615006e096801e8027005c0058005001e040411383b70026020c16e82b2802f060c00b800b000a003c080817f076e1194146801a802f060c005800f000a04040bf83b70026005c002800f02fe00a41c4838b076e1194003810100820a0423b805d0922125402f8083011a05ec03e82c901ad002e002800f0082001c1b9815d026a042416683b70052002c1a6838b0046020c01383df059201f417481be804f04d40ae83a3030a00a407b822d014e082a011c13500520d341b9815d0046060c1ec4023826a05741d182cd00520dcc084800b02c6224c020818301ae0704030807c803704b405b4017825a038a007c0d5001d002615d824d067e0d64228832506660ed400481d1005a06dc0ea818907be090401a81c4801301a408b8441022a0c141a382ab00120c5412083de801f003c1138005000e006c01381850046004c0ab815d002e08d413d8359017603dc1148207005a04bc06982d4804f093419f817b051a04fc0098117064a0cd41a380028037003c05d8227000a001c0e582b903f20acc01681850046055c0ae83cf0452006c16a812f002f005c40d401b81ee0e041d38319005d005e3db816f0ffd004e09c828e801f001c2028005070e001c11382450232006c0508007000a06140ae83e10766003c13d82370259003e0038005030a05741c38119002e0ecc1f8848b08ba03141f080f708fa0f4c44182c105c202fc009800f025a0ab200dc38707660fc4245824502f608340f582d307b9003e0f4818d0071001600d8005080a001a002c03d03960014113827b000e006c1d9837d046e01bc0ff815d048a01cc1684005800e072c113800f000a094c0c0400f82ba0612002c2270396001c0c2815d004e020402180810106001c11381cb000a06141e983d508fa006c1d9837d00de00dc1f98319008a003c14982a30355011613e801b000e089c037831906fa00141d9818d04d9009e013803d807a001c11381cb030a057410781cc804f00f405d8007044e072c0c283d302ba006c1d9837d00de0fcc1258323004e0bc42b284c50acd00f60038227039606140ae8089003600f4021c049039900f61d9837d021a01ba01dc291053d00de1d9837d00de0fcc16380748063024c0c8402f831a062a002c03b005e00c4003801b076600dc07983f507e208c41c18179010201fc1ec80d7038211dc0028140806f006c018800707660fc41c283f5005e05e401b403b80620ae40bf802e80730a2c1798882805f00c40038039005e02040e582b3030a0574024402f8062001c00d83b3005e05ec1fa83f1052a00de14280d6805f00e401b8031000e)) (q (ReplayFast.packedGroup 5 0x5c06a82ad046a0dac00680a900260124003845d0036013400081da800f089c00c81cb003a008a002c1cb008e00640e58007028a001400b803d0046069c113800f055a0004026845d0751000606a82270032003c000801501120092003c03d0032008c0d382270396003c022834b06a2011c043804107f2012c02e826d06320354003404b844e00640e58017055a009406a8089000101160e5800f0326021c023401d80960072013c00f08a2011200cc1cb003203540274025804a009a027c0850085009e172802703861dd2013c131039d006601e81cb008e00e421882430032003c0e5804700220d64013800500460514113825f0916014c0e68193020e019c07580f90aed012602780df01c2020c000404380621832020c00f0072004402d4027801e04f4023401d8046003c13080ff043206f40a5401b879a0a3a00cc005001e03ec01e4001800201cc02e8277001e01042398319000e006402280648033009c000400786960d3c1d34001801e015c0088277004601d403780730002069c021823506d600340548007022a0f34144400784ee0f6c011804900ae0cfc003804b08ba0bec100400784ee008c03b82ad026e043c0b480070102094415b400780d21ed2000c073002e01d4007805704ee008c00a803d06d60ab40428001000e0034055801b0fa9000603f80390122006400e800080af09dc15c4027801e009c04381cb008f0354028402783960514002c005001e011c01380b1063a106c0664027804e011c0078039002200f400282430041009e18e803900ae00140138061011e025202bc08d008d00160028047808e00f2028c05700a1013e1938212808f072c18e803904da0e5402e844f00ae014402f806d00ea01bc204804e807f072c101803a804b0b94097803e803701bc3eb80710f56016403987cd004a01d43f3801b00d603b200dc1690f66020c3f24017839601ec30681cb00f6006c0078047004603a404285b1010e04140de801708222152033c0670b6d01ee0e580d5010a00c6260860a803700f402380230062069c007801b01d2021426185b1010e064c20e828f080e01fa00dc03100ea011c1b581c70396183401881cb003601d4023847d043a0dac011838d057a15f4260860b00f6086c03e40478396082a018c1cb0416072c0238493035203541b48030808f0da4007836502ce0d4c11a4031844e0e9200dc023034e003c018808b008d005e00d80170c1901f630681c7084e028a034c7c1034a1ef2033c5ef021e1772032c023001e064c0d34057898a0ac2027c32301b9012e02581ed03e2077c32a404b80ae19640f28652807f04a40998772806b) (q (ReplayFast.packedGroup 3 0x24008805108fa0d643064009839600c2000c1cb000a010c00880150012000421e847d00ba00b40d48227074d002600b80050022005410a800b08fa00640818171039600342be80350012180c0e38099005500660088015039611440018394802f072c0028604802b072c0284013807200cc008c1cb007500060008266801f000403c400b8002088a003c00100a9000e0008051000600fc21e802f098a001c13085ab01ce018c2be4007800210f40018051007e007c01a802f098a17e412f85ef030e0e64003800d001600243ec400780a211f40104005806e000603981cb008e0014113801900ea072c0078011004e) (ReplayFast.packedGroup 1 0x6a81cb0076072c000800f00a1000600280390396014400080430632004c0e580430012000400881dd000600a400340098396)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13238 : (runProg 6 (evenMask 217) (s13238,get4 s13238 0) p13238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h64 h72 h78 h87 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s13238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7421,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1435,(R u64 Z2851 64),(R (R (R Z5146 u14 14) u78 78) u93 93)⟩,⟨(R u88 (R u72 Z385 72) 88),Z1731,(R u109 Z3139 109),(R Z5436 u22 22)⟩,⟨Z924,(R u107 Z2230 107),Z3582,Z6112⟩,⟨(R u88 Z1245 88),(R u113 Z2605 113),(R (R Z4918 u14 14) u78 78),Z6797⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7477 u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1558,Z2942,(R (R Z5190 u14 14) u78 78)⟩,⟨(R Z485 u14 14),Z1880,(R Z3208 u128 128),(R Z5506 u22 22)⟩,⟨Z991,(R u109 Z2314 109),Z3763,Z6336⟩,⟨Z1311,Z2672,Z5018,(R Z6863 u40 40)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7583,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1580,Z2989,(R Z5258 u93 93)⟩,⟨Z579,Z1995,(R u64 (R u48 Z3281 48) 64),Z5590⟩,⟨(R Z1039 u92 92),(R u109 (R u107 Z2421 107) 109),Z3866,(R Z6494 u92 92)⟩,⟨Z1351,(R u113 Z2725 113),(R (R (R (R Z5088 u14 14) u22 22) u78 78) u87 87),(R Z7135 u92 92)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7735 u40 40) u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1619 u87 87) u93 93),Z3052,Z5414⟩,⟨(R Z773 u80 80),(R u109 (R u107 Z2140 107) 109),Z3418,Z5871⟩,⟨(R u88 Z1136 88),(R u49 Z2528 49),(R Z4196 u22 22),Z6612⟩,⟨Z1415,Z2786,(R (R (R Z5112 u14 14) u78 78) u87 87),(R Z7249 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7439,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1468,(R u88 Z2873 88),(R (R Z5151 u14 14) u78 78)⟩,⟨(R u88 (R u72 Z398 72) 88),Z1778,(R u64 Z3169 64),(R Z5445 u22 22)⟩,⟨Z932,(R u107 Z2237 107),Z3598,Z6134⟩,⟨Z1275,(R u113 Z2616 113),Z4942,(R Z6812 u40 40)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7517,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1568 u78 78) u93 93),Z2965,(R Z5210 u22 22)⟩,⟨(R Z510 u78 78),Z1887,(R Z3260 u128 128),(R Z5522 u87 87)⟩,⟨Z998,(R u109 Z2319 109),Z3810,(R Z6364 u92 92)⟩,⟨Z1319,Z2679,(R (R (R Z5062 u14 14) u78 78) u93 93),(R Z6872 u40 40)⟩⟩,⟨⟨⟨Z161,(R Z7599 u40 40),Z161,Z161⟩,Z1584,Z2995,(R Z5330 u87 87)⟩,⟨Z606,Z2043,Z3318,(R Z5662 u93 93)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2507 113),(R (R Z4124 u14 14) u78 78),(R Z6536 u92 92)⟩,⟨Z1361,Z2748,(R (R (R Z5092 u14 14) u22 22) u78 78),Z7142⟩⟩,⟨⟨⟨Z247,(R Z7745 u92 92),Z247,Z247⟩,(R Z1623 u87 87),(R u64 Z3070 64),(R (R Z5419 u22 22) u87 87)⟩,⟨(R u48 (R u16 Z787 16) 48),(R (R Z2176 u44 44) u46 46),Z3465,Z5980⟩,⟨Z1160,(R u113 Z2550 113),Z4302,Z6722⟩,⟨Z1420,Z2818,(R (R Z5124 u14 14) u78 78),(R Z7255 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7447 u40 40) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1520,(R u88 Z2885 88),(R (R Z5156 u14 14) u78 78)⟩,⟨(R u65 Z440 65),(R u43 Z1789 43),Z3189,(R Z5450 u22 22)⟩,⟨Z958,(R u107 Z2241 107),Z3635,Z6300⟩,⟨(R Z1301 u93 93),Z2652,(R Z4954 u22 22),(R (R Z6842 u40 40) u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7526 u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1572,Z2973,(R Z5220 u22 22)⟩,⟨(R u107 Z545 107),(R u109 Z1930 109),(R u64 Z3266 64),(R Z5548 u87 87)⟩,⟨Z1005,(R u109 Z2323 109),Z3830,Z6384⟩,⟨Z1323,(R u49 Z2694 49),(R (R Z5070 u14 14) u78 78),(R Z7003 u40 40)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z7688 u92 92),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1588,(R u107 Z3031 107),Z5349⟩,⟨(R (R Z616 u80 80) u92 92),Z2076,Z3324,Z5783⟩,⟨(R u88 Z1122 88),(R u113 Z2515 113),(R (R (R Z4134 u14 14) u78 78) u87 87),(R Z6556 u92 92)⟩,⟨Z1397,Z2771,(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z7196 u40 40)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z7782 u40 40),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u64 Z1638 64),(R (R Z3100 u92 92) u128 128),(R (R Z5427 u22 22) u87 87)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2203,Z3517,Z6000⟩,⟨Z1165,(R u113 Z2554 113),(R (R Z4904 u14 14) u78 78),(R Z6758 u40 40)⟩,⟨Z1426,(R Z2835 u87 87),(R (R Z5132 u14 14) u78 78),(R Z7401 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7456,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1541 u22 22),(R u113 Z2924 113),(R (R Z5180 u14 14) u78 78)⟩,⟨Z475,Z1837,Z3203,(R Z5491 u22 22)⟩,⟨(R Z985 u87 87),(R u107 Z2276 107),Z3684,Z6316⟩,⟨Z1307,Z2665,(R Z4967 u87 87),Z6851⟩⟩,⟨⟨⟨Z88,Z7535,Z88,Z88⟩,Z1576,Z2983,(R Z5234 u87 87)⟩,⟨(R u107 Z557 107),Z1991,(R u64 (R u48 Z3274 48) 64),(R Z5582 u87 87)⟩,⟨(R u88 Z1022 88),(R u109 Z2361 109),Z3847,(R Z6412 u92 92)⟩,⟨Z1341,(R u113 Z2714 113),(R (R Z5084 u14 14) u78 78),Z7086⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7695 u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1604,(R u107 Z3041 107),Z5379⟩,⟨(R u109 Z659 109),(R Z2096 u112 112),Z3375,Z5787⟩,⟨(R u88 Z1132 88),(R u49 Z2523 49),(R (R Z4174 u14 14) u78 78),Z6574⟩,⟨(R Z1409 u92 92),Z2782,(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z7238 u92 92)⟩⟩,⟨⟨⟨(R u72 Z328 72),Z7788,(R u72 Z328 72),(R u72 Z328 72)⟩,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R Z3104 u92 92) u128 128),(R Z5431 u22 22)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2226 107),Z3557,Z6020⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u113 Z2558 113),(R (R Z4908 u14 14) u78 78),Z6785⟩,⟨Z1430,(R Z2839 u87 87),(R (R (R Z5138 u14 14) u78 78) u93 93),Z7406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7434 u92 92),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1436,Z2867,(R (R Z5148 u14 14) u78 78)⟩,⟨(R u88 (R u72 Z389 72) 88),Z1742,(R u109 Z3143 109),(R Z5437 u22 22)⟩,⟨Z926,(R u107 Z2233 107),Z3585,Z6116⟩,⟨(R u88 (R u72 Z1247 72) 88),(R u113 Z2612 113),(R (R Z4919 u14 14) u78 78),(R Z6800 u40 40)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7492,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1560,Z2946,(R (R Z5191 u14 14) u78 78)⟩,⟨Z488,Z1882,Z3209,(R Z5507 u22 22)⟩,⟨Z992,(R u109 Z2315 109),Z3793,Z6340⟩,⟨Z1315,Z2674,(R (R Z5057 u14 14) u78 78),(R Z6869 u40 40)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7586,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1581,Z2990,(R Z5267 u93 93)⟩,⟨(R u16 Z582 16),(R (R Z2021 u40 40) u47 47),(R u64 (R u48 Z3283 48) 64),Z5614⟩,⟨(R Z1065 u22 22),(R u49 Z2499 49),Z3875,Z6502⟩,⟨Z1353,(R u113 Z2726 113),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z7139 u40 40)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7736 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1620 u87 87) u93 93),(R u64 Z3063 64),Z5415⟩,⟨(R Z775 u80 80),(R u109 (R u107 Z2141 107) 109),Z3437,Z5872⟩,⟨Z1140,(R u49 Z2529 49),(R Z4258 u87 87),Z6616⟩,⟨Z1416,Z2787,(R (R Z5115 u14 14) u78 78),(R Z7250 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7442,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1471,(R u88 Z2876 88),(R (R Z5153 u14 14) u78 78)⟩,⟨Z406,Z1780,(R u64 Z3171 64),(R Z5446 u22 22)⟩,⟨Z933,(R u107 Z2238 107),Z3599,(R Z6148 u40 40)⟩,⟨Z1276,(R u113 Z2617 113),Z4949,(R Z6833 u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7522 u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1569 u78 78) u93 93),Z2968,(R (R Z5211 u22 22) u93 93)⟩,⟨(R Z511 u78 78),Z1888,(R Z3261 u128 128),(R (R Z5532 u87 87) u93 93)⟩,⟨Z999,(R u109 Z2320 109),Z3811,Z6368⟩,⟨Z1320,Z2680,(R (R Z5063 u14 14) u78 78),(R Z6907 u92 92)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z7600,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1585,Z2997,(R Z5338 u87 87)⟩,⟨(R (R Z612 u80 80) u92 92),Z2044,Z3319,Z5669⟩,⟨(R Z1091 u87 87),(R u113 Z2508 113),(R (R Z4126 u14 14) u78 78),(R Z6538 u92 92)⟩,⟨Z1362,(R Z2759 u22 22),(R (R (R Z5093 u14 14) u22 22) u78 78),Z7191⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z7746 u92 92),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,Z1625,Z3080,(R (R (R Z5420 u22 22) u87 87) u93 93)⟩,⟨(R u48 (R u16 Z796 16) 48),(R (R Z2178 u44 44) u46 46),Z3491,(R Z5992 u92 92)⟩,⟨Z1161,(R u113 Z2551 113),(R Z4338 u22 22),(R Z6725 u40 40)⟩,⟨Z1423,Z2821,(R (R Z5125 u14 14) u78 78),Z7258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7448 u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1523,(R Z2887 u128 128),(R (R Z5162 u14 14) u78 78)⟩,⟨(R u65 Z446 65),(R u107 Z1815 107),Z3191,(R Z5451 u22 22)⟩,⟨Z960,(R u107 Z2270 107),Z3637,Z6306⟩,⟨(R Z1302 u93 93),Z2659,(R (R Z4955 u22 22) u93 93),(R Z6843 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7529 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1573,Z2975,(R Z5223 u87 87)⟩,⟨(R u107 Z547 107),Z1943,(R u64 (R u48 Z3267 48) 64),(R Z5549 u87 87)⟩,⟨Z1009,(R u109 Z2325 109),Z3842,Z6388⟩,⟨Z1327,(R u113 Z2708 113),(R (R Z5071 u14 14) u78 78),(R Z7043 u92 92)⟩⟩,⟨⟨⟨Z191,(R Z7689 u92 92),Z191,Z191⟩,Z1589,(R u107 Z3033 107),Z5353⟩,⟨(R (R Z617 u80 80) u92 92),(R u72 Z2079 72),Z3326,Z5784⟩,⟨(R u88 Z1123 88),(R u113 Z2517 113),(R (R Z4142 u14 14) u78 78),(R Z6560 u92 92)⟩,⟨Z1403,Z2778,(R (R (R Z5098 u14 14) u22 22) u78 78),Z7200⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z7783 u40 40),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u64 (R u16 Z1641 16) 64),(R (R Z3101 u92 92) u128 128),(R (R Z5428 u22 22) u87 87)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2204,Z3521,(R Z6006 u40 40)⟩,⟨Z1166,(R u113 Z2555 113),(R (R Z4905 u14 14) u78 78),Z6779⟩,⟨Z1427,(R Z2836 u87 87),(R (R Z5134 u14 14) u78 78),Z7402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7458,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1542 u14 14),(R u113 Z2928 113),(R (R Z5187 u14 14) u78 78)⟩,⟨(R Z480 u14 14),(R (R Z1858 u40 40) u44 44),(R Z3205 u128 128),(R Z5492 u22 22)⟩,⟨Z986,(R u107 Z2277 107),Z3708,Z6318⟩,⟨Z1308,Z2668,Z4981,Z6852⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7536,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1577,Z2984,(R Z5247 u93 93)⟩,⟨Z559,Z1992,(R u64 (R u48 Z3276 48) 64),(R Z5583 u87 87)⟩,⟨Z1025,(R u109 Z2363 109),Z3848,Z6420⟩,⟨Z1342,(R u113 Z2718 113),(R (R Z5085 u14 14) u78 78),Z7098⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7709,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1605,(R u107 Z3042 107),Z5380⟩,⟨(R (R Z665 u78 78) u93 93),(R u45 (R u43 Z2103 43) 45),Z3378,Z5788⟩,⟨(R u88 Z1133 88),(R u49 Z2524 49),(R (R Z4180 u14 14) u78 78),Z6586⟩,⟨(R Z1410 u92 92),Z2783,(R (R (R Z5102 u14 14) u78 78) u87 87),Z7240⟩⟩,⟨⟨⟨(R u72 Z335 72),Z7791,(R u72 Z335 72),(R u72 Z335 72)⟩,(R u49 (R u1 Z1688 1) 49),Z3105,(R (R Z5432 u22 22) u93 93)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2227 107),Z3569,Z6066⟩,⟨(R u88 (R u72 Z1241 72) 88),(R u49 Z2579 49),(R (R Z4909 u14 14) u78 78),(R Z6787 u40 40)⟩,⟨Z1431,Z2840,(R (R (R Z5142 u14 14) u78 78) u93 93),Z7412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7436,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1437,(R u88 Z2870 88),(R (R Z5149 u14 14) u78 78)⟩,⟨(R u88 (R u72 Z391 72) 88),Z1754,(R u109 Z3145 109),(R Z5439 u22 22)⟩,⟨Z930,(R u107 Z2235 107),Z3586,Z6120⟩,⟨(R u88 (R Z1249 u87 87) 88),(R u113 Z2613 113),Z4939,Z6801⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7512 u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1563,Z2959,(R (R Z5192 u14 14) u78 78)⟩,⟨(R Z506 u78 78),Z1885,(R Z3210 u128 128),(R Z5509 u87 87)⟩,⟨Z993,(R u109 Z2316 109),Z3794,Z6342⟩,⟨Z1316,Z2676,(R (R (R Z5058 u14 14) u22 22) u78 78),(R Z6870 u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7588 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1582,Z2991,Z5276⟩,⟨(R Z589 u44 44),Z2034,(R u64 (R u48 Z3284 48) 64),Z5629⟩,⟨(R Z1067 u22 22),(R u49 Z2502 49),(R (R Z4052 u14 14) u78 78),Z6504⟩,⟨(R Z1354 u92 92),Z2731,(R (R (R Z5090 u14 14) u22 22) u78 78),Z7140⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7737 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1621 u93 93),(R u64 Z3065 64),Z5417⟩,⟨Z776,Z2155,Z3463,Z5960⟩,⟨Z1146,(R u49 Z2530 49),Z4274,Z6680⟩,⟨Z1417,Z2807,(R (R Z5117 u14 14) u78 78),(R (R Z7251 u40 40) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7444 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1477,(R u88 Z2879 88),(R (R Z5154 u14 14) u78 78)⟩,⟨(R u1 Z414 1),Z1781,(R u64 Z3173 64),(R Z5447 u22 22)⟩,⟨Z934,(R u107 Z2239 107),Z3601,Z6152⟩,⟨Z1278,Z2628,(R (R Z4952 u22 22) u87 87),(R Z6839 u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7523 u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1570 u78 78) u93 93),Z2970,(R Z5218 u22 22)⟩,⟨(R u43 Z522 43),Z1889,(R Z3262 u128 128),(R (R Z5541 u87 87) u93 93)⟩,⟨Z1003,(R u109 Z2321 109),Z3813,Z6372⟩,⟨Z1321,Z2681,(R (R Z5067 u14 14) u78 78),Z6908⟩⟩,⟨⟨⟨(R u72 Z178 72),Z7601,(R u72 Z178 72),(R u72 Z178 72)⟩,Z1586,Z2998,(R Z5339 u87 87)⟩,⟨(R (R Z614 u80 80) u92 92),Z2046,Z3320,Z5671⟩,⟨(R Z1093 u93 93),(R u113 Z2511 113),(R (R (R Z4130 u14 14) u22 22) u78 78),(R Z6540 u92 92)⟩,⟨Z1365,Z2762,(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z7192 u92 92)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z7757 u40 40) u92 92),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z1626,Z3092,(R (R Z5423 u22 22) u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2201,Z3498,Z5994⟩,⟨Z1162,(R u113 Z2552 113),(R Z4354 u22 22),Z6739⟩,⟨Z1424,Z2827,(R (R Z5126 u14 14) u78 78),Z7261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7451 u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1526,(R u49 Z2902 49),(R (R Z5168 u14 14) u78 78)⟩,⟨Z455,(R u107 Z1827 107),Z3201,(R (R Z5460 u22 22) u93 93)⟩,⟨(R Z983 u87 87),(R u107 Z2271 107),Z3653,(R Z6310 u92 92)⟩,⟨Z1304,Z2662,(R Z4962 u22 22),Z6849⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7533 u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1574,Z2976,(R (R Z5224 u87 87) u93 93)⟩,⟨(R u107 Z548 107),Z1962,(R u64 (R u48 Z3270 48) 64),(R Z5550 u87 87)⟩,⟨(R u88 Z1016 88),(R u109 Z2327 109),Z3843,Z6392⟩,⟨Z1330,(R u113 Z2712 113),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z7072 u92 92)⟩⟩,⟨⟨⟨Z194,(R (R Z7691 u40 40) u92 92),Z194,Z194⟩,Z1591,(R u107 Z3035 107),Z5360⟩,⟨(R u45 Z634 45),(R u72 Z2082 72),Z3372,Z5785⟩,⟨(R u88 Z1124 88),(R u113 Z2521 113),(R (R Z4150 u14 14) u78 78),(R Z6562 u92 92)⟩,⟨(R Z1407 u92 92),Z2780,(R (R (R Z5099 u14 14) u22 22) u78 78),(R Z7205 u92 92)⟩⟩,⟨⟨⟨Z300,(R Z7784 u40 40),Z300,Z300⟩,(R u64 (R u16 Z1644 16) 64),(R Z3102 u92 92),(R (R Z5429 u22 22) u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2205,Z3553,Z6012⟩,⟨Z1167,(R u113 Z2556 113),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z6783 u92 92)⟩,⟨Z1428,(R Z2837 u87 87),(R (R Z5135 u14 14) u78 78),Z7403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7465,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1545 u14 14) u22 22),(R u113 Z2934 113),(R (R Z5188 u14 14) u78 78)⟩,⟨Z483,Z1869,(R Z3206 u128 128),(R Z5503 u22 22)⟩,⟨(R Z988 u87 87),(R u107 Z2278 107),Z3713,Z6320⟩,⟨Z1309,Z2669,Z4988,Z6853⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7552 u40 40),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1578,Z2985,Z5248⟩,⟨Z565,Z1993,(R u64 (R u48 Z3278 48) 64),(R Z5584 u87 87)⟩,⟨(R u88 Z1028 88),(R u109 (R u107 Z2419 107) 109),Z3854,Z6432⟩,⟨Z1343,(R u113 Z2719 113),(R (R Z5086 u14 14) u78 78),(R Z7118 u92 92)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7725,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1608,(R u107 Z3044 107),Z5381⟩,⟨(R Z750 u47 47),(R u109 (R u107 Z2129 107) 109),Z3412,Z5869⟩,⟨(R u88 Z1134 88),(R u49 Z2525 49),(R (R Z4188 u14 14) u78 78),Z6588⟩,⟨(R Z1411 u92 92),Z2784,(R (R (R Z5105 u14 14) u78 78) u87 87),(R Z7242 u40 40)⟩⟩,⟨⟨⟨(R Z352 u87 87),Z7808,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u113 (R u65 Z1714 65) 113),(R u109 Z3134 109),(R Z5434 u22 22)⟩,⟨Z883,(R u107 Z2228 107),Z3575,Z6070⟩,⟨(R u88 (R u72 Z1243 72) 88),(R u113 Z2602 113),(R (R Z4911 u14 14) u78 78),Z6788⟩,⟨Z1432,(R u64 Z2842 64),(R (R (R Z5144 u14 14) u78 78) u93 93),(R Z7413 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7438 u40 40),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1467,Z2872,(R (R Z5150 u14 14) u78 78)⟩,⟨(R u88 (R u72 Z395 72) 88),Z1756,Z3158,(R Z5440 u22 22)⟩,⟨Z931,(R u107 Z2236 107),Z3595,(R Z6132 u92 92)⟩,⟨Z1255,(R u113 Z2614 113),Z4940,Z6809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7514,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1566 u78 78) u93 93),Z2962,(R Z5209 u22 22)⟩,⟨(R Z508 u78 78),Z1886,(R Z3258 u128 128),(R (R Z5521 u87 87) u93 93)⟩,⟨Z997,(R u109 Z2317 109),Z3797,Z6352⟩,⟨Z1317,Z2677,(R (R Z5061 u14 14) u78 78),(R Z6871 u40 40)⟩⟩,⟨⟨⟨Z141,(R Z7595 u92 92),Z141,Z141⟩,Z1583,Z2994,(R Z5319 u22 22)⟩,⟨Z593,Z2041,Z3317,(R Z5653 u93 93)⟩,⟨(R (R Z1089 u87 87) u93 93),(R u113 Z2506 113),(R (R Z4122 u14 14) u78 78),Z6526⟩,⟨Z1360,Z2734,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z7141⟩⟩,⟨⟨⟨Z244,(R Z7738 u92 92),Z244,Z244⟩,(R (R Z1622 u87 87) u93 93),Z3067,(R (R Z5418 u22 22) u87 87)⟩,⟨(R u48 (R u16 Z784 16) 48),Z2175,Z3464,Z5972⟩,⟨Z1159,(R u113 Z2549 113),Z4298,Z6696⟩,⟨Z1419,Z2815,(R (R Z5123 u14 14) u78 78),(R Z7253 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7445 u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1489,(R u88 Z2882 88),(R (R Z5155 u14 14) u78 78)⟩,⟨(R u65 Z437 65),Z1782,Z3176,(R Z5448 u22 22)⟩,⟨Z941,(R u107 Z2240 107),Z3632,Z6296⟩,⟨Z1284,Z2650,(R Z4953 u22 22),(R Z6840 u92 92)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7525 u40 40) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1571 u78 78),Z2972,(R Z5219 u22 22)⟩,⟨(R u43 Z531 43),(R u109 Z1918 109),Z3263,(R Z5547 u87 87)⟩,⟨Z1004,(R u109 Z2322 109),Z3816,(R Z6380 u40 40)⟩,⟨Z1322,(R u49 Z2688 49),(R (R Z5069 u14 14) u78 78),(R Z6992 u92 92)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z7602,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1587,(R u107 Z3028 107),Z5342⟩,⟨(R Z615 u92 92),Z2047,Z3322,(R Z5716 u93 93)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2512 113),(R (R (R Z4132 u14 14) u22 22) u78 78),(R Z6552 u92 92)⟩,⟨Z1385,Z2769,(R (R (R Z5095 u14 14) u22 22) u78 78),Z7194⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z7776 u40 40),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u16 Z1637 16),(R Z3099 u128 128),(R (R Z5425 u22 22) u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2202,Z3500,Z5996⟩,⟨Z1164,(R u113 Z2553 113),(R Z4356 u22 22),(R Z6742 u40 40)⟩,⟨Z1425,Z2830,(R (R Z5128 u14 14) u78 78),(R Z7281 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7455 u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1540 u14 14) u22 22),(R u113 Z2921 113),(R (R Z5175 u14 14) u78 78)⟩,⟨Z459,Z1833,Z3202,(R Z5485 u22 22)⟩,⟨(R Z984 u87 87),(R u107 Z2272 107),Z3682,(R Z6312 u92 92)⟩,⟨(R Z1305 u93 93),Z2663,(R Z4966 u87 87),(R Z6850 u40 40)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7534,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1575,Z2979,(R Z5225 u87 87)⟩,⟨(R u107 Z551 107),Z1988,(R u64 (R u48 Z3272 48) 64),(R Z5581 u87 87)⟩,⟨(R u88 Z1021 88),(R u109 Z2328 109),Z3845,Z6396⟩,⟨Z1338,(R u113 Z2713 113),(R (R Z5078 u14 14) u78 78),Z7073⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7692 u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1592,(R u107 Z3037 107),Z5378⟩,⟨(R u109 Z657 109),(R u72 Z2085 72),Z3373,Z5786⟩,⟨(R u88 Z1125 88),Z2522,(R (R Z4152 u14 14) u78 78),Z6572⟩,⟨(R Z1408 u92 92),Z2781,(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z7217 u92 92)⟩⟩,⟨⟨⟨Z320,Z7787,Z320,Z320⟩,(R u88 Z1653 88),(R (R Z3103 u92 92) u128 128),(R (R Z5430 u22 22) u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2222 43),Z3555,Z6016⟩,⟨(R u88 Z1238 88),(R u113 Z2557 113),(R (R (R Z4907 u14 14) u78 78) u87 87),Z6784⟩,⟨Z1429,(R Z2838 u87 87),(R (R Z5136 u14 14) u78 78),(R Z7405 u40 40)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7474 u40 40),Z35,Z35⟩,Z1556,(R u113 Z2937 113),(R (R Z5189 u14 14) u78 78)⟩,⟨(R Z484 u14 14),Z1875,(R Z3207 u128 128),(R Z5504 u22 22)⟩,⟨Z989,(R u109 Z2313 109),Z3756,Z6332⟩,⟨Z1310,Z2671,Z4992,(R Z6857 u40 40)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7578 u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1579,Z2988,Z5257⟩,⟨(R u16 Z577 16),Z1994,(R u64 (R u48 Z3280 48) 64),(R Z5586 u87 87)⟩,⟨Z1031,(R u109 (R u107 Z2420 107) 109),Z3861,Z6440⟩,⟨Z1350,(R u113 Z2720 113),(R (R Z5087 u14 14) u78 78),(R Z7128 u92 92)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7734 u92 92),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1617,(R u107 Z3045 107),Z5413⟩,⟨(R Z772 u80 80),(R u109 (R u107 Z2139 107) 109),Z3413,Z5870⟩,⟨(R u88 Z1135 88),(R u49 Z2527 49),(R Z4194 u22 22),Z6596⟩,⟨Z1414,Z2785,(R (R (R Z5111 u14 14) u78 78) u87 87),Z7246⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R u113 (R u65 Z1720 65) 113),(R u109 Z3137 109),(R Z5435 u22 22)⟩,⟨(R Z908 u22 22),(R u107 Z2229 107),Z3581,Z6072⟩,⟨(R u88 (R u72 Z1244 72) 88),(R u113 Z2604 113),(R (R Z4917 u14 14) u78 78),(R Z6796 u92 92)⟩,⟨Z1433,(R u64 Z2845 64),(R (R (R Z5145 u14 14) u78 78) u93 93),Z7414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13238 ok13238)
