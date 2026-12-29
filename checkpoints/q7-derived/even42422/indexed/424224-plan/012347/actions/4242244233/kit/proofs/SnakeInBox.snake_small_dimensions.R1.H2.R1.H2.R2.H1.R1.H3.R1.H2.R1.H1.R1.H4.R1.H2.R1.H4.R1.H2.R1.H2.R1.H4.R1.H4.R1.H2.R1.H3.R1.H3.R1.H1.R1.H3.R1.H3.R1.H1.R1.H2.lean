import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26072 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 28496930844) (lf 3589) (lf 3589)) (node (lf 61165193) (lf 65073180) (lf 61165193) (lf 61165193)) (node (lf 6020685853485730830) (lf 16247771682858) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484548789) (lf 8597928093448228) (lf 33484548789) (lf 33484548789))) (node (node (lf 52761221) (lf 7469551592681488) (lf 52761221) (lf 52761221)) (node (lf 15717386773) (lf 17068231524398) (lf 15717386773) (lf 15717386773)) (node (lf 114375) (lf 7328538151626760) (lf 114375) (lf 114375)) (node (lf 34021431997) (lf 8175717504284722) (lf 34021431997) (lf 34021431997))) (node (node (lf 10876099081) (lf 17336668045328) (lf 10876099081) (lf 10876099081)) (node (lf 8201198109) (lf 8953898743689280) (lf 8201198109) (lf 8201198109)) (node (lf 54887) (lf 8315212942824460) (lf 54887) (lf 54887)) (node (lf 205077) (lf 9023448223373416) (lf 205077) (lf 205077))) (node (node (lf 79507) (lf 8954168252889112) (lf 79507) (lf 79507)) (node (lf 60658375) (lf 16383592160268) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 6274520420209684) (lf 120427) (lf 120427)) (lf 202089))) (node (node (node (lf 83595) (lf 17068644167710) (lf 83595) (lf 83595)) (node (lf 14641550885) (lf 24200636446) (lf 14641550885) (lf 14641550885)) (node (lf 10892382737) (lf 17622163324978) (lf 10892382737) (lf 10892382737)) (node (lf 66973427) (lf 6626366559638566) (lf 66973427) (lf 66973427))) (node (node (lf 53288587) (lf 19352533008) (lf 53288587) (lf 53288587)) (node (lf 7664854567) (lf 8739492364062772) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 8315762161771528) (lf 31765017) (lf 31765017)) (node (lf 34290392767) (lf 13081949796408) (lf 34290392767) (lf 34290392767))) (node (node (lf 40709779) (lf 20426274840) (lf 40709779) (lf 40709779)) (node (lf 17062723103) (lf 17345794850900) (lf 17062723103) (lf 17062723103)) (node (lf 120483) (lf 6909074999375884) (lf 120483) (lf 120483)) (lf 199979)) (node (node (lf 8141329) (lf 27400362012) (lf 8141329) (lf 8141329)) (node (lf 31325522569) (lf 14525081352212) (lf 31325522569) (lf 31325522569)) (node (lf 12815647313021004) (lf 17612083851284) (lf 12815647313021004) (lf 12815647313021004)) (lf 203659))) (node (node (node (lf 39129733) (lf 13770118172736) (lf 39129733) (lf 39129733)) (node (lf 14910508559) (lf 27690310686) (lf 14910508559) (lf 14910508559)) (node (lf 109267) (lf 16795921606716) (lf 109267) (lf 109267)) (node (lf 17625670871272) (lf 12942094397482) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 19364385924) (lf 37771280) (lf 19364385924) (lf 19364385924)) (node (lf 16257413685) (lf 8879680366084150) (lf 16257413685) (lf 16257413685)) (node (lf 114387) (lf 8317823746088968) (lf 114387) (lf 114387)) (node (lf 17345856065) (lf 7331431348993084) (lf 17345856065) (lf 17345856065))) (node (node (lf 14592728181394) (lf 17475181238296) (lf 14592728181394) (lf 14592728181394)) (node (lf 98881) (lf 15343269451784) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 9023985631160332) (lf 64344805) (lf 64344805)) (lf 211265)) (node (node (lf 25461273) (lf 17066620905500) (lf 25461273) (lf 25461273)) (node (lf 14651005509) (lf 14525085546532) (lf 14651005509) (lf 14651005509)) (node (lf 34288293583) (lf 6274522567693348) (lf 34288293583) (lf 34288293583)) (lf 217471))) (node (node (node (lf 43851399) (lf 27691630670) (lf 43851399) (lf 43851399)) (node (lf 7664330261) (lf 17341499861036) (lf 7664330261) (lf 7664330261)) (node (lf 8600134121530516) (lf 16386966215788) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17346914925) (lf 8317828309491754) (lf 17346914925) (lf 17346914925))) (node (node (lf 27821153927) (lf 7472300371771408) (lf 27821153927) (lf 27821153927)) (node (lf 65895083) (lf 27699223616) (lf 65895083) (lf 65895083)) (node (lf 32815701) (lf 11288799365132) (lf 32815701) (lf 32815701)) (node (lf 209815) (lf 8389848737566780) (lf 209815) (lf 209815))) (node (node (lf 6564361) (lf 8738938850148376) (lf 6564361) (lf 6564361)) (node (lf 11428729413) (lf 16795907975176) (lf 11428729413) (lf 11428729413)) (node (lf 62770855) (lf 8175712672446478) (lf 62770855) (lf 62770855)) (lf 217429)) (node (node (lf 47532677) (lf 17480549957660) (lf 47532677) (lf 47532677)) (node (lf 31864494733) (lf 14525086070822) (lf 31864494733) (lf 31864494733)) (node (lf 16271074869) (lf 9019453366887460) (lf 16271074869) (lf 16271074869)) (lf 13426107645976)))) (node (node (node (node (lf 9739) (lf 83484) (lf 9739) (lf 9739)) (node (lf 31182112904) (lf 17488066179100) (lf 31182112904) (lf 31182112904)) (node (lf 32132404879) (lf 17622161227818) (lf 32132404879) (lf 32132404879)) (node (lf 8883537143515316) (lf 9020278000614436) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 52769417) (lf 8876926486720528) (lf 52769417) (lf 52769417)) (node (lf 24340417173) (lf 49198) (lf 24340417173) (lf 24340417173)) (node (lf 102039) (lf 11288262494216) (lf 102039) (lf 102039)) (node (lf 9024618900871356) (lf 9020279879662642) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 38084237) (lf 34129116176) (lf 38084237) (lf 38084237)) (node (lf 11126791401138220) (lf 52478024) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 6381115388755739682) (lf 6626912825795596) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 199973)) (node (node (lf 16005645) (lf 12528165338140) (lf 16005645) (lf 16005645)) (node (lf 14112034373) (lf 14521858541582) (lf 14112034373) (lf 14112034373)) (node (lf 62773995) (lf 9018901463585812) (lf 62773995) (lf 62773995)) (lf 199021))) (node (node (node (lf 6836920372497540) (lf 99884) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8199096845) (lf 24469072926) (lf 8199096845) (lf 8199096845)) (node (lf 13040392721) (lf 31193878584) (lf 13040392721) (lf 13040392721)) (node (lf 64868023) (lf 6697972254930982) (lf 64868023) (lf 64868023))) (node (node (lf 10339228171) (lf 17474107488272) (lf 10339228171) (lf 10339228171)) (node (lf 13081309170838) (lf 28501387316) (lf 13081309170838) (lf 13081309170838)) (node (lf 65385161) (lf 16236078460936) (lf 65385161) (lf 65385161)) (node (lf 9024755801373886) (lf 16243057784888) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 11422411283) (lf 6344065068055576) (lf 11422411283) (lf 11422411283)) (node (lf 17062190623) (lf 8953901428043860) (lf 17062190623) (lf 17062190623)) (node (lf 117349) (lf 8386818638116876) (lf 117349) (lf 117349)) (lf 202035)) (node (node (lf 25443865) (lf 34124355612) (lf 25443865) (lf 25443865)) (node (lf 8177095005538440) (lf 16246155302932) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34019330765) (lf 8386957150813204) (lf 34019330765) (lf 34019330765)) (lf 215971))) (node (node (node (lf 43326085) (lf 25812582464) (lf 43326085) (lf 43326085)) (node (lf 7395894803) (lf 8881051534403614) (lf 7395894803) (lf 7395894803)) (node (lf 109141) (lf 17622166470718) (lf 109141) (lf 109141)) (node (lf 17625670340824) (lf 16790399774762) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 27417449604) (lf 19352542224) (lf 27417449604) (lf 27417449604)) (node (lf 10985779033828404) (lf 8880230121902134) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 108235) (lf 8601222870259720) (lf 108235) (lf 108235)) (node (lf 34560406209) (lf 9020281221839932) (lf 34560406209) (lf 34560406209))) (node (node (lf 77335) (lf 24199063576) (lf 77335) (lf 77335)) (node (lf 17331157561) (lf 14522125405192) (lf 17331157561) (lf 17331157561)) (node (lf 62245573) (lf 11289067800590) (lf 62245573) (lf 62245573)) (lf 200005)) (node (node (lf 22051) (lf 14043220831260) (lf 22051) (lf 22051)) (node (lf 5984022775292528652) (lf 14526159292452) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32139496654) (lf 7330053738222628) (lf 32139496654) (lf 32139496654)) (lf 26210220048))) (node (node (node (lf 70153) (lf 99936) (lf 70153) (lf 70153)) (node (lf 7126927893) (lf 28479367212) (lf 7126927893) (lf 7126927893)) (node (lf 45639) (lf 17623919951980) (lf 45639) (lf 45639)) (node (lf 6849983639570135100) (lf 9023577340828714) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 10877042234502) (lf 8879675265810448) (lf 10877042234502) (lf 10877042234502)) (node (lf 65896107) (lf 28504533056) (lf 65896107) (lf 65896107)) (node (lf 66435797) (lf 8174063136557068) (lf 66435797) (lf 66435797)) (node (lf 201993) (lf 8601229849581628) (lf 201993) (lf 201993))) (node (node (lf 5047131659050690568) (lf 26883428376) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 28642218693) (lf 15346491738124) (lf 28642218693) (lf 28642218693)) (node (lf 119401) (lf 8386956345506830) (lf 119401) (lf 119401)) (lf 207763)) (node (node (lf 85543) (lf 27405621276) (lf 85543) (lf 85543)) (node (lf 31867640461) (lf 16246160021542) (lf 31867640461) (lf 31867640461)) (node (lf 16271059509) (lf 14315683868708) (lf 16271059509) (lf 16271059509)) (lf 51195928)))) (node (node (node (node (lf 75397) (lf 34142485532) (lf 75397) (lf 75397)) (node (lf 10488109895271434) (lf 17338547066910) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 8389164252632206) (lf 14526162962482) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8883537139837108) (lf 8319476771639332) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 11278859) (lf 19339425808) (lf 11278859) (lf 11278859)) (node (lf 32932981413) (lf 6767930561817652) (lf 32932981413) (lf 32932981413)) (node (lf 25473621) (lf 6626087655197704) (lf 25473621) (lf 25473621)) (node (lf 9024618093459644) (lf 9021516830253106) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 38083209) (lf 10878086297624) (lf 38083209) (lf 38083209)) (node (lf 66419381) (lf 14595934693452) (lf 66419381) (lf 66419381)) (node (lf 117443) (lf 13075507343372) (lf 117443) (lf 117443)) (lf 208165)) (node (node (lf 25677346447) (lf 14177439071260) (lf 25677346447) (lf 25677346447)) (node (lf 10890807817) (lf 15349713500174) (lf 10890807817) (lf 10890807817)) (node (lf 65920747) (lf 8597238751192084) (lf 65920747) (lf 65920747)) (lf 209261))) (node (node (node (lf 9703941) (lf 83502) (lf 9703941) (lf 9703941)) (node (lf 8468059687) (lf 7472302250819614) (lf 8468059687) (lf 8468059687)) (node (lf 28105874065) (lf 32807643192) (lf 28105874065) (lf 28105874065)) (node (lf 17345866297) (lf 8316453383075878) (lf 17345866297) (lf 17345866297))) (node (node (lf 10346576397) (lf 6766276462525456) (lf 10346576397) (lf 10346576397)) (node (lf 16930540702870) (lf 33333243956) (lf 16930540702870) (lf 16930540702870)) (node (lf 47691) (lf 7331286930716680) (lf 47691) (lf 47691)) (node (lf 17347443297) (lf 16793084132408) (lf 17347443297) (lf 17347443297))) (node (node (lf 4973805503337735172) (lf 8736602387921944) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25954184863) (lf 17350626701408) (lf 25954184863) (lf 25954184863)) (node (lf 27576869) (lf 8317824282959884) (lf 27576869) (lf 27576869)) (lf 198969)) (node (node (lf 7614993) (lf 27669322780) (lf 7614993) (lf 7614993)) (node (lf 20748875) (lf 17622155460628) (lf 20748875) (lf 20748875)) (node (lf 33885115596) (lf 8319474624155668) (lf 33885115596) (lf 33885115596)) (lf 212349))) (node (node (node (lf 51726981) (lf 17068653080640) (lf 51726981) (lf 51726981)) (node (lf 5516420680164066322) (lf 17475986571294) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128982939130169364) (lf 16795923703876) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66451179) (lf 7331291494119466) (lf 66451179) (lf 66451179))) (node (node (lf 10611335695) (lf 6767788291024912) (lf 10611335695) (lf 10611335695)) (node (lf 50166451) (lf 8883528656810038) (lf 50166451) (lf 50166451)) (node (lf 104091) (lf 5780426305054732) (lf 104091) (lf 104091)) (node (lf 34560667840) (lf 8387374836385852) (lf 34560667840) (lf 34560667840))) (node (node (lf 48050839) (lf 7190139271932952) (lf 48050839) (lf 48050839)) (node (lf 67470015) (lf 14525078206472) (lf 67470015) (lf 67470015)) (node (lf 60132005) (lf 6626088460504078) (lf 60132005) (lf 60132005)) (lf 209221)) (node (node (lf 87715) (lf 17341768297500) (lf 87715) (lf 87715)) (node (lf 31863445189) (lf 15972892200996) (lf 31863445189) (lf 31863445189)) (node (lf 124531) (lf 12254093272100) (lf 124531) (lf 124531)) (lf 21915287568))) (node (node (node (lf 9293625257364484) (lf 66160252) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8202250773) (lf 66123820) (lf 8202250773) (lf 8202250773)) (node (lf 111315) (lf 9638995040264) (lf 111315) (lf 111315)) (node (lf 34023008957) (lf 14317562916914) (lf 34023008957) (lf 34023008957))) (node (node (lf 14177456166022) (lf 8739487532224528) (lf 14177456166022) (lf 14177456166022)) (node (lf 17205419926698) (lf 50380864) (lf 17205419926698) (lf 17205419926698)) (node (lf 48719) (lf 11426238319628) (lf 48719) (lf 48719)) (node (lf 198925) (lf 9023442586228798) (lf 198925) (lf 198925))) (node (node (lf 14863981684872) (lf 39895064) (lf 14863981684872) (lf 14863981684872)) (node (lf 28642216581) (lf 14523737072652) (lf 28642216581) (lf 28642216581)) (node (lf 24755145329736) (lf 6625951826855956) (lf 24755145329736) (lf 24755145329736)) (lf 218465)) (node (node (lf 48057991) (lf 28479367196) (lf 48057991) (lf 48057991)) (node (lf 8318658068976780) (lf 28364533802) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 6705727369733253172) (lf 16789594468388) (lf 6705727369733253172) (lf 6705727369733253172)) (lf 21918923804)))) (node (node (node (node (lf 75399) (lf 13426109218846) (lf 75399) (lf 75399)) (node (lf 61691531) (lf 41442334) (lf 61691531) (lf 61691531)) (node (lf 10892384841) (lf 16247773780018) (lf 10892384841) (lf 10892384841)) (node (lf 65400563) (lf 9023439096567844) (lf 65400563) (lf 65400563))) (node (node (lf 44898955) (lf 13763241588752) (lf 44898955) (lf 44898955)) (node (lf 16792832795812) (lf 7050092735397940) (lf 16792832795812) (lf 16792832795812)) (node (lf 25473609) (lf 7330049980126216) (lf 25473609) (lf 25473609)) (node (lf 6886012574028577854) (lf 8601228507404338) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 13380115) (lf 13214557419544) (lf 13380115) (lf 13380115)) (node (lf 8740695599) (lf 54050894) (lf 8740695599) (lf 8740695599)) (node (lf 118467) (lf 16236615331852) (lf 118467) (lf 118467)) (lf 204071)) (node (node (lf 15281266963598) (lf 17063668104220) (lf 15281266963598) (lf 15281266963598)) (node (lf 28104298121) (lf 14521860114452) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 13488899518484) (lf 61707947) (lf 61707947)) (lf 218023))) (node (node (node (lf 18094597) (lf 24201969716) (lf 18094597) (lf 18094597)) (node (lf 14914706987) (lf 26885001246) (lf 14914706987) (lf 14914706987)) (node (lf 28105611408) (lf 15971287879740) (lf 28105611408) (lf 28105611408)) (node (lf 6777679273082794040) (lf 12254898578474) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 4830535840238408708) (lf 8736601314180112) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8739122713) (lf 7261199237939254) (lf 8739122713) (lf 8739122713)) (node (lf 113363) (lf 9020136803563528) (lf 113363) (lf 113363)) (node (lf 17347428929) (lf 16248963387448) (lf 17347428929) (lf 17347428929))) (node (node (lf 28628560517) (lf 13214557427736) (lf 28628560517) (lf 28628560517)) (node (lf 66944695) (lf 34156379256) (lf 66944695) (lf 66944695)) (node (lf 30722629) (lf 9023160997433356) (lf 30722629) (lf 30722629)) (lf 198973)) (node (node (lf 25442833) (lf 13218315528220) (lf 25442833) (lf 25442833)) (node (lf 61710027) (lf 14523743364132) (lf 61710027) (lf 61710027)) (node (lf 17074789935) (lf 6274247689784356) (lf 17074789935) (lf 17074789935)) (lf 210303))) (node (node (node (lf 10231303) (lf 26894712904) (lf 10231303) (lf 10231303)) (node (lf 8527149196461202) (lf 8883525435584542) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32941386389) (lf 16248990390376) (lf 32941386389) (lf 32941386389)) (node (lf 130811) (lf 8597928898754602) (lf 130811) (lf 130811))) (node (node (lf 4866635141830415366) (lf 8949356815739920) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 49637035) (lf 7473131447949376) (lf 49637035) (lf 49637035)) (node (lf 25475661) (lf 8384069859026956) (lf 25475661) (lf 25475661)) (node (lf 201607) (lf 8317830725410876) (lf 201607) (lf 201607))) (node (node (lf 48053911) (lf 7050088977301528) (lf 48053911) (lf 48053911)) (node (lf 101059) (lf 15971274248200) (lf 101059) (lf 101059)) (node (lf 29150759) (lf 12938336301070) (lf 29150759) (lf 29150759)) (lf 203089)) (node (node (lf 10280715588487714) (lf 14594320924700) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 31864494789) (lf 16797525927972) (lf 31864494789) (lf 31864494789)) (node (lf 64874163) (lf 7330603494040612) (lf 64874163) (lf 64874163)) (lf 21917349912))) (node (node (node (lf 40178311) (lf 10464695169040) (lf 40178311) (lf 40178311)) (node (lf 15718443541) (lf 13218583964718) (lf 15718443541) (lf 15718443541)) (node (lf 111255) (lf 6624438387743752) (lf 111255) (lf 111255)) (node (lf 34560400093) (lf 17616110383154) (lf 34560400093) (lf 34560400093))) (node (node (lf 10876100109) (lf 27686640656) (lf 10876100109) (lf 10876100109)) (node (lf 17205417301146) (lf 33336389696) (lf 17205417301146) (lf 17205417301146)) (node (lf 114335) (lf 11701116228620) (lf 114335) (lf 114335)) (node (lf 197903) (lf 9023993147353156) (lf 197903) (lf 197903))) (node (node (lf 29031213192) (lf 33862776856) (lf 29031213192) (lf 29031213192)) (node (lf 8036632260609156) (lf 14527763619852) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65393381) (lf 8385170444404756) (lf 65393381) (lf 65393381)) (lf 207203)) (node (node (lf 85669) (lf 49180) (lf 85669) (lf 85669)) (node (lf 14919441935) (lf 14526160865322) (lf 14919441935) (lf 14919441935)) (node (lf 34022484709) (lf 7331290688813092) (lf 34022484709) (lf 34022484709)) (lf 25812566044))))) (node (node (node (node (node (lf 5637) (lf 28505319452) (lf 5637) (lf 5637)) (node (lf 84617) (lf 66123804) (lf 84617) (lf 84617)) (node (lf 28105873039) (lf 16383600024618) (lf 28105873039) (lf 28105873039)) (node (lf 34021427925) (lf 9020140561659940) (lf 34021427925) (lf 34021427925))) (node (node (lf 40182409) (lf 10464712994832) (lf 40182409) (lf 40182409)) (node (lf 5552520258781464596) (lf 17343110479918) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 126687) (lf 8313700577454088) (lf 126687) (lf 126687)) (node (lf 34021423805) (lf 8316454993688626) (lf 34021423805) (lf 34021423805))) (node (node (lf 21242381) (lf 17474107523088) (lf 21242381) (lf 21242381)) (node (lf 16793233965) (lf 8954173621598272) (lf 16793233965) (lf 16793233965)) (node (lf 58983) (lf 8596687921632268) (lf 58983) (lf 58983)) (node (lf 211225) (lf 9023998516062316) (lf 211225) (lf 211225))) (node (node (lf 79499) (lf 21217950748) (lf 79499) (lf 79499)) (node (lf 60661447) (lf 16795909023756) (lf 60661447) (lf 60661447)) (node (lf 29153899) (lf 11702189970452) (lf 29153899) (lf 29153899)) (lf 204137))) (node (node (node (lf 99979) (lf 42778668) (lf 99979) (lf 99979)) (node (lf 8199099917) (lf 8738115021727774) (lf 8199099917) (lf 8199099917)) (node (lf 13040393745) (lf 28369254456) (lf 13040393745) (lf 13040393745)) (node (lf 64874167) (lf 9018903879504934) (lf 64874167) (lf 64874167))) (node (node (lf 44906123) (lf 37763088) (lf 44906123) (lf 44906123)) (node (lf 8470687271) (lf 8739767241971764) (lf 8470687271) (lf 8470687271)) (node (lf 56994505) (lf 8597237140579336) (lf 56994505) (lf 56994505)) (node (lf 9024756340350174) (lf 13494268229688) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 47001235) (lf 39860248) (lf 47001235) (lf 47001235)) (node (lf 8470158879) (lf 33341632596) (lf 8470158879) (lf 8470158879)) (node (lf 124611) (lf 7331287467587596) (lf 124611) (lf 124611)) (lf 203051)) (node (node (lf 17055261) (lf 25188380) (lf 17055261) (lf 17055261)) (node (lf 31327621769) (lf 14526155098132) (lf 31327621769) (lf 31327621769)) (node (lf 12814616116631596) (lf 8316450967156756) (lf 12814616116631596) (lf 12814616116631596)) (lf 211321))) (node (node (node (lf 43324037) (lf 14044996081728) (lf 43324037) (lf 43324037)) (node (lf 14914706959) (lf 8880639217540126) (lf 14914706959) (lf 14914706959)) (node (lf 108227) (lf 17620555333692) (lf 108227) (lf 108227)) (node (lf 17625670871256) (lf 13491852308522) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14038137640068) (lf 17474107496464) (lf 14038137640068) (lf 14038137640068)) (node (lf 16255314457) (lf 8950049110786102) (lf 16255314457) (lf 16255314457)) (node (lf 114379) (lf 8388192490790920) (lf 114379) (lf 114379)) (node (lf 34560932601) (lf 8175856285416508) (lf 34560932601) (lf 34560932601))) (node (node (lf 7471476828873860) (lf 6415945641256984) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8740698681) (lf 14519709476872) (lf 8740698681) (lf 8740698681)) (node (lf 61196997) (lf 6624851509913614) (lf 61196997) (lf 61196997)) (lf 220481)) (node (node (lf 25461265) (lf 17341499861020) (lf 25461265) (lf 25461265)) (node (lf 10891856397) (lf 15349719267364) (lf 10891856397) (lf 10891856397)) (node (lf 34288291535) (lf 11704337454116) (lf 34288291535) (lf 34288291535)) (lf 219519))) (node (node (node (lf 43855495) (lf 27700019278) (lf 43855495) (lf 43855495)) (node (lf 15718443571) (lf 50364460) (lf 15718443571) (lf 15718443571)) (node (lf 8599858840176788) (lf 16799283079276) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17346914877) (lf 9023165023965226) (lf 17346914877) (lf 17346914877))) (node (node (lf 27824824975) (lf 13213492084752) (lf 27824824975) (lf 27824824975)) (node (lf 50161323) (lf 8739906291539008) (lf 50161323) (lf 50161323)) (node (lf 24422941) (lf 6625950753114124) (lf 24422941) (lf 24422941)) (node (lf 222127) (lf 8600954971672636) (lf 222127) (lf 222127))) (node (node (lf 14955029) (lf 8879676339552280) (lf 14955029) (lf 14955029)) (node (lf 5840188786643076100) (lf 17620541702152) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64868007) (lf 8316450161850382) (lf 64868007) (lf 64868007)) (lf 218453)) (node (node (lf 60123813) (lf 14045636759580) (lf 60123813) (lf 60123813)) (node (lf 31867640517) (lf 15349719791654) (lf 31867640517) (lf 31867640517)) (node (lf 15733664309) (lf 12941289091108) (lf 15733664309) (lf 15733664309)) (lf 14182424550424)))) (node (node (node (node (lf 4650039322884967428) (lf 99868) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 87595) (lf 17488603052060) (lf 87595) (lf 87595)) (node (lf 32132402831) (lf 28366630962) (lf 32132402831) (lf 32132402831)) (node (lf 8883537143507124) (lf 8317827504185380) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 7047339141565572) (lf 8947295231422480) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32930883237) (lf 65073198) (lf 32930883237) (lf 32930883237)) (node (lf 126615) (lf 6625950216243208) (lf 126615) (lf 126615)) (node (lf 9024618900863164) (lf 8317004749506610) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 28089589389) (lf 8883523556536336) (lf 28089589389) (lf 28089589389)) (node (lf 11126791401138204) (lf 33338486856) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 118501) (lf 8315762698642444) (lf 118501) (lf 118501)) (lf 202021)) (node (node (lf 8194894349) (lf 13215362726940) (lf 8194894349) (lf 8194894349)) (node (lf 9816541705) (lf 15346492262414) (lf 9816541705) (lf 9816541705)) (node (lf 65919723) (lf 12251945788436) (lf 65919723) (lf 65919723)) (lf 200045))) (node (node (node (lf 68101) (lf 26222821422) (lf 68101) (lf 68101)) (node (lf 14645746213) (lf 8949358694788126) (lf 14645746213) (lf 14645746213)) (node (lf 13040390673) (lf 31730751544) (lf 13040390673) (lf 13040390673)) (node (lf 8953906156129462) (lf 6909078489036838) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 6047408653) (lf 10877016226832) (lf 6047408653) (lf 6047408653)) (node (lf 16930540709030) (lf 47235124) (lf 16930540709030) (lf 16930540709030)) (node (lf 56988313) (lf 17610473238536) (lf 56988313) (lf 56988313)) (node (lf 8989227831901374) (lf 16380497262648) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 11416121877) (lf 6766277536267288) (lf 11416121877) (lf 11416121877)) (node (lf 50691767) (lf 65073248) (lf 50691767) (lf 50691767)) (node (lf 28627557) (lf 9020137340434444) (lf 28627557) (lf 28627557)) (lf 205107)) (node (node (lf 17055249) (lf 24172846108) (lf 17055249) (lf 17055249)) (node (lf 8177644761352328) (lf 16383594257428) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17349179197644) (lf 8598063384919060) (lf 17349179197644) (lf 17349179197644)) (lf 221561))) (node (node (node (lf 51714693) (lf 26222837824) (lf 51714693) (lf 51714693)) (node (lf 15449483827) (lf 41467934) (lf 15449483827) (lf 15449483827)) (node (lf 15725791765) (lf 14527778299972) (lf 15725791765) (lf 15725791765)) (node (lf 33356411) (lf 17615036641322) (lf 33356411) (lf 33356411))) (node (node (lf 27418237572) (lf 37772304) (lf 27418237572) (lf 27418237572)) (node (lf 10985778093516824) (lf 8880504999811126) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 128723) (lf 9023435338471432) (lf 128723) (lf 128723)) (node (lf 34560669944) (lf 7331843665856572) (lf 34560669944) (lf 34560669944))) (node (node (lf 40185491) (lf 8738114216421400) (lf 40185491) (lf 40185491)) (node (lf 33849913) (lf 14522662278152) (lf 33849913) (lf 33849913)) (node (lf 62245541) (lf 6625951021549582) (lf 62245541) (lf 62245541)) (lf 202053)) (node (node (lf 26147) (lf 24452819996) (lf 26147) (lf 26147)) (node (lf 28105348805) (lf 14527769911332) (lf 28105348805) (lf 28105348805)) (node (lf 34154075342) (lf 8315216164049956) (lf 34154075342) (lf 34154075342)) (lf 13421542128656))) (node (node (node (lf 9290325648739332) (lf 33337176160) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 15717393957) (lf 49196) (lf 15717393957) (lf 15717393957)) (node (lf 61017) (lf 17624188387438) (lf 61017) (lf 61017)) (node (lf 6849983638762731580) (lf 9023989657692202) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 14175577117830) (lf 8950044010512400) (lf 14175577117830) (lf 14175577117830)) (node (lf 47011483) (lf 8740318608402496) (lf 47011483) (lf 47011483)) (node (lf 66435789) (lf 8314800625960972) (lf 66435789) (lf 66435789)) (node (lf 204041) (lf 9023442317793340) (lf 204041) (lf 204041))) (node (node (lf 20574972553) (lf 7473126079240216) (lf 20574972553) (lf 20574972553)) (node (lf 27567426181) (lf 14522126453772) (lf 27567426181) (lf 27567426181)) (node (lf 24755145329764) (lf 5992633124538388) (lf 24755145329764) (lf 24755145329764)) (lf 211297)) (node (node (lf 10351222040579618) (lf 53516316) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8318658068976836) (lf 16795915839526) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16807930421) (lf 15964957601828) (lf 16807930421) (lf 16807930421)) (lf 17068642594840)))) (node (node (node (node (lf 83589) (lf 26213899294) (lf 83589) (lf 83589)) (node (lf 5372023466279846922) (lf 17475986544670) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8389164252630158) (lf 14527773581362) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33354359) (lf 8600951750447140) (lf 33354359) (lf 33354359))) (node (node (lf 11279883) (lf 12388846811152) (lf 11279883) (lf 11279883)) (node (lf 32932981397) (lf 7190143030029364) (lf 32932981397) (lf 32932981397)) (node (lf 23374409) (lf 7329775102217224) (lf 23374409) (lf 23374409)) (node (lf 130687) (lf 8319478650687538) (lf 130687) (lf 130687))) (node (node (lf 54862477) (lf 20412643352) (lf 54862477) (lf 54862477)) (node (lf 34007775925) (lf 53526604) (lf 34007775925) (lf 34007775925)) (node (lf 117411) (lf 13487825776652) (lf 117411) (lf 117411)) (lf 197927)) (node (node (lf 25677344399) (lf 14589757504540) (lf 25677344399) (lf 25677344399)) (node (lf 14112033289) (lf 16246153730062) (lf 14112033289) (lf 14112033289)) (node (lf 62772939) (lf 9019451219403796) (lf 62772939) (lf 62772939)) (lf 197999))) (node (node (node (lf 18092549) (lf 99886) (lf 18092549) (lf 18092549)) (node (lf 6319525391) (lf 13215371132958) (lf 6319525391) (lf 6319525391)) (node (lf 28105872017) (lf 34415116344) (lf 28105872017) (lf 28105872017)) (node (lf 16271069753) (lf 8386822127777830) (lf 16271069753) (lf 16271069753))) (node (node (lf 4829408839209325572) (lf 7469963909544976) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8739122741) (lf 33870116916) (lf 8739122741) (lf 8739122741)) (node (lf 63069) (lf 8175711867140104) (lf 63069) (lf 63069)) (node (lf 17347443265) (lf 17617720998968) (lf 17347443265) (lf 17347443265))) (node (node (lf 24333593235) (lf 8947708622027800) (lf 24333593235) (lf 24333593235)) (node (lf 34276212407) (lf 17488066179168) (lf 34276212407) (lf 34276212407)) (node (lf 30726757) (lf 9021511729979404) (lf 30726757) (lf 30726757)) (lf 201017)) (node (node (lf 17054233) (lf 25189404) (lf 17054233) (lf 17054233)) (node (lf 54368971) (lf 14522132745252) (lf 54368971) (lf 54368971)) (node (lf 17349179197644) (lf 8601224480872468) (lf 17349179197644) (lf 17349179197644)) (lf 213919))) (node (node (node (lf 69127) (lf 17343530989632) (lf 69127) (lf 69127)) (node (lf 48065203) (lf 33327476766) (lf 48065203) (lf 48065203)) (node (lf 32940337861) (lf 16246171031632) (lf 32940337861) (lf 32940337861)) (node (lf 129787) (lf 8175716430542890) (lf 129787) (lf 129787))) (node (node (lf 10615537167) (lf 12388858357776) (lf 10615537167) (lf 10615537167)) (node (lf 50166443) (lf 26893914176) (lf 50166443) (lf 50166443)) (node (lf 128667) (lf 6273007517968396) (lf 128667) (lf 128667)) (node (lf 34560143552) (lf 8598481070491708) (lf 34560143552) (lf 34560143552))) (node (node (lf 41758355) (lf 24467500056) (lf 41758355) (lf 41758355)) (node (lf 67470013) (lf 14526151952392) (lf 67470013) (lf 67470013)) (node (lf 8601235784829092) (lf 6626363338413070) (lf 8601235784829092) (lf 8601235784829092)) (lf 216397)) (node (node (lf 91811) (lf 17479207775260) (lf 91811) (lf 91811)) (node (lf 27567950477) (lf 16246159497252) (lf 27567950477) (lf 27567950477)) (node (lf 30729779) (lf 6626916047021092) (lf 30729779) (lf 30729779)) (lf 26210254864))) (node (node (node (lf 9293625259201030) (lf 66684542) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 15719494197) (lf 66649132) (lf 15719494197) (lf 15719494197)) (node (lf 114393) (lf 6624300948789256) (lf 114393) (lf 114393)) (node (lf 34023004861) (lf 15966836650034) (lf 34023004861) (lf 34023004861))) (node (node (lf 74257) (lf 14038125811728) (lf 74257) (lf 74257)) (node (lf 17205419926682) (lf 17068231540800) (lf 17205419926682) (lf 17205419926682)) (node (lf 65119) (lf 6626088192068620) (lf 65119) (lf 65119)) (node (lf 199949) (lf 9023992342046782) (lf 199949) (lf 199949))) (node (node (lf 29031214228) (lf 17062862831640) (lf 29031214228) (lf 29031214228)) (node (lf 8036632798268098) (lf 28356669452) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 24755145328712) (lf 6696320571557908) (lf 24755145328712) (lf 24755145328712)) (lf 220075)) (node (node (lf 60649127) (lf 55617564) (lf 60649127) (lf 60649127)) (node (lf 8318657665534092) (lf 14525087119402) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34022484723) (lf 17614231334948) (lf 34022484723) (lf 34022484723)) (lf 26213891100)))) (node (node (node (node (lf 83591) (lf 14182426123294) (lf 83591) (lf 83591)) (node (lf 31451858058) (lf 17475986545694) (lf 31451858058) (lf 31451858058)) (node (lf 13040393805) (lf 16795918985266) (lf 13040393805) (lf 13040393805)) (node (lf 66974455) (lf 9023576535522340) (lf 66974455) (lf 66974455))) (node (node (lf 53287563) (lf 14038120544272) (lf 53287563) (lf 53287563)) (node (lf 16792832788628) (lf 7261198969503796) (lf 16792832788628) (lf 16792832788628)) (node (lf 31769177) (lf 9018899852973064) (lf 31769177) (lf 31769177)) (node (lf 6886012573489609790) (lf 9023440975616050) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 39660179) (lf 13764315330584) (lf 39660179) (lf 39660179)) (node (lf 17062723127) (lf 33340059726) (lf 17062723127) (lf 17062723127)) (node (lf 118435) (lf 16786373242892) (lf 118435) (lf 118435)) (lf 207143)) (node (node (lf 15281266961550) (lf 17338547059740) (lf 15281266961550) (lf 15281266961550)) (node (lf 31327621829) (lf 14522128550932) (lf 31327621829) (lf 31327621829)) (node (lf 8812479994762410) (lf 14313536385044) (lf 8812479994762410) (lf 8812479994762410)) (lf 199029))) (node (node (node (lf 9710085) (lf 13426115510326) (lf 9710085) (lf 9710085)) (node (lf 14910510607) (lf 7473126884546590) (lf 14910510607) (lf 14910510607)) (node (lf 28105609360) (lf 16246165788732) (lf 28105609360) (lf 28105609360)) (node (lf 34559355625) (lf 6626916852327466) (lf 34559355625) (lf 34559355625))) (node (node (lf 4830535840239196676) (lf 8877338803584016) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 16257413687) (lf 13218592358454) (lf 16257413687) (lf 16257413687)) (node (lf 113355) (lf 7331424369671176) (lf 113355) (lf 113355)) (node (lf 17346916961) (lf 16799258171448) (lf 17346916961) (lf 17346916961))) (node (node (lf 28635902613) (lf 20426283032) (lf 28635902613) (lf 28635902613)) (node (lf 66944671) (lf 34157427836) (lf 66944671) (lf 66944671)) (node (lf 30722597) (lf 8601223407130636) (lf 30722597) (lf 30722597)) (lf 199997)) (node (node (lf 25461277) (lf 14042952394780) (lf 25461277) (lf 25461277)) (node (lf 54367883) (lf 15348377084964) (lf 54367883) (lf 54367883)) (node (lf 12886153764588622) (lf 11429459545124) (lf 12886153764588622) (lf 12886153764588622)) (lf 211867))) (node (node (node (lf 37556871) (lf 17344202864712) (lf 37556871) (lf 37556871)) (node (lf 92725) (lf 25786604588) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 16248993536104) (lf 32939281045) (lf 32939281045)) (node (lf 128755) (lf 9020141366966314) (lf 128755) (lf 128755))) (node (node (lf 21378702987) (lf 7050087903559696) (lf 21378702987) (lf 21378702987)) (node (lf 49637019) (lf 14044568262720) (lf 49637019) (lf 49637019)) (node (lf 32817757) (lf 8595176093132812) (lf 32817757) (lf 32817757)) (node (lf 203659) (lf 8388199470112828) (lf 203659) (lf 203659))) (node (node (lf 48049799) (lf 7472301445513240) (lf 48049799) (lf 48049799)) (node (lf 102083) (lf 16246152157192) (lf 102083) (lf 102083)) (node (lf 62771943) (lf 16786641678350) (lf 62771943) (lf 62771943)) (lf 211285)) (node (node (lf 10280714512909316) (lf 25795002396) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 28105345677) (lf 17620549042212) (lf 28105345677) (lf 28105345677)) (node (lf 65922739) (lf 8315765919867940) (lf 65922739) (lf 65922739)) (lf 26212317208))) (node (node (node (lf 27017941639) (lf 5569595485728784) (lf 27017941639) (lf 27017941639)) (node (lf 8201194005) (lf 24452820014) (lf 8201194005) (lf 8201194005)) (node (lf 108231) (lf 7328125834763272) (lf 108231) (lf 108231)) (node (lf 34560400061) (lf 6697973865543730) (lf 34560400061) (lf 34560400061))) (node (node (lf 4464137) (lf 14587881629712) (lf 4464137) (lf 4464137)) (node (lf 96829) (lf 33873262656) (lf 96829) (lf 96829)) (node (lf 33866321) (lf 6626363069977612) (lf 33866321) (lf 33866321)) (node (lf 203023) (lf 9023445002147920) (lf 203023) (lf 203023))) (node (node (lf 41760403) (lf 34131213336) (lf 41760403) (lf 41760403)) (node (lf 8036632797480068) (lf 15971275296780) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197001) (lf 8596276678510612) (lf 61197001) (lf 61197001)) (lf 209251)) (node (node (lf 61165221) (lf 33317503004) (lf 61165221) (lf 61165221)) (node (lf 6020685853485732934) (lf 14527771484202) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34022484693) (lf 8175715625236516) (lf 34022484693) (lf 34022484693)) (lf 26222821404))))) (node (node (node (node (node (lf 5639) (lf 42778652) (lf 5639) (lf 5639)) (node (lf 119461) (lf 66649116) (lf 119461) (lf 119461)) (node (lf 32132931215) (lf 16795916888106) (lf 32132931215) (lf 32132931215)) (node (lf 34021419701) (lf 8316590553594916) (lf 34021419701) (lf 34021419701))) (node (node (lf 27017945737) (lf 20438855696) (lf 27017945737) (lf 27017945737)) (node (lf 25414690469) (lf 53516334) (lf 25414690469) (lf 25414690469)) (node (lf 114327) (lf 9017388024473608) (lf 114327) (lf 114327)) (node (lf 34019326653) (lf 8597929972496434) (lf 34019326653) (lf 34019326653))) (node (node (lf 21242377) (lf 33323806736) (lf 21242377) (lf 21242377)) (node (lf 16793229853) (lf 27432884296) (lf 16793229853) (lf 16793229853)) (node (lf 58987) (lf 9018900389843980) (lf 58987) (lf 58987)) (node (lf 220441) (lf 9023998784497774) (lf 220441) (lf 220441))) (node (node (lf 7612941) (lf 21218475036) (lf 7612941) (lf 7612941)) (node (lf 54365831) (lf 17620542750732) (lf 54365831) (lf 54365831)) (node (lf 28628523) (lf 6626364143719444) (lf 28628523) (lf 28628523)) (lf 207209))) (node (node (node (lf 83603) (lf 51167276) (lf 83603) (lf 83603)) (node (lf 14645746219) (lf 8878852511131678) (lf 14645746219) (lf 14645746219)) (node (lf 13040392777) (lf 28371355704) (lf 13040392777) (lf 13040392777)) (node (lf 66973415) (lf 12941557526566) (lf 66973415) (lf 66973415))) (node (node (lf 53302923) (lf 17061789054992) (lf 53302923) (lf 53302923)) (node (lf 25683650215) (lf 14180396604468) (lf 25683650215) (lf 25683650215)) (node (lf 65385173) (lf 12937530994696) (lf 65385173) (lf 65385173)) (node (lf 9024756340341950) (lf 14318905096248) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 7400970914441363) (lf 17062862796824) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062194735) (lf 33878505556) (lf 17062194735) (lf 17062194735)) (node (lf 124579) (lf 8175712404011020) (lf 124579) (lf 124579)) (lf 197939)) (node (node (lf 25443869) (lf 22556) (lf 25443869) (lf 25443869)) (node (lf 8177645701663940) (lf 14527765717012) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6561611424266754092) (lf 8597925945964564) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 213369))) (node (node (node (lf 51712645) (lf 14182435036224) (lf 51712645) (lf 51712645)) (node (lf 98961) (lf 28495620126) (lf 98961) (lf 98961)) (node (lf 124627) (lf 17622165946428) (lf 124627) (lf 124627)) (node (lf 17144231350488) (lf 15965762908202) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14038137640068) (lf 12526286298128) (lf 14038137640068) (lf 14038137640068)) (node (lf 16257413657) (lf 7191380249055286) (lf 16257413657) (lf 16257413657)) (node (lf 128735) (lf 8599298724896776) (lf 128735) (lf 128735)) (node (lf 34560932545) (lf 8316593774820412) (lf 34560932545) (lf 34560932545))) (node (node (lf 14592727393412) (lf 6767789364766744) (lf 14592727393412) (lf 14592727393412)) (node (lf 17071673) (lf 14521856968712) (lf 17071673) (lf 17071673)) (node (lf 61196965) (lf 8595176361568270) (lf 61196965) (lf 61196965)) (lf 222127)) (node (node (lf 18979) (lf 13218583964700) (lf 18979) (lf 18979)) (node (lf 14651005453) (lf 14525353983012) (lf 14651005453) (lf 14651005453)) (node (lf 17486886587598) (lf 6626366291203108) (lf 17486886587598) (lf 17486886587598)) (lf 221567))) (node (node (node (lf 52252295) (lf 28505325652) (lf 52252295) (lf 52252295)) (node (lf 8201201189) (lf 53516332) (lf 8201201189) (lf 8201201189)) (node (lf 8600133718083732) (lf 16799286225004) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807942717) (lf 8601227433662506) (lf 16807942717) (lf 16807942717))) (node (node (lf 27824823947) (lf 25807585296) (lf 27824823947) (lf 27824823947)) (node (lf 50161307) (lf 8880643780942912) (lf 50161307) (lf 50161307)) (node (lf 32815645) (lf 6696319497816076) (lf 32815645) (lf 32815645)) (node (lf 198921) (lf 9023167439884348) (lf 198921) (lf 198921))) (node (node (lf 7656974857) (lf 7191376222523416) (lf 7656974857) (lf 7656974857)) (node (lf 5840189336398889988) (lf 14519710525452) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60657319) (lf 8386818906552334) (lf 60657319) (lf 60657319)) (lf 221525)) (node (node (lf 60115589) (lf 52465692) (lf 60115589) (lf 60115589)) (node (lf 29715958413) (lf 14527770435622) (lf 29715958413) (lf 29715958413)) (node (lf 16808995413) (lf 13078728568868) (lf 16808995413) (lf 16808995413)) (lf 21917384728)))) (node (node (node (node (lf 69253) (lf 33337176092) (lf 69253) (lf 69253)) (node (lf 6320051723) (lf 21231589406) (lf 6320051723) (lf 6320051723)) (node (lf 8389164252632262) (lf 29977243698) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8742593090398388) (lf 8599302482993188) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 71179) (lf 10877012555792) (lf 71179) (lf 71179)) (node (lf 32930883221) (lf 66123822) (lf 32930883221) (lf 32930883221)) (node (lf 8670640303869078) (lf 8314800089090056) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9024618898766012) (lf 8598479728314418) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 38084233) (lf 8953892301238288) (lf 38084233) (lf 38084233)) (node (lf 50690741) (lf 33875359816) (lf 50690741) (lf 50690741)) (node (lf 120549) (lf 8597237677450252) (lf 120549) (lf 120549)) (lf 204069)) (node (node (lf 16530959) (lf 13765120637980) (lf 16530959) (lf 16530959)) (node (lf 14112034313) (lf 14522663851022) (lf 14112034313) (lf 14112034313)) (node (lf 62248651) (lf 7330601346556948) (lf 62248651) (lf 62248651)) (lf 203117))) (node (node (node (lf 3412485) (lf 42778670) (lf 3412485) (lf 3412485)) (node (lf 14641547789) (lf 7050089782607902) (lf 14641547789) (lf 14641547789)) (node (lf 11827525788405776) (lf 31733897272) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 127609) (lf 7331290957248550) (lf 127609) (lf 127609))) (node (node (lf 10342375949) (lf 10877016751120) (lf 10342375949) (lf 10342375949)) (node (lf 16930540709014) (lf 17066620928052) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385113) (lf 6697968228399112) (lf 65385113) (lf 65385113)) (node (lf 131713) (lf 16792815695928) (lf 131713) (lf 131713))) (node (node (lf 11422413333) (lf 10878103600152) (lf 11422413333) (lf 11422413333)) (node (lf 50691743) (lf 66123872) (lf 50691743) (lf 50691743)) (node (lf 30724709) (lf 8316587332369420) (lf 30724709) (lf 30724709)) (lf 208179)) (node (node (lf 25443857) (lf 24441805852) (lf 25443857) (lf 25443857)) (node (lf 8177645701663880) (lf 16795911120916) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33885115620) (lf 9020275853130772) (lf 33885115620) (lf 33885115620)) (lf 199555))) (node (node (node (lf 43330181) (lf 50415168) (lf 43330181) (lf 43330181)) (node (lf 10770135703634962) (lf 17063668138014) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 6128983214411523140) (lf 15971289976900) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66976507) (lf 6697972791801898) (lf 66976507) (lf 66976507))) (node (node (lf 73231) (lf 17061789064208) (lf 73231) (lf 73231)) (node (lf 10985779033828376) (lf 8740317266225206) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 108187) (lf 9023985094289416) (lf 108187) (lf 108187)) (node (lf 17695063011520) (lf 8176268602279996) (lf 17695063011520) (lf 17695063011520))) (node (node (lf 41759383) (lf 6767926803721240) (lf 41759383) (lf 41759383)) (node (lf 11267803901884472) (lf 14523736024072) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 64342725) (lf 8314800894396430) (lf 64342725) (lf 64342725)) (lf 204101)) (node (node (lf 84643) (lf 47737884) (lf 84643) (lf 84643)) (node (lf 31864494795) (lf 15352403632164) (lf 31864494795) (lf 31864494795)) (node (lf 34154073294) (lf 8596691142857764) (lf 34154073294) (lf 34154073294)) (lf 26210229264))) (node (node (node (lf 4758336132710927364) (lf 33874049120) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 15717393941) (lf 33855422508) (lf 15717393941) (lf 15717393941)) (node (lf 60999) (lf 17624990548084) (lf 60999) (lf 60999)) (node (lf 34560407229) (lf 12943168139314) (lf 34560407229) (lf 34560407229))) (node (node (lf 14177456430730) (lf 7191375148781584) (lf 14177456430730) (lf 14177456430730)) (node (lf 65889963) (lf 8881056097806400) (lf 65889963) (lf 65889963)) (node (lf 33880910028) (lf 8596275604768780) (lf 33880910028) (lf 33880910028)) (node (lf 206089) (lf 9023579756747836) (lf 206089) (lf 206089))) (node (node (lf 29165431433) (lf 27420301336) (lf 29165431433) (lf 29165431433)) (node (lf 28641168005) (lf 14522663326732) (lf 28641168005) (lf 28641168005)) (node (lf 24753131276360) (lf 6274108103346196) (lf 24753131276360) (lf 24753131276360)) (lf 213345)) (node (node (lf 10351220965000198) (lf 17069842143260) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 7754883078391948) (lf 17620549566502) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 6705727369736931380) (lf 16239836557348) (lf 6705727369736931380) (lf 6705727369736931380)) (lf 17343520503832)))) (node (node (node (node (lf 99973) (lf 12391424747550) (lf 99973) (lf 99973)) (node (lf 10492233063875594) (lf 12528165346334) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164117101710) (lf 15971285258290) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31780407) (lf 9023164218658852) (lf 31780407) (lf 31780407))) (node (node (lf 37558923) (lf 12526286288912) (lf 37558923) (lf 37558923)) (node (lf 32930876053) (lf 12531129150516) (lf 32930876053) (lf 32930876053)) (node (lf 31765077) (lf 11700579357704) (lf 31765077) (lf 31765077)) (node (lf 17347436095) (lf 8600953629495346) (lf 17347436095) (lf 17347436095))) (node (node (lf 54862473) (lf 12389920552984) (lf 54862473) (lf 54862473)) (node (lf 33873296052) (lf 34144844876) (lf 33873296052) (lf 33873296052)) (node (lf 120551) (lf 14312462643212) (lf 120551) (lf 120551)) (lf 200999)) (node (node (lf 15277104901262) (lf 21231582236) (lf 15277104901262) (lf 15277104901262)) (node (lf 14114132489) (lf 16247764342798) (lf 14114132489) (lf 14114132489)) (node (lf 62772907) (lf 12939141607444) (lf 62772907) (lf 62772907)) (lf 205711))) (node (node (node (lf 5511685) (lf 12531146714164) (lf 5511685) (lf 5511685)) (node (lf 14910510631) (lf 25811255326) (lf 14910510631) (lf 14910510631)) (node (lf 28105347729) (lf 34418262072) (lf 28105347729) (lf 28105347729)) (node (lf 17345860153) (lf 9020140830095398) (lf 17345860153) (lf 17345860153))) (node (node (lf 4830534739116168196) (lf 10877029858320) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 7664855577) (lf 34138553396) (lf 7664855577) (lf 7664855577)) (node (lf 63051) (lf 8316449356544008) (lf 63051) (lf 63051)) (node (lf 17347441249) (lf 16244131530808) (lf 17347441249) (lf 17347441249))) (node (node (lf 28628560531) (lf 12389920561176) (lf 28628560531) (lf 28628560531)) (node (lf 34276212383) (lf 17488603052128) (lf 34276212383) (lf 34276212383)) (node (lf 28625477) (lf 8319473550413836) (lf 28625477) (lf 28625477)) (lf 205113)) (node (node (lf 25442841) (lf 23580) (lf 25442841) (lf 25442841)) (node (lf 61709003) (lf 14522669618212) (lf 61709003) (lf 61709003)) (node (lf 33885112524) (lf 9023436949084180) (lf 33885112524) (lf 33885112524)) (lf 215421))) (node (node (node (lf 3936775) (lf 17480969944128) (lf 3936775) (lf 3936775)) (node (lf 47539859) (lf 33864349726) (lf 47539859) (lf 47539859)) (node (lf 29181184661) (lf 16247781644368) (lf 29181184661) (lf 29181184661)) (node (lf 66975475) (lf 8316453919946794) (lf 66975475) (lf 66975475))) (node (node (lf 4865508142411944966) (lf 6767925729979408) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 50166427) (lf 8739493974675520) (lf 50166427) (lf 50166427)) (node (lf 8811378329097370) (lf 10189287729164) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199555) (lf 9020693538703420) (lf 199555) (lf 199555))) (node (node (lf 48049811) (lf 8738251655375896) (lf 48049811) (lf 48049811)) (node (lf 34410429628) (lf 14527762571272) (lf 34410429628) (lf 34410429628)) (node (lf 29151847) (lf 6626913094231054) (lf 29151847) (lf 29151847)) (lf 210255)) (node (node (lf 84517) (lf 13769684058140) (lf 84517) (lf 84517)) (node (lf 31863445133) (lf 16247770109988) (lf 31863445133) (lf 31863445133)) (node (lf 65923827) (lf 6697284791723044) (lf 65923827) (lf 65923827)) (lf 42803216))) (node (node (node (lf 9293625259201028) (lf 17488084270200) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 7664323093) (lf 13218315528238) (lf 7664323093) (lf 7664323093)) (node (lf 111303) (lf 7327988395808776) (lf 111303) (lf 111303)) (node (lf 34560404205) (lf 16241715605554) (lf 34560404205) (lf 34560404205))) (node (node (lf 2285640201) (lf 27418204176) (lf 2285640201) (lf 2285640201)) (node (lf 17205419922586) (lf 17343110496320) (lf 17205419922586) (lf 17205419922586)) (node (lf 114383) (lf 9018625511934988) (lf 114383) (lf 114383)) (node (lf 203021) (lf 8601230923323460) (lf 203021) (lf 203021))) (node (node (lf 14863981684872) (lf 17337741787160) (lf 14863981684872) (lf 14863981684872)) (node (lf 7473132551373956) (lf 14525079255052) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65393383) (lf 7329639273875476) (lf 65393383) (lf 65393383)) (lf 197987)) (node (node (lf 31052353159) (lf 17070915889180) (lf 31052353159) (lf 31052353159)) (node (lf 8318658068973708) (lf 15349720840234) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 33484564181) (lf 6697971986495524) (lf 33484564181) (lf 33484564181)) (lf 51141660)))) (node (node (node (node (lf 99975) (lf 26213924894) (lf 99975) (lf 99975)) (node (lf 8199099941) (lf 7471477617092638) (lf 8199099941) (lf 8199099941)) (node (lf 10892384785) (lf 16797529598002) (lf 10892384785) (lf 10892384785)) (node (lf 65400551) (lf 9023988852385828) (lf 65400551) (lf 65400551))) (node (node (lf 40705675) (lf 14175560022032) (lf 40705675) (lf 40705675)) (node (lf 93751) (lf 8738942608244788) (lf 93751) (lf 93751)) (node (lf 25473561) (lf 6626912288924680) (lf 25473561) (lf 25473561)) (node (lf 34560925375) (lf 8601365946358834) (lf 34560925375) (lf 34560925375))) (node (node (lf 40708755) (lf 14039194286104) (lf 40708755) (lf 40708755)) (node (lf 8740691487) (lf 34145369166) (lf 8740691487) (lf 8740691487)) (node (lf 124651) (lf 17611010109452) (lf 124651) (lf 124651)) (lf 208167)) (node (node (lf 7824008685366414) (lf 17475986537500) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 28104297097) (lf 14522665423892) (lf 28104297097) (lf 28104297097)) (node (lf 121453) (lf 16237689073684) (lf 121453) (lf 121453)) (lf 200053))) (node (node (node (lf 18106885) (lf 24470405174) (lf 18106885) (lf 18106885)) (node (lf 8468057615) (lf 27421874206) (lf 8468057615) (lf 8468057615)) (node (lf 28105085072) (lf 16247776401468) (lf 28105085072) (lf 28105085072)) (node (lf 33484559065) (lf 8315766725174314) (lf 33484559065) (lf 33484559065))) (node (node (lf 27552717451) (lf 8947707548285968) (lf 27552717451) (lf 27552717451)) (node (lf 16255315481) (lf 25817546806) (lf 16255315481) (lf 16255315481)) (node (lf 128733) (lf 7331836686534664) (lf 128733) (lf 128733)) (node (lf 17346916929) (lf 17623895038008) (lf 17346916929) (lf 17346916929))) (node (node (lf 12389946041476) (lf 39868440) (lf 12389946041476) (lf 12389946041476)) (node (lf 34275683999) (lf 8954181137791096) (lf 34275683999) (lf 34275683999)) (node (lf 26511909) (lf 9023435875342348) (lf 26511909) (lf 26511909)) (lf 205117)) (node (node (lf 17052177) (lf 24184383516) (lf 17052177) (lf 17052177)) (node (lf 8247326714725514) (lf 28362960932) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12886153764588590) (lf 6626091413294116) (lf 12886153764588590) (lf 12886153764588590)) (lf 213375))) (node (node (node (lf 39654023) (lf 27431583820) (lf 39654023) (lf 39654023)) (node (lf 8202250803) (lf 14042952394796) (lf 8202250803) (lf 8202250803)) (node (lf 8600134121530564) (lf 16798746208360) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 128747) (lf 8316591358901290) (lf 128747) (lf 128747))) (node (node (lf 27821153931) (lf 7190825392963600) (lf 27821153931) (lf 27821153931)) (node (lf 65895091) (lf 27430787136) (lf 65895091) (lf 65895091)) (node (lf 25475613) (lf 5992632050796556) (lf 25475613) (lf 25475613)) (node (lf 205711) (lf 9021518172430396) (lf 205711) (lf 205711))) (node (node (lf 6414433838244998) (lf 13214565826584) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 104131) (lf 16247762769928) (lf 104131) (lf 104131)) (node (lf 64872167) (lf 6909075267811342) (lf 64872167) (lf 64872167)) (lf 212309)) (node (node (lf 10280715586651140) (lf 50364444) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 31867642573) (lf 17622159654948) (lf 31867642573) (lf 31867642573)) (node (lf 8813030826419378) (lf 8386134664569892) (lf 8813030826419378) (lf 8813030826419378)) (lf 26212326424))) (node (node (node (lf 20573393541) (lf 6343651677450256) (lf 20573393541) (lf 20573393541)) (node (lf 15719492133) (lf 25795002414) (lf 15719492133) (lf 15719492133)) (node (lf 126675) (lf 5991532002289672) (lf 126675) (lf 126675)) (node (lf 34560391869) (lf 6909080099649586) (lf 34560391869) (lf 34560391869))) (node (node (lf 10876100105) (lf 37797904) (lf 10876100105) (lf 10876100105)) (node (lf 8740166173) (lf 34141699136) (lf 8740166173) (lf 8740166173)) (node (lf 6345578553394901072) (lf 6696731814679564) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 206095) (lf 9023994757965904) (lf 206095) (lf 206095))) (node (node (lf 41760395) (lf 8883524630278168) (lf 41760395) (lf 41760395)) (node (lf 20746823) (lf 16246153205772) (lf 20746823) (lf 20746823)) (node (lf 65393353) (lf 9018489146722324) (lf 65393353) (lf 65393353)) (lf 199017)) (node (node (lf 85641) (lf 33855422492) (lf 85641) (lf 85641)) (node (lf 6020121941324106766) (lf 15971283161130) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34022484661) (lf 8316453114640420) (lf 34022484661) (lf 34022484661)) (lf 27431573532))))) (node (node (node (node (node (lf 9735) (lf 51167260) (lf 9735) (lf 9735)) (node (lf 119433) (lf 17350626701340) (lf 119433) (lf 119433)) (node (lf 27836386959) (lf 17620550615082) (lf 27836386959) (lf 27836386959)) (node (lf 8883537143515348) (lf 8598065532402724) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 52765321) (lf 8736188997316624) (lf 52765321) (lf 52765321)) (node (lf 32932981427) (lf 28479367214) (lf 32932981427) (lf 32932981427)) (node (lf 126663) (lf 6274106492733448) (lf 126663) (lf 126663)) (node (lf 9024618900871388) (lf 9020142440708146) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 19499129481) (lf 33860679696) (lf 19499129481) (lf 19499129481)) (node (lf 11122667827517468) (lf 27701320776) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 58947) (lf 12250872046604) (lf 58947) (lf 58947)) (lf 198949)) (node (node (lf 16005653) (lf 12390725860380) (lf 16005653) (lf 16005653)) (node (lf 102985) (lf 17622153363468) (lf 102985) (lf 102985)) (node (lf 29152811) (lf 8596688995374100) (lf 29152811) (lf 29152811)) (lf 209257))) (node (node (node (lf 99987) (lf 83500) (lf 99987) (lf 99987)) (node (lf 14641550861) (lf 6767927609027614) (lf 14641550861) (lf 14641550861)) (node (lf 10891858449) (lf 28374507576) (lf 10891858449) (lf 10891858449)) (node (lf 66973367) (lf 16240104992806) (lf 66973367) (lf 66973367))) (node (node (lf 72205) (lf 17336668010512) (lf 72205) (lf 72205)) (node (lf 25683644055) (lf 14592713467956) (lf 25683644055) (lf 25683644055)) (node (lf 56994457) (lf 14311925772296) (lf 56994457) (lf 56994457)) (node (lf 9024756338244798) (lf 15968178829368) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 76309) (lf 17337741752344) (lf 76309) (lf 76309)) (node (lf 17062194719) (lf 34146942036) (lf 17062194719) (lf 17062194719)) (node (lf 8530729332999330) (lf 8316449893414924) (lf 8530729332999330) (lf 8530729332999330)) (lf 199987)) (node (node (lf 8139281) (lf 33855395868) (lf 8139281) (lf 8139281)) (node (lf 7614145052117128) (lf 15971277393940) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34019333837) (lf 9020138414176276) (lf 34019333837) (lf 34019333837)) (lf 214393))) (node (node (node (lf 39131781) (lf 14594751899712) (lf 39131781) (lf 39131781)) (node (lf 98448) (lf 8740314044999710) (lf 98448) (lf 98448)) (node (lf 108179) (lf 16247776925758) (lf 108179) (lf 108179)) (node (lf 17625670865112) (lf 16240641863722) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 27418237578) (lf 13213483686928) (lf 27418237578) (lf 27418237578)) (node (lf 10981929802819608) (lf 7472855227863094) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 114331) (lf 9021511193108488) (lf 114331) (lf 114331)) (node (lf 34560930497) (lf 8386962519522364) (lf 34560930497) (lf 34560930497))) (node (node (lf 14592728181380) (lf 12389932099608) (lf 14592728181380) (lf 14592728181380)) (node (lf 17070649) (lf 15346490689544) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 6274107298039822) (lf 64346853) (lf 64346853)) (lf 198981)) (node (node (lf 20003) (lf 13768341875740) (lf 20003) (lf 20003)) (node (lf 14649952781) (lf 15349987703844) (lf 14649952781) (lf 14649952781)) (node (lf 34154075366) (lf 6696735035905060) (lf 34154075366) (lf 34154075366)) (lf 13420736819216))) (node (node (node (lf 6977933276680327) (lf 83552) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15719492147) (lf 17069842143276) (lf 15719492147) (lf 15719492147)) (node (lf 48729) (lf 17623916806252) (lf 48729) (lf 48729)) (node (lf 6849983639570143292) (lf 9023439901874218) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 27824823943) (lf 8738937776406544) (lf 27824823943) (lf 27824823943)) (node (lf 50157211) (lf 14594324080704) (lf 50157211) (lf 50157211)) (node (lf 58043085) (lf 7329638200133644) (lf 58043085) (lf 58043085)) (node (lf 200969) (lf 8390123615475772) (lf 200969) (lf 200969))) (node (node (lf 14955017) (lf 13764321644568) (lf 14955017) (lf 14955017)) (node (lf 5840189336935760900) (lf 14521858017292) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8671741968485542) (lf 9020137608869902) (lf 8671741968485542) (lf 8671741968485542)) (lf 210263)) (node (node (lf 15692243223684) (lf 14595931543580) (lf 15692243223684) (lf 15692243223684)) (node (lf 31863442061) (lf 15971282112550) (lf 31863442061) (lf 31863442061)) (node (lf 16808995381) (lf 13491047002148) (lf 16808995381) (lf 16808995381)) (lf 26212352024)))) (node (node (node (node (lf 71301) (lf 33874049052) (lf 71301) (lf 71301)) (node (lf 14373640747) (lf 41441310) (lf 14373640747) (lf 14373640747)) (node (lf 7825252091006094) (lf 14525089216562) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8883330578753716) (lf 9021514951204900) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 3938827) (lf 19338901520) (lf 3938827) (lf 3938827)) (node (lf 25414683285) (lf 66649134) (lf 25414683285) (lf 25414683285)) (node (lf 111193) (lf 9018487536109576) (lf 111193) (lf 111193)) (node (lf 8918858818762940) (lf 8599304362041394) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 54862479) (lf 8954167179147280) (lf 54862479) (lf 54862479)) (node (lf 66421437) (lf 27702369356) (lf 66421437) (lf 66421437)) (node (lf 124645) (lf 12938067865612) (lf 124645) (lf 124645)) (lf 207141)) (node (node (lf 21381328527) (lf 14039999593500) (lf 21381328527) (lf 21381328527)) (node (lf 14114132549) (lf 14525079779342) (lf 14114132549) (lf 14114132549)) (node (lf 62248619) (lf 8315763772384276) (lf 62248619) (lf 62248619)) (lf 207213))) (node (node (node (lf 5509637) (lf 51167278) (lf 5509637) (lf 5509637)) (node (lf 14645746189) (lf 7190827272011806) (lf 14645746189) (lf 14645746189)) (node (lf 28105874121) (lf 32804497464) (lf 28105874121) (lf 28105874121)) (node (lf 17345866345) (lf 8175715893671974) (lf 17345866345) (lf 17345866345))) (node (node (lf 10346570253) (lf 6414432739015696) (lf 10346570253) (lf 10346570253)) (node (lf 16929599868054) (lf 17341499883572) (lf 16929599868054) (lf 16929599868054)) (node (lf 48733) (lf 6909074462504968) (lf 48733) (lf 48733)) (node (lf 17347443321) (lf 17617452562488) (lf 17347443321) (lf 17347443321))) (node (node (lf 11422415381) (lf 21246262296) (lf 11422415381) (lf 11422415381)) (node (lf 66945727) (lf 66649184) (lf 66945727) (lf 66945727)) (node (lf 27576901) (lf 9020687096252428) (lf 27576901) (lf 27576901)) (lf 220469)) (node (node (lf 25461279) (lf 25786604572) (lf 25461279) (lf 25461279)) (node (lf 8177645701662856) (lf 17620544847892) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31871060172) (lf 9021512803721236) (lf 31871060172) (lf 31871060172)) (lf 201607))) (node (node (node (lf 51718789) (lf 51216448) (lf 51718789) (lf 51718789)) (node (lf 10774259140945442) (lf 17338547093534) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 6128983214411523092) (lf 16246167885892) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66451187) (lf 6909079025907754) (lf 66451187) (lf 66451187))) (node (node (lf 6316368399) (lf 17474107497488) (lf 6316368399) (lf 6316368399)) (node (lf 10985779033827352) (lf 47759414) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 128715) (lf 6624438924614668) (lf 128715) (lf 128715)) (node (lf 34560669888) (lf 8317006091683900) (lf 34560669888) (lf 34560669888))) (node (node (lf 40185479) (lf 7049401782529048) (lf 40185479) (lf 40185479)) (node (lf 50691773) (lf 28355620872) (lf 50691773) (lf 50691773)) (node (lf 64342693) (lf 9018488341415950) (lf 64342693) (lf 64342693)) (lf 206149)) (node (node (lf 85667) (lf 17066889341980) (lf 85667) (lf 85667)) (node (lf 28105348749) (lf 15971281588260) (lf 28105348749) (lf 28105348749)) (node (lf 17486886587598) (lf 9018903611069476) (lf 17486886587598) (lf 17486886587598)) (lf 13426105548816))) (node (node (node (lf 9293624183622660) (lf 34142485600) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8202250789) (lf 65073196) (lf 8202250789) (lf 8202250789)) (node (lf 6165082517612825622) (lf 17624993693812) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34023009005) (lf 13492926050354) (lf 34023009005) (lf 34023009005))) (node (node (lf 14177456430726) (lf 26881331216) (lf 14177456430726) (lf 14177456430726)) (node (lf 13081980261530) (lf 8951424842508352) (lf 13081980261530) (lf 13081980261530)) (node (lf 49759) (lf 9018488072980492) (lf 49759) (lf 49759)) (node (lf 208137) (lf 9023992073611324) (lf 208137) (lf 208137))) (node (node (lf 20574709896) (lf 28494047256) (lf 20574709896) (lf 20574709896)) (node (lf 30791801541) (lf 15347297047564) (lf 30791801541) (lf 30791801541)) (node (lf 12674634408839240) (lf 11289873106964) (lf 12674634408839240) (lf 12674634408839240)) (lf 217441)) (node (node (lf 10351222038742022) (lf 54041628) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8317833031813260) (lf 14523744937002) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 6705727163172169780) (lf 16377276035108) (lf 6705727163172169780) (lf 6705727163172169780)) (lf 17480959458328)))) (node (node (node (node (lf 71303) (lf 13216058474526) (lf 71303) (lf 71303)) (node (lf 10492233332311050) (lf 13215362735134) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 107089) (lf 16246163167282) (lf 107089) (lf 107089)) (node (lf 33353271) (lf 8601226628356132) (lf 33353271) (lf 33353271))) (node (node (lf 40704651) (lf 13213483677712) (lf 40704651) (lf 40704651)) (node (lf 12943601780884) (lf 8738255413472308) (lf 12943601780884) (lf 12943601780884)) (node (lf 23374361) (lf 6626362533106696) (lf 23374361) (lf 23374361)) (node (lf 6886012574028586078) (lf 9023166097707058) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14313150027912) (lf 12527360030744) (lf 14313150027912) (lf 14313150027912)) (node (lf 97855) (lf 14596203128910) (lf 97855) (lf 97855)) (node (lf 124647) (lf 15961736376332) (lf 124647) (lf 124647)) (lf 202023)) (node (node (lf 15281266963606) (lf 41434140) (lf 15281266963606) (lf 15281266963606)) (node (lf 31325523653) (lf 17622153887758) (lf 31325523653) (lf 31325523653)) (node (lf 65918635) (lf 13076581085204) (lf 65918635) (lf 65918635)) (lf 209263))) (node (node (node (lf 9705989) (lf 13426114986036) (lf 9705989) (lf 9705989)) (node (lf 8468059663) (lf 8738939655454750) (lf 8468059663) (lf 8468059663)) (node (lf 28105611464) (lf 14526165583932) (lf 28105611464) (lf 28105611464)) (node (lf 6777925770117427256) (lf 9023439365003302) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 4830535838627795972) (lf 21244165136) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16255315509) (lf 7050093003833398) (lf 16255315509) (lf 16255315509)) (node (lf 114397) (lf 8386818101245960) (lf 114397) (lf 114397)) (node (lf 17347441217) (lf 16793889441848) (lf 17347441217) (lf 17347441217))) (node (node (lf 24333593221) (lf 12527360038936) (lf 24333593221) (lf 24333593221)) (node (lf 50163359) (lf 33887942776) (lf 50163359) (lf 50163359)) (node (lf 28625445) (lf 8600948529221644) (lf 28625445) (lf 28625445)) (lf 208185)) (node (node (lf 17054225) (lf 12531118139420) (lf 17054225) (lf 17054225)) (node (lf 53843595) (lf 15347303339044) (lf 53843595) (lf 53843595)) (node (lf 122479) (lf 9023986704902164) (lf 122479) (lf 122479)) (lf 219517))) (node (node (node (lf 10228231) (lf 14595423774792) (lf 10228231) (lf 10228231)) (node (lf 63794867) (lf 34132786206) (lf 63794867) (lf 63794867)) (node (lf 29718055573) (lf 17622171189328) (lf 29718055573) (lf 29718055573)) (node (lf 66975467) (lf 8386822664648746) (lf 66975467) (lf 66975467))) (node (node (lf 4866634042318787590) (lf 12526297312272) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 65896125) (lf 8880231464079424) (lf 65896125) (lf 65896125)) (node (lf 25475669) (lf 6624851241478156) (lf 25475669) (lf 25475669)) (node (lf 199939) (lf 8177093236006972) (lf 199939) (lf 199939))) (node (node (lf 41758343) (lf 8878989144779800) (lf 41758343) (lf 41758343)) (node (lf 35395) (lf 15352396292104) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 8597237945885710) (lf 27577895) (lf 27577895)) (lf 216399)) (node (node (lf 10277415978025988) (lf 14044563013660) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 29717011141) (lf 16795915315236) (lf 29717011141) (lf 29717011141)) (node (lf 64349875) (lf 6908391025828900) (lf 64349875) (lf 64349875)) (lf 51191824))) (node (node (node (lf 20573393543) (lf 17488621141116) (lf 20573393543) (lf 20573393543)) (node (lf 15718443557) (lf 24184383534) (lf 15718443557) (lf 15718443557)) (node (lf 126681) (lf 9016838268655624) (lf 126681) (lf 126681)) (node (lf 34560404157) (lf 16791473516594) (lf 34560404157) (lf 34560404157))) (node (node (lf 4464141) (lf 14175564766224) (lf 4464141) (lf 4464141)) (node (lf 17205148865690) (lf 17480549974080) (lf 17205148865690) (lf 17205148865690)) (node (lf 130783) (lf 6274519346467852) (lf 130783) (lf 130783)) (node (lf 206093) (lf 9023443391535172) (lf 206093) (lf 206093))) (node (node (lf 29031214216) (lf 17475181264920) (lf 29031214216) (lf 29031214216)) (node (lf 8036082504795268) (lf 14526153000972) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198025) (lf 8314801699702804) (lf 61198025) (lf 61198025)) (lf 200035)) (node (node (lf 15829951136902) (lf 17345794844700) (lf 15829951136902) (lf 15829951136902)) (node (lf 106063) (lf 14525355555882) (lf 106063) (lf 106063)) (node (lf 34021435093) (lf 6909078220601380) (lf 34021435093) (lf 34021435093)) (lf 24201947164)))) (node (node (node (node (lf 75403) (lf 51199006) (lf 75403) (lf 75403)) (node (lf 6051088909) (lf 12390737405982) (lf 6051088909) (lf 6051088909)) (node (lf 13040393801) (lf 17620552712242) (lf 13040393801) (lf 13040393801)) (node (lf 65400503) (lf 11704605889574) (lf 65400503) (lf 65400503))) (node (node (lf 44899979) (lf 14587878455312) (lf 44899979) (lf 44899979)) (node (lf 8470687283) (lf 8950048842350644) (lf 8470687283) (lf 8470687283)) (node (lf 23368217) (lf 7330599735944200) (lf 23368217) (lf 23368217)) (node (lf 34291441343) (lf 9023990731434034) (lf 34291441343) (lf 34291441343))) (node (node (lf 47000211) (lf 14588952197144) (lf 47000211) (lf 47000211)) (node (lf 17062723119) (lf 55623764) (lf 17062723119) (lf 17062723119)) (node (lf 120515) (lf 6697968765270028) (lf 120515) (lf 120515)) (lf 197931)) (node (node (lf 8141337) (lf 12081180) (lf 8141337) (lf 8141337)) (node (lf 31329718981) (lf 28358766612) (lf 31329718981) (lf 31329718981)) (node (lf 16805829165) (lf 16787446984724) (lf 16805829165) (lf 16805829165)) (lf 205173))) (node (node (node (lf 37032581) (lf 26220216374) (lf 37032581) (lf 37032581)) (node (lf 14914706983) (lf 14177443814430) (lf 14914706983) (lf 14914706983)) (node (lf 43603) (lf 16385215355964) (lf 43603) (lf 43603)) (node (lf 9024343486091480) (lf 8597241703982122) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 27552717445) (lf 19352541200) (lf 27552717445) (lf 27552717445)) (node (lf 8739121689) (lf 8738942876680246) (lf 8739121689) (lf 8739121689)) (node (lf 113307) (lf 8177086256685064) (lf 113307) (lf 113307)) (node (lf 17346904641) (lf 17624968783928) (lf 17346904641) (lf 17346904641))) (node (node (lf 14588969297028) (lf 17337741760536) (lf 14588969297028) (lf 14588969297028)) (node (lf 17480567057566) (lf 14518635730952) (lf 17480567057566) (lf 17480567057566)) (node (lf 62247653) (lf 9023573314296844) (lf 62247653) (lf 62247653)) (lf 209815)) (node (node (lf 25440785) (lf 47212572) (lf 25440785) (lf 25440785)) (node (lf 105037) (lf 29973573668) (lf 105037) (lf 105037)) (node (lf 12885122300288046) (lf 9018628733160484) (lf 12885122300288046) (lf 12885122300288046)) (lf 215423))) (node (node (node (lf 39657095) (lf 53577292) (lf 39657095) (lf 39657095)) (node (lf 7664330277) (lf 24184383532) (lf 7664330277) (lf 7664330277)) (node (lf 7755433910044820) (lf 17623379935336) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 129661) (lf 9020691122784298) (lf 129661) (lf 129661))) (node (node (lf 21378702983) (lf 7261194137665552) (lf 21378702983) (lf 21378702983)) (node (lf 49632923) (lf 8739768852584512) (lf 49632923) (lf 49632923)) (node (lf 24422989) (lf 6274107029604364) (lf 24422989) (lf 24422989)) (node (lf 206083) (lf 8319479992864828) (lf 206083) (lf 206083))) (node (node (lf 78361) (lf 25809682456) (lf 78361) (lf 78361)) (node (lf 100933) (lf 16383591111688) (lf 100933) (lf 100933)) (node (lf 62770887) (lf 7331287736023054) (lf 62770887) (lf 62770887)) (lf 214357)) (node (node (lf 5263726381305709572) (lf 17068231524380) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 29717011085) (lf 14522670142502) (lf 29717011085) (lf 29717011085)) (node (lf 125557) (lf 8597240898675748) (lf 125557) (lf 125557)) (lf 13424765463576))) (node (node (node (lf 40178309) (lf 6765864145661968) (lf 40178309) (lf 40178309)) (node (lf 15719492117) (lf 50364462) (lf 15719492117) (lf 15719492117)) (node (lf 108183) (lf 6624850704607240) (lf 108183) (lf 108183)) (node (lf 34021432029) (lf 7331292567861298) (lf 34021432029) (lf 34021432029))) (node (node (lf 4463113) (lf 17061789089808) (lf 4463113) (lf 4463113)) (node (lf 16794286637) (lf 8883529998987328) (lf 16794286637) (lf 16794286637)) (node (lf 52837) (lf 7330050516997132) (lf 52837) (lf 52837)) (node (lf 199957) (lf 8601235755161704) (lf 199957) (lf 199957))) (node (node (lf 81563) (lf 8953893374980120) (lf 81563) (lf 81563)) (node (lf 54366919) (lf 16247763818508) (lf 54366919) (lf 54366919)) (node (lf 17073763371208) (lf 6626089265810452) (lf 17073763371208) (lf 17073763371208)) (lf 201065)) (node (node (lf 119463) (lf 34124382236) (lf 119463) (lf 119463)) (node (lf 6020685853485732878) (lf 16246161070122) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33484557013) (lf 8386821859342372) (lf 33484557013) (lf 33484557013)) (lf 27700010012))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183842238f8e71165c01266299260e387ea640994e16599821a4996228299321128a0e015809202898ea65e87de0c5812229a878e52e9e8a05c993e37882321508daa3928499283c01266285961a499626608a0a64c844a2c28a9e649838e1fa9902653839a0f3851664f8232150849a3948db63919e8210a4a0b004998a16586926588a9e649838e1fa9902653839a28283ce102851665f993e08c85422d2811a04f813263d98ea02c806a1d78e2a36c8dae393801628384a12d2d90264f82322ab838e5aa96ae10d8a3e2cc8b2a17399861268e4e36c8e2a0f5875e12080a663d805209289120c9881a0784a0b660809202898ea65e87de1e3845e53246936608a9e0e685220f3809202898ea65e87de1e394ba11385a664c4597004998a16599621488d021a78629165c0126628a9e649838e1fa9902653839a5aa96ae1658bda64c844663a80920f3840a145997e64f8aae08c85421268e4e36c8e2a799869263d86822824693004998a0e68a9e11198ea02483ce145993e649838e65385421fa990208c849a3938db238a840a65f8aae1a48c6a66386a22829e6d1a4c0126628a9e649838e1fa9902653839a11198ea02483ce145993e08c854212685923928f5a398459717d9926004998a16586922a7839a5aa96ae2d299322f6cb1e2d6843633f8cde1739e512d2c01266299261fa994e2d29e1e0b7926a145993e150865649b4b4b64987ea28298f611994b5165ca9e0e387ea1a88cea2d68b022c48b1e66199322ac846a28298f604984263908db238a9e65004d9261658012102997d004cdf664f994e151997616899620e387ea2ab801232f8cca33199826638a961a88b5a2c08b122c7998664c846a28298f60499e6638a8db2390842d282d94e123821263a9e1e0b784461a39271004d94e3198a5a2ab80122b546171ac80a22a886ed142c6b20288aa21bc40136538c66296854665d8df664f87ea640839a3bf8db23798dfe39d8f163ce8be22f688922258a0a65e86b20288aa21bd83ce1df850a65880126608b4a11285c664c4013658877e1f398ea0c58616658831601a994e1a08572098801205a9357079848d165d9261fa840a65f8aae6538c66296859639a8dba3c18ad5165c5966534e3f3d68e3d3cdcb1e2d74df765385420e38ba61fa990208c84a23928daa398840a65f8c66165de1e16547eb653839a02687ea6608a960f383f210284b6144852a649997e64f998a0e38aae1508a5a2e98df632f8b5a2c48b1e661993211a83d61278a6738a8f5e39347eb29987e937dcba60e58f3665347eb1fa98ea026994e0e683ce2878a522a28a9e0fc997e6629926530993237d84c664f823e784828a09e82a225382ed37dcaae6628c667a48182079848a08498f6049846602c9e664d594ea38b834636d8df606a5e932ab812a63d9e8f79995473898daa3be8ad5530c39a78587ea63a813210d47eb2ce809a0e6814e530993229983ce1fa9e762a28aa22a783f2117997a1f799621e385b2662994e65f8c66551992664f85427a39525299d94e12d851e144852a658993e6628cca0e58ba62998f370fc840a649997e1508c662f68f3636a8e26392875e00384a17a3cc3e15788f232254cf00b8435530c12211387ea7a3851e65847eb0538b3a026994e0e683ce2878a8a2a88a9e0fc997e65e998a1e38c6653099621f794ba53384c664f9e1230f85a232288f215847df1fa89761f754c32ce8cca13994c252e89d61fa4def3b48ded7a3c4b62c28392144852a653993e6628a663328ba610a8e3e3918daa36d8e723cd8e521848bda15d849d7a2c0721ab85121459902662831622581721b39e8737a8e973d08e957a0c12663d812263a82120469e7f024818179ecf1a385cf423855e7779e990265384e21309e7579ec09a0f38a9e653998a13984c679dd96279cc5b264f5e6f79998f52dad8f6661813e2ca84352d8cb622868b6979acce62d65e670e480b211983d9077ca9234341db076802e0775e63529920a0689635210de6221091ea20c91f1798d1de582883a5834693658998e1a4994d210c84e210961d796cc5e7965e5f02b8aae0f65e5b330966d795c72a5855e5305289a9793cbae2a08c0d792c8e6238813a05089a978ac9ea78a473f04c81811cbc73e1cb8919791cb2a2e44b2f2cb8435790cb222e25e3f32e8cb62935e3b0be80511d7caae0f747531d788ea1d44b271ac88b62a686f52c8cb262c889a978dc9560ba5e3325582ed78bceda2b9cf663ae4ae32b989fe2b847931d88791217c9ea1bf8766217881d78ac6fe2094b9b32c8d4d2e5cb9a28a8b95178c95a0bb42f32cc89a90b7c2f223c82dd177c5e226985dd789caaa2c38b7d788c2a60bd833954eca822bf552f2d38b5229352ab0bf832d257c90e23b81121d548cf21f88ce257889d4a5d29654b957e15a95394a5d2c24aa85664a5552f15f857254b5e1f64082c66535e1b04b813626a5e172908a1a02683cd784c23e12c5e0f0e283b5) (ReplayFast.packedGroup 6 0x14586852cbc3a22cb4b9b27b8b990f3c39a0f346e71ac86e51bcc6b21bc4bbb2228bb9092c88e09243ef0e783ed232c88223248bf22088bd231c882231477b1ae87791bac6b21ba46ef1ac86ed207c9ea20744370e88435208c9ea208481b27a8819209c9ea209482b27a8829355c9ee3554d4727b8d45353c9ee35344b30e984b1784c3a67845f4b0a885e10cdc9f20cd432b27c83290cbc9f20cb4d4b27b8d49354c9ee3545efb19b9ef97c3cc9a7c35edb1999ed97aacc427aa5e2327c9e217d1c2960b8433b27c83397d0c7661f85f3f66180510ccc9f20cc4ecf3b38c6d7cec86a1d3597b31299797cdc9160b95f3313c85026f15f2f0b982ee09a9ee1661c9f26614f6f042829a78c4ec73b18f6d7b9c9422f29eee7b98c7106dc1b606f80517bbc9422729eed506c9121d64ca33288c9e2934f770d194193dccf762798f7234c5f2b30f8c8d7c9cbfa32048c325388c153ac9f219e94e97c8c17e0145eb72529eb55abcd8636fcc363214c0b27b8d865ab40170058ed236f48c330288c13b9c9ee5ab4ec73b98ec53aacf763aa5e8332986227a05f1f01f8181108c3a21085eb72209eb57c6c87e24a825e2f489c622746d322086d17c5c8f22458c857c4c9d63435f0f27b8d8630d8d49331c8822748c0a331593319d89ee64c541b0dd94197adcbf67ad5f0b27c99314aac9f24aa48c322089d22305f030a689f20ca82ee0b981b67c05f072758d197c0c2667b8441710585ed7bfdee631b5eef21f82567bb5efb27c82b20bf8339155c76626a455315489161555edb3139ed97bdc2a225382e57b6c9ee3629ed97bcc87e7bbcbca22756af19c96ad7bac80a0765ee72b98f497b8c0fa03b8051663c9f26634ecf79b8f45237cf763b388dd7b7cc423128a4d3a1ce8a3a14eaf3cc8ead7b6cc9a3525ed730289d23455ed324a89ca21f8bca334830e2275ecf0a69eb97b2c9f219d92a9230c2762305ec722289a97b0de1a0145ebb27c9eb97afc9062459ebb19692a97adc9d22305eb330e8c322934e833a08f7132accae32a8a4d7abc08e09e803e0645eab2228caa2ee5ea727b8cb219d8d557a8c88227388c122ec88223046d31b488b97a7c8621d987d97a6ca7e2d65e9722088b93b8cee63b85e932c494c1056c18e0569a557a2ca823075e8312985e579dc95a0b95e7327c86620ac832d65dc95a65d59870be81b60ca4ebb6618eb979bcf763dc5e531298559787c9e630b863634c4f671bf87593d8cf663d8597f256997d3afcf523af598f19b82b24aa598b3d899873d98f79660ccb230d89ee363865e352597f0a682e565ecab635159770a882e5653cbe62fc8a4d3a0cf763a0593f3258cd164cc29a4aa59272528c850edc07a0ed59030378e273898f5a37258f72ca8b8d5abccb253acc4e35254cf0238191532c08e7868181530ca7e2d754bb07b816952dc21206043d71518ab20f5533f2b08b8d065ca8e345418f063801e06552730af859d49bc95a0ba526b2b08b2a53383ed3cfca9a3044f3b332861139ecf2a39e4f230dc92313c0cab62e34e673848f5e3994ef704984661094e9f2548afa32243d70e2847e0f54e7704f8435348c08e0648d2218a47a726a9e1a1e9819139cce3e3834e633b48e9d395ca0a3834e530c48165393c7aa1f489a9392cd0218a4e474c3922a0d49379390c23e38bc08e09e4e0b048817137fc8ae0a24c9302788b60a24b270278b25320cc8223b8c9137dcf423c04de72c48b59371c3060c08051370cf5e3794dbb2758d1536dca3a2e34db3030843628a83ed127c38e150849d36bcdae0054dab0c981d1348cd0a3399e191bdc6b21f386f5344c39a026851e0f34cc725188c1314c7c61e889a92f8cf5a3924bdf3718e092f6cd1225e8d21183c3121834b6b1ac86f52d2cbde3a68f2a3cf4a0f3708f21282cf5a38947eb36d8e2d1d7ca123708ef51a4cb162c689a90faca4e01483ea293805231482b615846870e68a9e2eb83ce00884b110bccee31d8c11004c39a65387ea640801212d84c279d84e213c993e64c996266283f21028bae0e48a9e649997e0f38aae008809212c98ea168853a65d86860f5842e165ce2a3d78e41004c3f200444232c78435004c7ea640994e0e699260e380126628a9e1659976151842265885220f3840a024997e63a8aae1a183d638a8db23908e4e10b993279c8232126442f048842e2c08b0a6608d022d646871188a0a64c4423649859610899321fa99021a198ea0c58a0e649994e165997615180126628a9e0e387ea640839a007813e0f398f6102851602c997e64f875e08c8691299cdba3954a0f0e6997628284362c79982117933d282c47e11e8b691a1d926653859665d8546004998a2a7838e1fa99020e6809204c83ce102851665f993e2ab82321268e4e36c8e2a0f5847e10d8b2a6614423653859665d86866498546004998a2a7838e1fa99020e6846210898ea02483ce102851665f993e2ab82320f586932998499108c3160488446)) (q (ReplayFast.packedGroup 6 0x7e647431d08a8602286f1837ca7e2a38c7d24cc93220f89dd836c23a04e8051234cf823e18eae3b887f623489dd03ec94e03e82720b8449f2e9849d835c08a2a187421bb60d32c7a0cf2a58b5d832c092064603b80ea0c38308352831c34a49160c34cb836a497603b52592634fc833e4b8524b492949a80e93f5492d24a4cc836a49860bf27489d62da60bb6ea831a6a360b72a48a9a2f660b32caa01982bd1964da8372544474b24388ee21987496dddb766fc843e6915b77111843a6735a0372899fe1149b91671da026dd99f611099c56ddc44e6dd5a036939bfa10f9ca9675d9d611184526e559d7680843a67560ab1139db1829c212089881d2d0ca562d060a36878c6a69545072f48505827cd8a74bc61e1aa5b771169b89397c0260604c076dd9c4e81a99e1077c9d230181de7a545077c6825e3b28e5e1415d2b1359b6d71ec0fe03c8051492c34a0d49249685c34a4e659ef67b9c7a110843e6855c7b6ed844e66f59ef71e9b8211699ed6c8c03e0a25b170dc91816b6db166c89bbe13c9ad96c8c4ee13a9b216c5dcee6c585026e85ce77399cf274f8c6674b5ce78279d2a3189ce5827cc6a3179ced826c08e0a25fdb2b09fd9825c37248a609326c89dd061c09604a8185823c09a02888bd822ca3228f8b91821c3ee3128ac235560832a38c1181fde9622e809e09e607b25e897e17a60772c6877981cc08e02588bd06de04606d606f3288d1978ee0062bf41b706d82af81183360cc82ae78e606b024a02d819c12a07560632b6a05f3b48e21816c2fe0cc605723c89121d560531c281c2207604f0d690f1812ca3a3066033024a031811c2f60a9832d6d4cb9e1928b726d452ff35892fd26fc9be1b160434fe8d5e4ff603f0a99eb980ec33e4b960372b680de7dacdda3c25ee732c9ebe3525a8b0bd89a9553c80a21c53a71d887fd499c36a47d4f5735a92653d2c64e3579de53d1c2ae7da4eb70979a8a0c69b55381cc2a30993a531ccc2a7b948df28e8b5d233ce1637a48a32f38bca55342bb08d82b921fc09a1c6ca9e0f3434f4bb94a20d392051c4c87e1c48eb63b28ae62378bde3d282d21c68c711c5c09e2da471321f88ce22887160b48e062f788de3d587111c5c7161c988de3d18c7124bc9ae2274927248892e24992cd80ce02e3468bda3278a9e306428f0a389dd80bca960f3602b26b9efd64fe02e80a4ec73b1993d3b3cc963b389e580be02e498835a4b9602f0df834e526602b44391720d491fd809c5e62cb85dd808d2ea0d3949d3dcc1120a89e310a3cf723b542830a380220a044af12b84a630741170078115807c13e0144db304f8db17e1c4a61779f86179601b04c8435805c6ba26a47131c48c71804cab632a600f2458339794c8f223b86567945e830bf9e81802c0920f360072bb8af62934ea72c48a4d2e1cafa32349bf3a88e21226cb862e08a4d0beca921bb41cb0be81ca0ca479326f87923a98899800ca2e3045fff1db87e52eacbaa3045ffb04a818131bc56e31b5ff732c8d557fcc2a20bb5fef6618f297faca9a1bc5fe71be8f5d7f8c1c20145fdf1bc8a921f85fdb03083ed7f5c1060b75fd33618c9a7f3cc363515fcb04182ed7f1c4ae2ee5f6330b9f61793caf229345372a88b6914bc52e79385357f0c9160bb4edf3ab8edd7efc29a0bb5fbb1bf88717edc67a0cb5eff7bf889d7ecc0961bb5faf03487557eac0b60455fa719d9f9d7e8c03209e5f9f32c8d497e6cca226a5f971d59f932438c8d7e3c08e0605f8b25a8d2d1b6c1021b6874d7e1ccba39d5f8300f82797dfcb2a10d5f7b2c888121de5f773288d153b0ca8e2d642b71da89a90aac2b60aa4ea73a98ec17dcc2c26545e2f26b8bd278b5f6f08e83297dac2a60145f673099f6332589e57d7c2fe0ca4c231d98819305cc222878c1578bc9de78b889d7d6cac20fb5f572c88b913bccc9a35340170058ef17ccca861bb5f2f0288aa20f35e6b3268d4949acc9a3514f5f1d887f53d6c4a61544f5302786ed3d3c7662074f431e689a93cccafa1d446df1b79e953cbc6fe1d342ab0aa80513cac94e7cb4f272c48b5d3bdc4fe7cc43b729e83b536cc3a236c4e8b0e38ef534cc3a249a49fb2c59e69128c396128449b0e584990f6c38e0f644270e4842510ac39210a46c71ab86c51b2c6ae1b246cf1ab86cd228c87e22843b30e283b10efc38a0ef47fb27887f9227c87e227489b21f8899277c9de27e49e72798d3134bc9e634b480327888011fdc9e21fd47ff27887fd0eec38a0ee43af0e283ad397ce8a3974dd33d08dd13bbcf5e3bb4daf3d78dad3a4cf5e3a44e133d78e113c5cf5e3c54ea73cc8ea53c3cf523d34e7f39f8f2d3b4ce7e3c34ea339f8ea137eced237e4ddb3b48dd939acf2a39a4e033ca8e01284cf5a2844eeb3d68f2537ccf5a37c4a133ba8a113bccef22844eef3bb8a117d4caae0f7c38e0f7442f2a0842d1b4c94627386d17d3c29a0cb4d372798d3565ec9ee65e5f2b2569f2939dc3a239d4687) (ReplayFast.packedGroup 6 0x1b0939139fc8ee7f0426739f8e39092c26609245df0e983a217762ef573834a4ec60538148dc58b4c34a4eb60cb8b49286832923186ed28686e62eb7d180518b9e2de4a1a2e30d295e18b7d2864ee62db2a48a8e7a562d7023827d8b4c3520cf92864ed4f4f2188f4d7bcca2a2d64ebb7d98eba7bc62cf02d80518b2c0620ee424b0c082497f7dfde1f662c703fa2c309b82dd0efca620ef62bf24482ed8aec0c20745fe720c9fe57bcc9c27bc62b723d89a98acc94e85d4f3f22f8f3e22e52870d783464fc458b15d858216292854abc57616292ad19ccc4e19c9ff58abca921b962ab7b882dd590c11278d48a312d88a22f496418a9c7ea37a564b2858b91554d64a5549565548c58615e95218a8cdc2373629f3138d458a6ca7e2bf62975db80ae6404cd32f28cd1043c10e1d66003285a0018a4dd5a13d9be1304ca222918c11592d5522f496491c1c3ee1c18ac220a4c5728c8a46315a159884ca321ad8a3e1aea2117bfc92a7bf628f02d81d18a2d7ba5d884d2610453702885358a1c09a80b5f7304a81d1237ca1e23759076419f71346cd8a3465f331cd9f318a0c23e1795ef324a9ef189fc80626a627b2868a3a30459070b182ce64162772a680962da627312f9b1d89bc8e626a624b2eba24989aca8e2a488c92d5ca1e28e8b557dcdf726ce62676d082c265560931d888362dc88d234d5fe320da091062c13206241bb06e9fe1333c60633362631c28829346cc9a346625f1978b99896c65e1aa62571979f9d7eec7567ee8751894ca921c5624f1bfa1d531bcc2a31b624b2a78c11891c82220a86fe21e55532f28bce554604b286a049890c84a477623f7849b362878a3a2d78d1d88ec01a00781d1856c6b622189197d1c94e09a9f4512ac356856424b12a824988dc8e223f82e1092c296092623323888fe0b95f3723b9f35874c29e03358cb0e9839e15750070a898ca0bb50031d6874e2a18b6909dd002401805103ac2767f540e7039800203a61770a89fc9842cc4e31084b1450c37a0e091417dec9767de5e2f24d9e2d832c34685d46431948641127c4c612742a70a983297b9c4f28425e4f19d9ee51b6c9461b6454f26ba1d10aeca9a79340c7031854d02ec0ba0ae5fb704ca0c97a0c2b27ed49e719b9e810edc38a0ed487f2ec8a3a28b8b922ed8d551fdc52a21f43e330989e50f1c4a60f183c20f846fb20f86fa1fd622f26a9f7b0509f7988ac2fe27c8ca627589a9889c29a0bb99867b8622320a886d774cbfa2f6583360c9dd213984fa6f65dd37549dd213b9bf9632c8ee157583375d9c2e1379dd15ead8325ea84d6632621f24189a987bc86a87b42d70b58919886dada6cf84be6bd621724282ed884cb8e20a620f2698d19882e05678c62074349b770d29015680db7668062030d28f9187fc36240361fb0ea99c611599d587dc5ce26a61f33298d1987bc6b21ad810a255874d43ae1ee3608d7243a61ef4288d6a42a61eb0d29019879c94a22f4fc33f0836a3fd61e30ac8561877c9522e161db1028c810f9c65e82743e315483e20f98dc678f85e5875c1ba1dd881d874c9222775e4f22d86f1335caea7934ccf333896633561cf04f9f7d872c02e06061c7006802e06246f70258a921bd61c3578a1bf51aa1bb0d293b986dc62e17a61b327a89f286bc01a00781e186ac9f6490616f85b951d813d0f60dc9221498d2620d2835281361a70fb8411868d65659b8d6259c5e5f28e8435600c13210857eb60097ea1109879600c43a11598015dbc38e79756ff24288e60b856df5db96de11096fd5dbc43e11698015b4d6d25db844e5ea619f604843e5c3619b0d98376496619711698d1817cad681783b9864ce1e37680d5863cdda387618b28a8b5d861d67635c9659860c7f247c617f0d693b5495d256519503340c834a3fd617b4ed93be35a93c185dc33e0d292b9495c36a49561732c2842553ed4fa0d2942d85bd51235a951585ae16a54754330d6943185acd6254454f32c18b45190c64219394f1789c7f2789616707a80aa0356163395a139857c3760db9169856d32a0e191190d5c3560d1835e45061572338165854d46e0d295e5853c0ae849614b27a89f208681d9851c372519614302b83dd59acd8235e966984fcaaa2b6613b02c8482849613727a89ee2e5613357e95f635895e184bcab627a89ee2c48b8984ac2ce03561272ac83d9848c3fa158611f35a9659846cada845ced238e611301b83ad843c95a323610b13884ea70042bb0b582b9841c0721b19e8605a61030189e0d032c0ca030881d83fcb1e39d5e7b79e8b45818caaa298a06283d60fb2c48ac22028b9183dc06e78360f30379ce33a88ddd1fec6fa20f87f9153c9163518d4a2b0854e0fb5b372eb84b16badaea6cd9bd21349ce183ae0ea582883e5875b1b4d3836a49f5aeb6ba9b1a13a9bb16bac4be1309ae983be0ee13a84c26ed60ef6f684d273a60eb20d884a58360e72c48b55838c94a2748bf67a55f673579f657e6c9d6))) (q (q (ReplayFast.packedGroup 6 0x1e182024765f9733d8b617e2cade7da80e179bd1262f3914d567e3122b845231488719514c106178539b2549f952e1c95230f8b8525ac3624a349673138561258e38e15347fb30b86f90f8cd6a24d883e25887fa3aa8eae3b58f8227789660f8496324d8c2625a89620a34ecf30986f924ccbca3098ecd1bec9322dc8ed63aa9e6e7e286f94a9d4524a9959e4e6642f30d9f9d567c36a567642b0bf89a9909cafa8ff642327489a9907c9d68ad5a1725682f555ec0860b742e70a69f6e0b954535149a167b39579685d39a0dd959d514d59e6859451906c1060ba641735c863e82464132548c8d903c6a272d640b0a59e75901ce7e8d76403268897e21a86d605f87d98ffc9521d663fb2028b958fdc3a60e78551898ca5e89863f30bf8cb219d85e9002c00a001a3b307fa129394c1fe3944e8b2ac8b0e11aa3b1280ca0a38f9e662808e898fbdca671784666b0554755183d98fac6767c363e77769cb611a9c697bfcbd27bf521b4868d6247f634730f895a7ca8c862a0a3458f8e2fe7848bb626a63df0449e318f6d5f235d95f58f5c8721b4887552cc4be74c548f00d8042075543b5239439524c40e0b7544b0a68329511d48e511543b50e9449523d49252c8bd652354932f38bd252463d33a88dde0365e877a181718f3c726841543b2f294398ccca167bc564729da2c9554d55259b95622f596458a4c91a2c8a3317b0c2967b0627f0c8a27d889c2120ca5f6f0a682ee889821a7db5dc706389d67865b3f6cf8c6a3189dc56cfddde3199dc93bddb3e3bda2918f2c4fa6e844cf13384c9736dcda13184ee6e95cdb6f184d673663c7199a3c33139f9d8efc95a2e152670178a5a1c988961b2a3122b74e57018a1423959e0d47dca6e116a0f5470ceaa79b8f5e2368d2d459cc3e156513f195861a1aa510347d91c244f91027b3916544fd26644f5d671a786a67595e8353a89a67a0637f0ad8a4d8d4e37e8d451f747d837644f516745991f60d2913d8e3c7fe3b540f70a780f678c617f7759c061109cb5858dede49a615f29f8c81354cc3635448bb89a88ca22e87ce2519fb1851ca861bc60231e087221b1485b1fc885958ed5c258c8d7258e59d735f94d5671e38a8e3442b2c28429528e1620ee467f7d7867d12ac18204b83290d5c4aa0d594a285f912d528c3420d291c512ac4aa857a14645844ab12a93154c3d1264de835a4c35303526949e35794a14bbd2ee4ba8d5e4b9521f35d8d6a4c0434f0d38f573d58d6a35d921d3d5d20635792010d3cf560d38d5e8084f570d6837e3d559bb67199d6117844a66e63bb088807e1cf407729d850201d83b9863c06686380dd8edca620ee44a315084a18ecc3da00284250cec9a60ce63af19aa09d02dc0b681963ab0a781be0ca50ff43f91060db92b943fc3720dd90fd8e7e39e13a84d273c639f6d084be6c9426308c82617eee39e7ee88798e9d9721c99da98e8c51a784639f25488798e6c77220a639700c803e07563931ca91dd8e3d5f25958d7259c638b8e295fa35a95e18e2cd6e360965d505cd7635a9415863e18e0ed638735d9405281c6760bf9f9e2e689168738339128ca0a2f8a14228184a1738ca5e1c980e673886c58e0cd76357965d8dfc32e836c2ee0b980b6020a0d9301dc4a70f844a10e8446301637b22388820a2637762f985231898b98dcc0aa01681ea037636f2958aae1ca8ad9803ca5e5db9d5b1b19d0b3a48e2973bc01e0755c0388ba00d132c4ca6ef9d0a1379ced132c4ca70084be75644cb12e84ca6f8634f211a34d8dae20640f47ff3aa9e6e1ff636719886a98d8c81a208870a074635f2568c856b7dade1369be1162c68216292956dbdb6e75f84ea70e635b08e82798d5c8822228c1d355c29a7d748033138d551ffc8021ff88da7e263530a6833536bccb235141531ab8e2a38d8e9236b8dda1b1815203763270168a561e3a2631c986c57f1c1e68c995e16cfdb2a6cf84fa6b75f031038e7d0bddf020bda2257decb3210d567b0fe82ed2ffe26235f96791b7cbfe25286dd450c3664504c472689f7924bc92224b493f3119fc50a9c2f60a9471324f87110f1c39a0f1602b24aa0298d3c8565834b371da8b358d2c5168d1cbae3075f9323a9f918d0d1ca35c921159ed5fe35c96798cfcc3a323633b02683cd8cdca8e30762ff223888a12c62635808d6257f556b55a8d6255952f74bd8d624bc5ea31d9a261548e2fe569529b2529ea14a2d5224a2856e4a6624f219a24d805c88680563278c995a58cccabe2e4632f1f987de1d988758cadb9e70c844e677632721591c98c8c88a306631f1d9882131bcbd231b62b71d9a2b620a455727a85551b8c6e222f631b1f087aa20663172178afd8c4ce923bf5ec72939e3e7b1630f0d28ff17b0c8fe0a79ec18c2c09e1d3609326ca0918b4d2868b46307009804a09e630378681918bfc83e57062fb2a48b698bdc06229b83b98bcc23e026828988fd97a8a6953a34342bb02782b97f0c23e88f5393) (ReplayFast.packedGroup 6 0x25887fe22f4963186851a80948db18686b228f80467a587ff10da0791d8c6b200a804e09e8c12231427740f837a27c8c5a1ff827623687623f048db09d87fe27c837a31690c61d8c29a253998e315433b2748ffd09dc7fe1d8837a3168fc600a8a3e291804e0118a32288803a0ce8d9a30388da258837640782762f28fea2dc8b9e78249b32dc863e34d49633f1837a1d887fe0ce88da2918c5a2888c0e3668a3e28c908e4298bca2e790562dc9e090cec7fe1d8837a24d8fc61ae888688a833a4218ff642390aa7f88c263b68ae67c6906e27990764d390550cec6ba221a22a1ffa0160ce837a3098fc6905893b0dd8fe9236e01642a47ff0de8c5a1ff9eca2458da67e947ff1ae888688a87fe0ce90851ffc67681687623f1837a24d9fe23b58eaa20d819a4e98b6e1ff9ea51d8c37a3168d5a1d890ea235dfa61ffc9167b247630de8d6a35d8d5a1d8942243b47633569e4d0dec76240e88d61ff88da87e836e0de48db87e8f8e0d98f91235c76242587fe1d89ece3f3a1fe3e948d388a90b91ffc7621ff848a42547ff3f5876240383665148fcd1d8cfd6234876241090e51d8cfd627288d242f8fc61d88d6235c8d5a42794224384763419883626c8b721d88c96235a0921be862e192a05a06687fe2588ed642b9fe2254893a7db9f0a3ef48d720d89b223588da2778ede3d748d36dd903d1d8c9b21d888d24708d2e3b588d62774f973e5837e6b74f973ed8f967b399b93edcf9e0dd8f91272cfd63ed89ca3f68f978808f953f6c9ca011803a85699b93edc35a0df83720e18fb63f99ece3fd4fd3273a1e5272e36a3f186ba221a22a41089ca4069ece3f4836a3f68d623f74fd34078d6240849cb66390a240589ca41d9ece0da8fbd272d0a240589ca42a9ece82349cb27290567b38fbb0da8fb9272cc2e27286fa0da8fd287b9ece42050a30dd9015410cc368229ea5406d01a35c8d7e43b501b4298d6242a4fd787a904240690d60dd836a4289ece3f561eb87a90d56b4cb721929ad187ec04600ea15b0758d55823c36a3f7602b19a9f4d431c38243147d71f982261f554eb70c9a7a10f9ccd0dec37a3ed4ffb11098110cec3763fe42b319e94ea0ac833940ee20640e5adf0dc8fb56b6e02a6b684c61359add66ecf8e0da8f9142de1fa66e508b13290368f29cd940dc4ca1399cd9272d03640389ca271908942bc6b242ba0e242d503726d89ba26b9035805c37640850c70dd8fb50dec37a3e4508b1ac90da83890c940dc6b200a804e011803a09da0e24074fff32990353f1d0c63f1908a0dd8ffd40dc9f20bfa0153f1cffe431834a0da90367b38fc580adada88684c21349be17dbcc3e27c82b2856498b265898a2465f0367099f21109a31599c97e88355ef57b8bfe599566b24188fa2cc85be26a55ef59a95ed74bc9d27a55cef1878b61581da3631a9a6d57bd60635d95ed6cacc3e3138da16c6c6927a6564713b96456a2c20a1ca80e5506de322559419675ca9e8d2597f0a2801a73b564b15b9d5d543cf2a54354e383b9b39536d4da6ca82ce63f54db0b182c265254530a69451509c9d615554231969d2d4d3c64a824527b326a23d455d4da6c69156508a48e53651872f48c2a15ba029455d1567b394c5455d34e0dd94d9414cb125928f25413e08e1c64f774d294d63dd904e46194d64d2904e35c94c649e834a0dc9ece455504f41390525389425539c88e6a254e35358d7212294c5509d4e24d2927a25694d63dd834a5099f6e65f54e33dd94e5461c37246154df7c0a35d0bcc2f217c53532eba3a14a0c29e0bb527f245895e0448b2678d527b3dd927a535927e4d494d6358927a3dda48649fd282358927d49ed27a531a47a49e94c63dd8d7291c534727488828388bf67ad8c8264986b22a1809e8c1890630e8c328d68a4e328a47d49ec61e35686aa49e865a9204533102853136ecc9e36e88dd447c35a4474f7753893465388f7636094de675a3ea50759d70d78f75538d9d6538609f1a7a09d4d1c3e65315277019a2613ddd9d653683e6531a47649d934664c8f7591dd9d653683e691d59d7675a489924c94a32359d732f99d666094c5804cc36354a012352648f0d2934d922d4de35d94d5921c36a4d359d767594e14d4c36a4d454e753794d635a94e5920d4d60d4941d91de476531647f1a48d0d91ed27691dc3664d164730e0928191bc0aa1c980de7da8ae191ac5aa16b8e4d919c46602c9e6606a8dfa38d64632c48ec18d8c32204ea362076645f53f95123608d7e35c95165469fd2547645b1ed9f31915c2261ed818d1e9c0961e964532a19fb1913cc661ca8ae17a3caae7a3644b0b2805e03864472aa8ada3be8a0a11a976d845caae2b6a11679963d302a806629a872280881fa8f464432539e9590fdf36843643b01f82227fe611b2828f0a377a1422b7857a03844a32ab872629aa11a5db423308c84a190dc0ae7d454b704a94b590ccea237780e18e3c9ee36855472ab95450bec08a0be51db)) (q (ReplayFast.packedGroup 6 0x5fd461300383fe5ef460f0b38c71163c00e0fe97bd146c00e5ef851a0fe9695146c216238851a23f80d20ba973a0b29291146c8820a088fe238888e0a2849b02082ed085c4b613784ea13b84be5f9973a60297de0f496da2238c9214697f208596950f4c08e8de421709897fe08597fa1c9837b1168edd098cd023ed42172228a8210ba3566038d023dd845a5ff400f3ff800e13784be5f985a25f7400f22083d23878dda0038a7a29b8a7629897f25ff980a5fe86f61d096da5a5806e02b81fe03780d61c382ca0ae9739003c3d23878dda3868e7a39a8ffe0ea888a22388fe2388eb25fc807a09896da003853a15097de0e984b216897e60de8fe65a580ae84a82160bb868e0b3820a038859e5fd870e1c98c5a5fe849a3f6852f1f08879126c882223861232fa2d614b437b09896da0de82220de83d23ac97f201e971a52898063ff800e15097de14e85a25f98e1a39a868e26688fe0ca849a103980e23e88e25fe8c8e31a927264f449b1a88d3a19f437b0f48eb25fc807a5c680b23878dda5a581f684a400f09896da0f48eb25fc807a3878dda3838be22828ffe0de97e6003840e5a580ae1a7848e079822612642170798216126c0de1c897f5003d7fa2ab9f52850800e02c96965c68fe60e9849a5f7437b09896da0f48e1a39a8882223868e0de858e5ce82be8b542633ff83d23838be23ac97f201e90223868e02098845239e868e183437b1a38379146c88222380821468289098d7e6409980a16897de40e973a0b1830a098503b02085268de50275f985a212797dd408c3d23ac97f201e8e1e37690265a546eb264888225c86e9407ccca4554eb33878dda40796da4088e223b488823ac903a5a587421ce97fa7fa8aae6028c662b5503b01b902702ba3b1408c08a02796965ce80ae07f8fc53acd01e5b6806e5fd8eb2022809e5a5973a02b82023f14eb35fd96da3888ed23878dda264888225c8eb25fe8aae2b6870e1badfde1ba4eb3220874285196961c380ae3ac501f3888ed23878dda220809640797fa1d0a1465a5870e01880ae0b380e1407c8820258aae2b68ad61c38c667fa98090f4cffe266888223f83d20ee83b2015807a018806e5fc96965b686f63f697e652d82221a7832a0d543d30f4888223e88fe2948a7a29b8a765fc97fe60286f65b6a11211497e6340a356143855e5f7901b15092a53ffc3d223e88fe15897ee3fac5464a94fe701f8886223812a8b34fdf15090693f6c45610e97fd3f5d7420b296a13f3c8e289b4fc701884ea0b2a1920ee485b07e87822164b7f2aca13a0998b7d3f0c2323724fbf13b94b13eec78e625480f206a3622034fb72a3a3553e6ca162868b8d3e5c78a62748572159609357cc5a57b8f8235a8d5e57a4f9313385a26b64f8f1c891d9203c9ea23d880e26a4f8357b8d7235b8d665984ef704f81d1133cef63e09ee66b884ee6d244cb1339cda13244cf13390893e0cef67b984de1399af5395cab23954f5f11aa14d3b7c78e26f45972c3846a853859610945d3174a1f53b6c05a3acc202037485b31b87223a58eb22164d9f6949bfe1169dcd31dcda23678c763474ed73b292ba47183624ed4ecb45090fe490838643c4eaf1c789bd3aac89a7f4493b4178eaa24e90553aaceaa409905e0d28fe93aaceaa4178276071865a0cd8fea0a68fb93aad05e3e683723fa46cb1c986c9366c12a085880a03081d534dc0668034d2f0199ce126fc07a26f4c73016a165259c2a22594c6f29aa0211b3ca7a1b34c572c49e99311e21209d4c132648c452f7c14a7de46df27386dd0fae3f60fa4b9f27aa2b524ac92a31b451f147809a09e46cf01e86cd2b4ca1628b8c3a2baa4923074a4701f9ff924fccb624f4a230b280e126fca7a26f83b5278ca6e78349cb27289df23391f5272c06e1e281f205b496b16d8b21258dbe66f58c5e6f847ff1ff91fa4b883624fc47ff1ff910a0dc92451ffc37e1ff494325891a625090f9258c96225a9379258e096250c37e0da912524cc4d21369c391b8c9ce1b8491f27c89aa23f832d20dc83647c48db0e8801e011813e0ab48d366a99b613199a522fca6e84047ff47e836a45147636999df61169c1d1c4cdf2378437b0b1858d0cee0ca0ce931648883824ca433b86692550b4c95a7ef42930a280520a78f2909de20609d87fe3f3900e22f82761ff8fce403903e0a4833a432825600a804e09f8fc628f8a32196a3ae437998e41f9b52417429309d900e1ff8fce40f837a3f189e2436876243282562f29eee3b28bde0d9909625086b21ad998e7ae907e23c829230a857a31c87120b48ad27eb90b11d8c27640387fe3f3876222fc36642547630de87fe40f8c5a1d847ff1ff903e7b3829a09d89f20de8c5a3f186ba22190964378c2635b998e7c2907e315905e18b8576247894e25589b22dc90ca42c8f8224c8eae4369fe623447ff64c903d09dd03e09d9ece22f47630bf9eba23c865a1ac8a3e011833a1d8861a1ff48bf1228f951ffc8da) (ReplayFast.packedGroup 6 0x86821e83f86e71b9898a31dc2c20c29245262d7521e297491b9d6aa1e296b50c4c2e2220853625c899a264898a0588312002a0fe8738e762068a1a07886e60cb9eba7a9875a1698c7690999c64214313113843e42297965a297a65cc9f960b0a1aa5ed40db2468212212821e086871602782e2220853612280da10a90020c4843e002442b4eb93d20e09239036c212087821a1c5809e0b88056079842a0368dea05d8313266833a0c283120cb85a65d050030c29731036c42a084821e086871602782e201588820798e16374900203686e62868e75036c88214d870e1d683fe42380ae29480d9400d6860c2934110ac212087821a1c58056079800a048816e3788e3e10a471722090021ba442b079821e086800a42981221c5842a5ad4717079821a2208536002821e4298122016816e37a8e1637490aa41f83fe2a197661b9871602b870e036d7320b080d941fd7961d6907e5e750ab087821a079888210a98a629497d20ff875a62c907f1ca907d294c0ae0379e0e1c38a521b950a704888828bea2ae8948d3a00980561c382e20ff800e05b8dea3788dd238f908e10996be428c0ae03744272c3846a109508f5a497360b0830a48e508b10f84465e05087633845a5ed484b1228849285ca16862508311a9069212c21e246821226489721f6884a56e96260dd93d5362c12210f8595212c21a087891a21298961d3888236290821b095a60dd93c9420d5d20dd93e5362d6121b0963d212c91a3628212087899225c87da086874e122907e42196a61ca989a4208d36212883258c90ce0038819420c212087899225c87da4205087087821226489721f68786420d5ba589835e83a81c651e4d8b084821e26489721f6821a1d396f259f96ee1c8907e36296fa1e09609362d6f22648b62584a0ea27d881a5c28f263628f9941fd61283a81c6569835e51c50772f98bb941bc9d61f8506b016a295419c2128194d4341995110c9cab62c48b8e3508d3e84b8a8641a832602fa23a04e89aa314a0be839506b2a1872e2468afe25286f28aba23a0c88c5136ac9ce7d040bf02f8da9419d4fe3609515417c9d61f650571789e322bf50437309a6210f9c1540fca96344503b7599c1212f9d11408d022496502b35d9555407dffa006a0653ffd01e3ff50270069fa1408c34a0d091053adcbd63ad501f0cf834a4a34fff494836a50f4fe70d891693f6c37245c4fc30d290293eec8ce05b4fb76f984c26f04f970079f813e0c29a8ea9f3d3cec35a44a4edf8b993153acc37245d4ea711984767194d3734d8fba6294e7b7f58339394ce5262c4e735d498c6225989d394d8c63199855386ccca62e4e033568c6a8dd4d9b0af8339357ce7285c406b01b806a5cc4d3b22088f6238a2fa8ab808a1d64d371e18f952ffd85e22598492f8c78e34b4a778c48ad9296c2ee1894a2323f88e20bb488722088f623887561d687b614d40e30bb8285017c70e142400b2219696002976a03887f65ce805e0fc840a5ef97e25fe80ae2ab8a5a5fc87262888dca28283de14e85421a197dd296c0ae002976a1fd973a01788821429f2e1c384b61458a223f097dd038c886002976a265888223d88fa25c88e26028a760fc840a5ef97e25fe8c8a2968c6603885361428aa21d68d121ec87b65f997fe34796da117901d038d7fa2ab969602b800a5da88f623897f21d580661c98ade3be8f0a2828dda0f780e215a854255085125f74a775f888865a5973a017800a5da88820b283f210297be5fe80ae2ab8a5a31992665fc850a1c39f89221c00a1019769189c882223827d163ca62146caae2b6400f2ad800d002c00a5f843af3578f822ff95e50d3c72634d42170b88339003c88a2218a7e3a9400b085800e5ef839e222888614698062b083fa5a5806216386820028b122938a5229f8a8e0ee97fa6028e1a3198e6a0b3859d002c00e5ef83fe0d3800e5ef83fa5a5806216397e63f682160eb8e1e37b8dda0028e1a39e97fe1a086265fe8a765fc8be23ce9809002d7e65b6800a3944be322088e289d80961ed8f667fa4a7700397be14698060fe969601882160d397e63f683ae3878e625ff87268c98c6e5b697f6366971a02a81f6863462700397be14698062b0834e5f98626603867e3f68f7519fcb122e4462714698060d3899a2658b9634e85e9146c51a163c34e5f9800e5ef88fe238868e0fe96960bb85270b392bd146c21600397be14697ee1a8980e0ff97fa2988c6a2aa8ad63bf83fa384a2ca5a5451b0d3899a265a1b50d3c51a18685260d3808e220888e09f848e23f88e208882ed0d3c526146800e5ef899a23fa2320d3858e184e2260ce458f00397be146a232123834f266899623e88fe23886261a9869e6038d4a0cb848a0d383fe323993d149c51a08588fe23896da01b858e5a586125fea3b63878dda149973a0ba82ca5b68c725c6973a0c281fe6a2867e43c45275fe969623e88fe23885266028c8a319860e5c682ee07f82ce6a2910e19fc21e)))) (q (q (q (ReplayFast.packedGroup 6 0x8924c6f0198c6d4ecd28e4ec5623025a459304c986304560b0879ee9054c05a05455ef59a843557ac90a7b055d327aa27d348c3d234855b3049a46536ecdba2f6554311d9e2550ecc5a50e54f727aa41d538c7f21208b7d52cc29a7fb523b1ad86ba48e548b7559c8211d9ab150dde3e0bc8a4d18fcdc61b7463318f863250d4c3b6ac848275546df22086de2739e3e8df42b730e9eb278f82b551dcafa4e6545742d8f7550fc81e09d542b1a48b594b5c3764b59655190c682671463f18f8641508c63e18d94f5479c16247940e72b89f6a03952d70dd83664b5836e51491f93a0c1c6355463b1a68e8226c463318e863251546431a0863619094294f3c02e0fb52d70dd92d54edcafa49fa3bd4ebc9d67a751930db91913b1d98e0ce43670dd83664b8489f3b1889d156cc3e0a8a3461564d678618d7e359965d4e9cbd6598537b78884b119ec3fe313867a878534f7e9867624583354d1c6760bf85f14d0c79e1ef89a94b4ca2e4b44cab32a9fcd4b7c36e47e52d70d194954b4ca3a2e452cf276a22d4acc72a43a41cf07281ce01452934a395d20dd963d4a3d3e64a39ece522834a58f528f49693e549ce24621c525b4b7836a58f525725d899e3454f4b2f38f4936dc65636d5253470963d489c38248f519b489919a35a95d5470d3e647083765745223488964d48ec82a09d51c34709ece0d2948948dcd5a3b999c5489cd72466522335c95d1476c17a7c851c34b7836a4f951a7281a3f1466d5de360965145dd3ce46695b2588834a51d9ece45d519b4f38376588431332c82fe27c86767e983122e651770da92d545cd17245d9bf611799d145dc4561169a4945cda6a708845276f4fdf12f8fdd2edc9f212ca2fe2eda42945ad9ae6d1844e6c2516772084666ac51571139951143c50e7239f0210f9bd9450cffe826512704c94cd1c5c71673c9bc213b9d3d43fd7325dc84da5eb47171c59be61359d7d43ee02e1c68bd943bc01a00b819143ac0ae2aba035439c06691b50e31ad86ba20682752fbcbee29350df187a1f12fbc9d23278bee3454fff00f80220644e473ff8e45436c88290850d70a582890b5c2da8de82d5432c0320068289431c08e0249ad942fc94e42f49431228941291ca460b082c664a4a4763e82ce6c144ab01f8a4612a50bf2749f2e4139d2d42ed0ba6c19c921369c7142ed0ba6c384c271f50bb13c84c66c04587161919942cd04e7a550af30f9f161584f032c48f01357c12235791f542ae2725384fb78e78fb66be50a700f8022060508f0079b21421c4c65dc507f0208279400db6e3f8cfe213b84f26be4fe36d085026f94fc77589b2e1409bc93eeca8a3444fb34d182813d6ca9e8024e277c59165363cd8e90b49671998965378cc369044db779482a259e8f5934eca2e36d4c77268830232487e5296cc363524a53273894a7a549cb2739ffd262e39665f491b71e82dd212ccb217c471712f84c670e46eb10d8bde0c189a91b9c45a27246d724588ee08a82ed189c6261b59b8e11399c91b5c45a11099f9189da5a702843e72e450f7c0844e1169b8513dde1a53344277249c963179c890efd92a10f99110c4c8fa70042e323e8b227ac42333358c81036ca6a01c86c501dc13e075406b10187b203640572468882087821a084884a015806a03696cd01ac06a01d8212086967e08781e6009809e5b282c20b882325be831259f96f21d696f61ca92d10c4ca6e0ff96d602b8fc65b9423308c8d390b8c212086967e02796ca0b08972009821e5bc81e626487e21b582325bd872a48d92ce0dd848a4ac423383f800a01883fe00396d65c080ae11a80d6389a14d01dc212086967e018821e079899225c86ea1c5870e1d687e20ffa0fe5b5800a02b80de3728dce38486265b282c201d970608c96ea0c3843a489423309896e612d850e08c96e101ac21a0bb4057212891a086805601a809e296406b220821e08680da0b88069036c50a102875901ac972084821e26487e283f800a048877e08681e601a80da0ff831231d97325d3843e3ee83510c4c06a048968a5a196b210f816e37a8e160ef84b613d85025a882625b040db01a8972084821e26487e283f800a048877e08681e6036968a5a1969210f830a05b8dea3788e1638f84265af83125ac83532989e0d0c4c00e2ad900a3ec867e0d481c63f840db25c821208789921f8a0fe002821a07980da0c486ea1d68ab619f81c612283390c4e0fe002877e00986d6003831202b8c7601a81225d297325d3843e1ca816e8a88ed90c4d7365f297ce0b0830a1ca9235036c77e1b980da5cd90020c446e710f90025cc83130b09245036c0ae01a812205b8dea3788dd238f84265d582c20354057212891a08782120868716006801e009805602782e203683122208536086821e079898a00281221b98d3a0ff800e40081664918dea3788e163748e3e29482c25af84265a44a5322085365a197322949735400d0020c296865d58d8a5cd46e7086821e1b9498b) (ReplayFast.packedGroup 6 0x2779cb652d83f276e8b0e6b39c6a3a98b7d059d9720369c060699a5605981ae772416765c816676e81a66958202036952a70196da1c49daa2a4977106bca7e0ff8f3671a9cb63629e9277641a70599dba65c9c0601880da06381e60849ace02a81a61c381ae772875203780962a48dca0648f263ba8132776954272d41af6b39dba0369e927769e2a5a941a70599dba65c96aa4f2416765c9c0601880da2779a56059870e4289daa29e965a10f977272d8a8e83f9dde6b3a3723738e125919d5d059c0da2779a5654a997270180624fc887a21b81e608787ee6b380aa0599dca1c4843e2d89cb63cd81a68dc848a37293aa37c835e06b4713018a1560d44167036887a0879ace21b87ee07989de695952a29f83fe3cd9c6a72d846610f81b21c48165277c22606349c71859daa1e187224f147470d7932d0deca960e68bee2d940db775970a69580da76e878a4f540db036837a1cdc406701437b0368746772970a6959dd611697021c396921ce8a6a76a40db5c29a56036821e6b3811e079837a65c805a775840a77296be76a86162a88536028870e8dc8dce37095d605a8b3e0f394062718cc5036c37a5c29a5665c9dd621e870e0369ace07a91361e39daa1cd9dca29581ea01683f243a9c69036d54e77689de7728aaa7758a5621e870e0de99725c29a5684f8efa3bf8f0a2828e9237680da76a8aa202883ce0fc9c6a75780ae850a44a1509b4e1449d0d277d9725c29a5677596b61cd962d0ded70a69599720169dd6701845a0de96b60879ace27795d50ded70a6959dd61c3976a0de9da95c2ddd64fc818e08982120889dba6b399720629fb61029cb67728a561caa1163d9c3f271a418b65c9c06062844272d81327df819277680962169da92dfc7f22df47471d197012dad70a215c852215483720d91e9062dc065e09daa025882e29b997201888be3878e223768a0e3b4818a2da8a862a69dca777a44e7574b6b02599727ec8b6a1c3894603780a602a80ae6b39c6a0ff8f66419418b0798852062971a2d1578370199721c8878226f50a37019a5665c805a2a4870e5dc90a20809dba59687362989dc95dcdc0610f8f3672d50a3695952a701805a0598dea3858dd20d49dca0ff90a271a576b701845a65c805a1c3976a76e873677283523878dee5759ace553a062776576b701845a29b997201682021e281763c7cdea3859e0d29ac0da3988f1e29a8072594811e776954e6b3576707c96d95d5c3b63838a0a38f8e8a0fe9c6901cc0727a186c5597c20676e46bf1af840a1d4565b54a965e77283525968e1d597d52a29f8f3672d965e059974b37a8e16840565f07981ea21c9ace20283fe597437b0de9c055cec71e1b1571b2c29cb55c2e24247a56db1c796d95c0c22a21e56db1e18a5e84156bf295878e8f3552b048811e54a9cb55adc87a76e82021e291e95acca927ec56ab1ca8722772a45276a42fb1e2878677582fa76a41a782d8a7e06956a71fc93dd5a5c1ee6b356931e2878e76e873a76a53634d89a5559ec1fe695565f7768d8a71a565b37b81fe059562f76a878e07f9135575c11e07a8165552c40610281a554ae0fe6b3550f2029e454d8c1fe65c41a78e99dc9068c1a244e81a644841a306781a24d854ef10f9a55534d5aa56f86c257552d70ff9c69408d65a4b594d50dbc36e40854bf2cf9629508ca1e28e8b59271ddd62f6845a27152f309ea35a8a052df6879bc610f9c814b6da1e6f1845a75452d72cf96253f9e2da50a436f0cf8fe50d9c366122836e480c2be1ff51ef12283650dbc366122836d46ec342480436f47e92e20d0836e0d9504f2539f2e413a441464c8621d9a0521554b7b6958b7a6d3517f4bc8b3e4b650c308fa09941ed5f62cf95b9416c0fa055816246e504b6ff9a5210f9cad3e9c17a3ca82960a791d93e8cb3e69e4b7b429a099271c7f6701463b0d091fd17ec34246b43771a89d5d0dbdece525436703e95e10d1c56e27140fb0dd80f9073d5ea0bb40fb0d194960dd8b7a0d980fa663942217e92d6349829a0bf904a09281ce6618e82411a3aa0db905a8b180510dbcc2635ba2c6014907a430857618e41cf464904a092942217e92d63098d6e0a6836e7d7a2c63e98fa246b81ce15d863a47b504b50885fa4b58c2635b8d260a6952a4b799863a09046412863a41694ee271950d412d2d654a954a43089c63ca962d03ecb7a03e8365411c2760718c4503ec0fa09282fe0a692de6618e828ea82768b1904601440fb66392d654a82fe0db8c2635b829a411904a52f917e2719986041a3aa03e94d12dec3765978365099c3da0998b79597d93259740fb03ea2e9397c04239751e705591e535ecd7a596552b160857654a566b36995ef23583394a7d29e1b092a1271c9c60979efd511cb2e57b543b50e9445594ca5653c4d5f1108d5d216c06621646cb29786c91b9c11e1b9554f087954d3b2c6823b2564f359a1314d1ccb24d143530188351036c78e036507730c907558fc516)) (q (ReplayFast.packedGroup 6 0x34f89a905dc3f205cdc0601c81ae77587027728002695806e116877e47d8e1e37b873205c817672d811e6b3965e582950e8fe8aba7e940030009c061c4800270180921df83f271a83b276e835275743b382c9cb61df87b676a834e11994b66b3435302b8aae8db872a3be8efe3c28a0a3a48dda8509276912854276a9b4e74385127cb400382c9cb62c2877e110835265c83fa71a8aae82c9cb61108b0a2958b463c48f1a2828e1637d89e20ec8ad6000964a7d44353295877e79e83511c0c7021029c051cdc12211381711c0c07206b83fe71a82fa6958ab6775877e116806e47d8e1e37b873205d817272d811e7919ace2028daa76e87de080874265c42fb775840a701a0b272d844229b82fa6b38a0238388be1c042fb1029c060be9dba757870212bc0628408e1e37683c702b837b082a1290bec2121029c062ad877e621988a1eda3fa1ef880a5829daa09d948e2e489be2868b221c383228048afd06bc0721df9dda06b837a10199720f19dca12b9c6a1b39a5654a805a0be9ace83fa3e60d3a14e76a8e2a1ec8dc276e820205a42fb01681ea0be46cf2aa99721df87ce76aa3a6297858f29d927512bc3f20de43c7102837b06b8072701837a0f19dca12b9c6a1b39ace83f9cb610f9a561f087ce1769dba76a8e621c78f0a16346cf70183c677284ae71a81ae77680721dfa13a38a8dc23a485da695952a01b94b9176ca621df87c21f39dba76a807a5ce44af77683c67728aaa7018a620de81ae01c877e12b9cb610f9a561f087ce76e9daa01e871e29d86c512bc3c606ba0fe6b3980269583fa059ddca01c877e65c81ea059872a8e987b276e43c70de9c0606b9dda01c877e0ff9c6a0f19cb68f9843e69587c21f39dba76a870229e807a02b8722756a1250f1c07206b9c060ff9c6a776877e2c7a0fe7a69ace0f19a5654a806e07b82f90f1c07227581ae83f9ace776988662287c21ea9dba8c7a22a17487f2764831a4c8437b70181ae01c877e0f19dca29884ae72d837a6958732233a0f50dec77e1f087ce0de9db912bc3c606b9c067728a6201c877e6008422695811a01b8f1e05c43c770181ae01c83c672d9dda10383fe65c9c6a8f98d8a8539a5638a87ce38483b676a43c710381ae701a0fe6b39dda65c80620f19a565758dea1faa13a4b543c706ba0fe6b380aa01c87c21f39dba76a81fa1c8a18d06bddd606b83c612b9cb6110873512bc4067759c06116a3ba695438b02c8a6e2c1877e8498e2a0e285da76a438b3a48ab20e286ae01e86ce3bb94a22248bc62e884b67a29ddd0f1c1ae7769dd601c877e65c84ae0f19cb61139a561029dca29580da1029dca1ed83f276e9c6a1caa4450f1d9727758b0601c877e0fc9c6a1029dca29580da1ac9f2e1769a561798bde0f145e701689ce1eb850a76e870e08090e90f1dd5e0fc9c6a621988a1749d920f1847e151935912bd97206b9dda7758b0601c877e7018a6e1169a561799c6a12b9dca03685db1ed89c676e94e26b344af77680ae77581ae1109cb61169a560188a6e01c8a0e6b3848252884b604c98866229d5e13b84be13a9dde7439b4e2a08bae78485d617683a22f7843624e89aa28a9f9a27384ad283c0721afd88a62189c60848132757866e1af49c702594b51afddba7759daa31b87223a89f8e377a44a6d3466f2f782121ef848e17486a9179ddd606b9c061109cb61169a5629b997277680721df83fe7728aaa1799ace03687b676ea31e5a940db65c80da76a45e77729a5604c84362868b2e2f7988608480c201d8db28aea22a19b82fe75785561799f8627387ca12b8b7a76a9dde6cf926506bddd61af9dca06b871206b9dda01c877e5948f1a3a58df63c48a0a621988a49d9daa0fc9c6a8db976e76ea3e611f87961eb87871749d9106bc1ae776473301b8e0906bc0721df96523c68e16701835265c8f12282873271a91f684e81ae695473370183520fe99711afc40a1af471310199711afddd61af870310399711afdc067768a6e01c877e8408e2228394f10deceae76a42fb84ea2a605a41af90e9acd059c05a047a3728a88169036e3a649da31284f40730598406036816606b9a5654a9c060de9dba01c9dca4d2843e72da0fe6b3976676a8a923cd40730de9dba0be870e70180da05981ae695952a29fa0d63cd9daa72d843e29e878601c42fb05981ae69582fa4f5437b059822a45180da701816606b9a560de843e72da0fe5a5437b05980da5c0873a76a873208a887206b9a560de954e5a5437b2d89dda0de882a8e6897626781962d7437b83f975672d41af088818d059c0da65c81662a58f2677681a669581ae76e90e208089c61c386be76a8536251840a0fc875a7729c6a1c090820de8b1e72d41af03681660699a562a58f2677699728349cb61029dca1c4870e06b8a692c3c5367b59f2d29ad146036816606993611c4c1660368a961029dca8349cb60699a563c99dda65c861621ea3a606bc1e64208f65069ca963c99dda7ed8092) (ReplayFast.packedGroup 6 0x1229515176c40a10390de176976a5dc848a5d0964a2f7873e0ec89be1fa88220258afa4c893628d38722584577305a8ba2917416b1a581695dacf6637a8bee07e9767917848a46554e345180fa47250df658911282c996e2c194e263c821252d818e123a23a89790de19687ea11f99595d5d91611698e55d2c34e76a52ff29592fd099cb0634a847e0995743437818d5cec0ae1f14f1f3c7999e07d98e55c6c372595570b27d820682896555b6c2de1ff54bb2f78b9663da1ce52e56bf11f847a367a1ce3a54953252895214256b70ca833958ac0fa49155bb58a95ba35c96255aac2de0ce56a767999220809c59437c9d6437569727d9693578967703e93f159bc3720d29159163c18e1dfa43a7fe9112025858d597c8767a88879499e25e8739265596dd06684845a6e9526719792663a5565330d8dad592e0b2897562f8a384113f5cfd661155d75fa9785553cbf23118bee4188731552cc462fb9062335551b0d694a5046c11a542551727d91f9543db0a6b884426d154f37209d521109bc552ecabe207446b7169ca211a9db5523e10e7ea841101dc0c201d54171d980c9504df9290952b364b8462656471f1c792b101cd20e2fa92161c992763988f0a2b68ae22aa80714f1dd56720846a3014d7f64b8d7e65b458f4838e0a2fa92162ab872616353ab6ff844272b53637689c561209ab907cd96263981f263c535b7739c6211f9d894c8cba271652ff31a9e8d419c0c241950a342899152facbea76752e776f9ca61139a494b5c71e76692b31ca995d1c7c71e1c89965459d166712526711e8e21486c05a4ac52172958a626fe520f37d9dbd44dc00a5c784665f0511763c846664b5113645996a428c44264b50836e29b7a1199a953d9cbc676c4f577709ca611d9ac13c7c1ee07f98f134ccd326794f1b69499f611d999d3c4da52679846a67d4eef7679a421139c9d3abddc211f9d853a9ddc21209ac13a5dac6667845a6a54e236fa9d8a1169a3d35bcd3235b845a77384826b14e1734f9c61382cb7e7184df76fd84427294deb3709ac5374deb23234dc36a584426a94dab64b996e11d98f135fc46a6484d7b35f8d7a719846272b4d7f7269d8e11a9c5135ec47e11c9c4135bdbfe1209a9534fd9e61169b7934cda52120999d346ddb2331dbf21169a4531bdc5a64881fa6a84bef2fb9c6671084766a84bef2fb8ea611a9ac92fbdcae1209aa52fadbee1109c9d2f1dca21109bf12e8ddb61209abd2dfdb7a1109c412ded40a5008d6a4fc4b6785e8b663608d725044b674fd8d6e4ff4b472ad98f52b3cbea6494a772ad8aba32342e30e68c820b88c8d29acad23204a0f445911235891050b8ca9e0b848cf3b98d310f1c3c6233965635f966d0aac2aa15742672ac8265278c9d681b49c72758d1926fd2124838d6247e48cf3608d79224c8fa2658d451fae16a54647c701680dd1c0d3ba1c094011e5c7964fd9412358940d1e5d4168104787500a3864fc474350293f2358940502fc13e02f47373d5921a485417705d92f91ccd94e7ac8c8e23a8acd1c4d5165448d76546470336093f1176dd567549c4a6ac9d4a2c194e10f1e3da57843b747e920a35a92110ece1a28e0a11e59d435348391fa35d920906bd88261b88965d041774bf92e505cc2ca6a1416b27d95e1001c00606c411b4658852544407331a9d5501bca6e79e88bd000c00201b840a772840665c80721df80d2695952a01683f271a80ae04687b276e82021ca816a8a880dd046c0721df800201b840665c840a77280d2695952a76aa3a629781fe84140d310199721df87ce1029daa77283f25528a5e019927671a9d5e3a38e623a880ae2aba11901bdc0600080721df80d265c817276e811a72d8176695806e10f873237a8e167838a621039dc905dc3fa71a9c0690e9ace1039dca2ab85da7429e65046c00206b8072621988a83f980210881666b39a5604689d61f181f23159daa5b69dc905cc00206b80721df988662287b21f087ba76a9a560599cb610f873223383b5059cb121ba8ca632c8f9a2d640d3701800201c877e034806205c9c6a05d9dba0599cb60d49a5610f873237a8dd20f19d5d0d4c0ae018877e1f39daa29e87221b18ea2377820a037416700081ae01c988662283a283f98021088bde6b39a5601181460598a7e2ad9f9a31541770349c0600080721df87b21f09daa6958a7a05d9cb610f974a1cc417700080721f09a561ee81ae2c49886622a0fe10886ea6b381463299b1a059417303481ae0008b1201c8ac219f8b8e1d981720328ee60fb417300081ae01c87c283e9a566b383fe059400305c871201c81ae775870277280026958a56016817671a835276e82024ac43531c09dca05d9c6a2ab807206b9dd60009a56016877e621988a0d49ace04781ea5af816a76a8dea1e587ae1fa976e799847a1e19cb50d4c1ae01c9dd61c09dca0009a56016877e621988a582a3fa8739cb61cd8dea1fa8e965db92761189daa76487961eb8322))) (q (q (ReplayFast.packedGroup 6 0x1c082ca2f880e6715870e7cb8c0214240a700496921ef822627d9c59017cbda32083c5004c0be0298f7612281e601e9692074805e086821e04fa1ce2cb858e185801209989f676c426702b8bde2958e660998c6a016870243a96521ca87265939d9641b8b0d004c9f6004461727d9dad163c9f6346405f02980be074848a17683a2079807a16384060179dbe6b1996a754848231a9dce1c090e62ca9f7e3209d9e0118a9e2548dd1017c07a02981e612280be074858e10185da2f786f284d9f7e007866e4a98ba22958c3a017861631a8546150870273d868632046176ac847a750405f18b85c61858c6a15087023d79aaa320805a439871a43a9cfa300805d185da1e6118e6601686161744c3b6528e6215185c66564ba36b09d4e11e854276185c6740466f3b9923619b964d1bcc5da3a98d3230e8e16295805a31a90ea1c0870e1c9965232093625938bf6142458f3dd917235b92d9074c48a1769692084822682c89f62e840bf0298f7612281e601e969217680be5158406074821e27d9ca282a9a45074cf764b99456445916631a87023208a9e1fd916a0b280e61c387263bb9f2e0288c021bc40bf12285da08882120898f6644540a701e858e1ef816e3dd8e0a87392660299d5269390fa4d685c61959219029c4068738f763c18eae1aa8406873a25e04f80be19685c619581d24a980a60998e621ff81fe17883b5398ce626524eaf7538eae17186564069d013c1d0fa6928a563c1526704f8f7682b96be388865a58b4e0b01e858e1ef816e3dd8e0a6939ac643e847a76285c61959d52486d01a7414e0b01e858e1ef816e38284061aa920f1968f1e47e914647bc34a45b4f0743e8f0602b98e53c1d0fa8289545382ce0a3dd416f04c873e79f807e104411f04781ea8dc816e1c3877e21e47031c08c7303e95f1163c58e515840601e8f764b98c72693996a7548c6a1ff81fe3c150fb4da81564654c734b98c721ff8e7e843920a5c69401407d01e11899f60809ca1407dd820809a3d3c1d20a2d1ce7e843460f11999f5163c07a183812a79f858d1efd35653847af0e183724ee458f1638f75183c60e72a9ac6119a0ad183c07a123868206390a61df87ae1018b4602b901e2ab8a561838c6a5518ad63bf8f063a48e6a49d8b9e1ff82ce37a8e7e0b7859e91587be84387f612d904e80c9552769460f2959ab24599c82183a116915872a752501f01ea3ee82b47af3dd920e3708a5653c80b22ab868231a95462b59e8e4208efa3c18a0a39a9f521ff853a15082be71d859e12d84ee6cd9cb1185d0ea1c3872675187ae18542672958aae6949a1e82882662b58f5e3be85422829f513d7da121719a3d399da1e4869d49398c54264e4e1765998f2652996e29580b231a84825514e0b45c8cc635bcf763a580b24858aae31a95462b596be3be8e2228285c67d485425964c7331aa0a21139c812d1d96664b98f24bf994919bdf2643e460f75384a2751407b102840e01e99221838f7638582262e79c59183c48e01e9c4a1029b7a103992271886823dd8e1638281325d0964a7e383b26bf8c5a0b284ea1678e668bd407b3dd840a19b840e01e996a2d1848a183821e44d460f693945665a9bfa0189d523a5860e7df8ab663d9e460078a0632c822e2189f320b3833a7678c7239f8a7a3738d4a38485c60ee84be596460f6938d9e84e8e36376860d2d1c40a19b94560e8807a693840e65a8b4639da1ce2f78a1a28a8a3e123a25e693987661e8e623d78156057874235b93d53d7c3b626f8afa5999f9a21e4e636939db208083b626f91fa2be906e2da4b4710294563a581ea1238b464654d6f5999f992d1cd6e4998b4519bc40e01e996a1029bfa0189d5261d987a407821252d818e025808e1df9d9e6d18a7a13a83ba3838e1e2828e621b1872276c866e1739caa3d79dcd407c07a103996a407822644dcb9e76c501f01e9ac6103996a407913682c9742773a25e12087e944ddcaa11981f6465501f01e9ac6754840e40799693c8cf223b550df46380fa4484a032808e0e22f407b01e8f75415d05669181ea6af505708081fa667501f07d86964724f672e78deb6af846672845db4da80fa53f407b01e840a33194561768ab663d8ee64a98542151965a1718e21331dbc61169a1d176c40a103975602b9456367826638885da39d8a1a28a8b9e331821e02f90561ff4b9f08289f647e91ee4fc45db102840e35b8f1e5d941cb444a0b265b407b176822639790a601e94b604a808e07245cf089880a40741cb00a891a1ff407b176822606387be588840e102807a173a0b22ad8dea575848e1ff81f60b7914647e91967e3834a44d812e45ba02a790829a07245cf102840e1768226588807a06387be3d981321238b2e5d0964a0ec8afa21d8b9e17386a93d9c40a37a8bee07d976501ed916652911265798f229ba0b204c807a65b9f8e52884ea63f45db176821252d848e88e9ece1ff45db102840e43785da82c94f23d98dea07e816a) (ReplayFast.packedGroup 5 0x1c98e9a3a88e6a3778592166a44a12d82be38b950d03addbe76c872a07e816e2e191dd01cc18e1df8f7601e9caa0049dce0ff83f20fe9dbe53c996a2aa921631a80722b5a4560258efa76c94b63ba95426b1407b0be848a00483f200480ea0fe8b6e01e82fa3dd818e0728df61df94f231a81d22faa456025838a52d8dc10e2cdf62f181fa1ca816e50491dd03ac2fa12280120fc801201e8f7603a83fa44440eb063877e3dd8072915809652d80e90bec0120fe87be08983f23dd90a22e78bc5099cef20f1418b46591f22dc921103ad3aa3708bc68c781fa86040db006a1c901ec3fe004c07a0049c6a77580ea772826672d848a0b89a562f780020be9c06101838a8739dda0629972295988a621800243e8156058847e47a80da76485e6174438b69599726b381ea465847a4839d910bec00211681890b8ca5682c818e1cf9dda1df809601f80d9099dc6a295848a09984421139c06695840602485da7fea1166b34267000818b6c594d503ac07a122801271a9dd6102840e70199727578a6e0629cb603a9a5611691f60998e0e6b38a0a87382e1062ca6e110818a22f9ace38384ae2828e3e76e8e8a77685ce8fe960a695866a357846276440eb02b9dd682c818e5d09dda1af9ace120838901ec012775800203e866e695807a10182f901ec01219b9a5671a807a7729dd61bc9d5e65c805a295800203e94c605590ea1c3a3a61429f2e00080fa53880ea14946f3004866e695800203e9dd60bec2fa701466f004807a00080fa775866e088840601f873e7019cb61b9c442531466f7728a5671a841202494b66b385da2aba1162b69cb63bea0b2282a13a77645db65ca3a61caa45676e407b004800203e9dd6102807a70183d769582fb11694c50b8ddda39583d61509d921719d0d099d1f63878dda37b845a01886e60479db9062c442280407b004800201e9ace08480a501ec012102840e71a9dd65a4807a08985da76e848206282fa776407b01e800105bc35227183b502fc13279f40a75a4807b0dc94e1011cd462cd9edd004c07a0049c6271780a61228f7601199e634f84066489c4a31a81fe71299224828c821fd9afe0b2910a49b891684340470298f76122807a0049c5e718816e0638b7e1df84060249e7e6489c4a7fe804604b8c6a02f8c6e9159c56074c726567927502fdaa271797c6465920a4398bee71589521f282e1029c07a0049c5e71880a667987be0798f7634f8406648805e71287f631a9afe)) (q (ReplayFast.packedGroup 4 0x3a81ca45c92163678aaa0178bbe2f781e65d983fa33197562c18c6a1c08ad65949f923bf964e3c58cbe2fd8b4205b9221072c21e163416f5a489223678e9620a90e658e87f22dc8792058940903ac076122801201c839e8068a1a28a8a3e03a96523b983c60fb89e243b40eb00483fe01d848a5a48226185821201c8bde208a01a28f8a2a286814e0178bbe07983fa0e7964e671a38a58e9dd22fd89e27e4a3fe450922256ea0ea7f589261e49962025d0e66af407700483fe0fe80720fc87be3dd809636791724858aaa01d9bfa754996a0188c6a2b58efe384a3b612f9d0617186a901dc01201c83f21ef8f760ff809636791722aa92163318b0631a8ad63be8eea01d8e9603a8d265948b9a19a8b761fb9e6101dcf7636c807619587ee3888d2a2dd40eb00480720ff80960fe8f1e1ff8b460ed409704ca01a036873e5d0818e5929f8e2868a2a28e80960ec83ee44f8c823f48c1d01ed05607c407300480720fc945501cc07a01c8222089913665a407301e80123dd818e1df83fa65a83fe0fc94f276f8c6a01c9ac652d80960749d9d01cc07a004807212383fe76f83f23dd80da2b083ee53c8c6a1a0853a0fe996a063877e42980aa03aa4567679276) (ReplayFast.packedGroup 3 0xff9dca0569dd67768b0607c806e12281c907cc05e00483fe7729dd6056800203e83d6776800203e82e22f782120899ace76e88221fc95c1072c2e21169a5506ac33e06a415b00483f2072805e7759cb62c28012701844201bc0020fe848a65c918201b877e05641cb00483f2017800203e9cb677586e6701416f585961a35d961103ac34a51a40731eb91c9017c01201c805e01dcac223398f5017c0120fe83fe01c83f201d81e612297663dd969203a8d9e45c8aaa48581ca3a5848638885c6596805e6fe9d5265a806212f8c6a817405f00480720fc80763dd83fe1229692))))) (ReplayFast.packedGroup 1 0x56dbf6692843e72940776fa9c9a10f9a3d01bc7c2277405f6539f75004c0120fc805e701815a00480760178012))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,17617452562460),(1,4866635141830413317),(2,55399466),(3,16455825729186),(4,34421700668),(5,276136600307031751799606276),(17,620176533234577163348956322),(21,4439367833957769871),(23,620167079205970688946567330),(26,4277026867214125733),(27,62235277),(28,25807602240),(29,1755833386554246068269),(30,3753619328916813841),(37,503802257742722150398173193),(41,50405405),(45,14175577119369),(46,12528190827145),(47,22994559117),(49,17626477186711),(50,14321487269511),(52,2365459879619292627004),(54,37821063),(56,1996073755959576039556),(57,4229349865693193),(58,13215371395101),(61,52769415),(62,33309),(67,8177645701663889),(69,7047339142091398),(70,27418206766),(71,1268032957705658314265092),(84,1394021749116984053993990),(86,2143215012102157662253),(89,8425381299332267),(90,25803661881),(91,17350646628936),(92,1736665074219763375113),(93,4584540746040012824),(97,14045251968653),(98,17482433748496),(99,53551245),(101,4620604876304791740),(104,14175547701263),(105,2365459844434920538172),(106,2491140134349154554886),(107,4402950633113561660),(109,6838846670840452),(110,3735817411837107844),(115,1182624660512518715019396),(116,8260450028041),(118,27690344591),(119,9024618896928981),(133,7613039756519560),(140,4620463727171962018),(146,47526547),(152,16868136811188),(153,4620675107734518913),(157,105667),(160,28501422229),(163,605636479971047367548990),(164,917802228369371332678788),(169,41756302),(170,2272450765371596149892),(171,6838846670838916),(172,17626459618958),(173,603213589625130023880574106),(174,32935873173),(180,33461973640),(181,2272955696431133692548),(183,40183944),(185,7613177734705809),(188,2310084218940546442394),(189,3897948306243662481),(196,17626469341343),(201,578987895468062001688551567),(202,21381065870),(203,25543128214),(204,25543128206),(205,25543126158),(206,50412696),(209,2310108438557649437),(211,3699591022661129),(212,17350631948816),(213,50412688),(217,49181),(219,10878116216861),(221,6803734499719224),(222,9294248161840132),(235,17488635068545),(236,34157490305),(237,17488070902288),(238,20079522630148),(239,3068227337011337736),(241,33887977601),(243,30648912516),(244,28367202957),(246,20217228447238),(247,20217230544390),(248,2292092596138572814),(249,66976449),(250,1144975072032787807147140),(251,30917873286),(261,17205148857387),(264,62215818),(265,4620286970984427562),(266,14044582942748),(267,9059252440496820),(269,61429386),(282,2198916166027973785647),(294,14863981685381),(295,21043878323751),(296,3842321375841801),(298,10946567281289),(300,16654588274322),(306,16792832002101),(307,16792828323893),(317,4511425704498375309),(321,2182737021973579805),(322,28506688165),(323,8315216172445741),(326,24753130737703),(327,13010166950546),(328,32932973188),(331,16314619994253),(332,16798874430130),(333,28507736741),(339,24206461151824),(340,25549431974),(341,8811239547181722),(342,2365731645361940687001),(353,4472641304068108816),(354,8738255421866553),(357,3908494740427785),(375,49903779),(376,33460399240),(382,6413464223890973),(387,1737061320616889294348),(388,6766002680963725),(393,4258094783294110765),(396,8949358678801950),(398,8735636013989405),(399,603189996239213113677253764),(400,34156380737),(412,66968759),(414,34286694047),(415,32140283086),(417,32931145381),(420,8354875116201114),(433,11406618723912196),(434,11406963394220548),(435,620091114682075077899244092),(436,32805067465),(437,33206645393),(438,14665218624645),(439,1178105461404713112650906),(440,14872049166469),(442,8812203233879211),(443,15695473642116),(445,31865277069),(446,1182883607762180018735),(449,7297070828166278),(452,33887945262),(453,9023990740877365),(455,2143359758680082125372),(459,4439755275991616150),(460,317525544655058412269552094370),(461,8954181142512144),(463,22989052548),(464,34157429276),(465,21231862300),(466,8706510660405393),(468,15970888681608),(471,7335878509758284834),(472,2365441969121273094189),(478,16108059989642),(481,33887945244),(485,17488635036188),(489,4511425704496542861),(497,9293624184672774),(501,8318657665534097),(503,16245767637132),(506,34157429294),(509,64309909),(510,1182882868545022357039),(511,77968),(512,17557083487415),(515,1182790753762456314388623),(518,16383207118022),(519,14321487285390),(520,16383207117966),(521,16383207115918),(522,16383071587470),(525,7262018776375824),(528,14183645126737),(530,17549014684826),(533,14045642269201),(534,3912966614556169),(535,27836912270),(543,17556135574707),(545,8177301155289736),(548,34426707155),(550,4602202692574348450),(551,605636533943530016765972),(552,8881046566518837),(558,8601302889474189),(560,34013014681),(561,16796599290004),(562,16797136160916),(563,17626474305191),(564,4401786243832358924),(565,67239583),(566,25546276491),(567,63822540),(582,6836921314649226),(583,8811238468959898),(586,13238136261078581),(587,23380216818196),(588,4620282292405036565),(590,99886),(591,64087735),(592,25951285300),(596,33477200549),(599,17004902058137),(600,4620286970179121188),(601,17549418646681),(602,4313724856513952435),(610,7473267293364367),(620,6886012573481468463),(623,17488607773200),(626,8318176627595403),(633,34005150367),(638,33750894781),(641,34426672799),(642,199463),(643,4584534147896455184),(644,7011619336587609122),(645,62246604),(648,55390856),(657,11702210941977),(660,17143954774724),(662,17626477228734),(665,204595),(666,9024550044028596),(669,17625669029592),(691,17625670870741),(692,9024550047436468),(696,48349893192),(697,213845),(712,8425243860378778),(713,32936921749),(715,65885834),(722,5859050433226516532),(725,33886689996),(728,66181836),(729,17488083485212),(730,14045654598225),(734,34156380700),(737,34425115319),(741,66707150),(742,34426707134),(743,33858057),(746,8883743705385140),(749,3970287446398942866),(750,17212950832818),(759,104107),(763,4294053211837855791),(767,8599512928251925),(769,3393051811364493862),(770,34291970743),(772,32131618447),(773,17350658468020),(776,16383207119558),(785,66684558),(788,4511953607518947994),(789,33885641449),(796,33336389661),(797,2263985301751209994892),(800,34425137384),(804,16862759955090),(808,8918925657080994),(810,2365785690349556040866),(819,6849983638762711597),(820,3507191623460580272700),(821,8777570231616674),(836,30651271829),(840,2189945560035146934925),(843,3699591016882185),(844,2198555102073957932556),(845,8318039591262733),(846,66709231),(848,33336394286),(849,17626477227246),(850,17626477227198),(851,17626477223102),(852,17626476960958),(853,41759374),(857,34157429313),(862,4294124818075777071),(863,2198555244460176858632),(866,3908425483557385),(867,34290893502),(870,50412569),(874,2198555242810909416968),(875,34426711278),(877,25952086681),(878,17626207217340),(879,17626476964056),(881,13353362459780),(886,207625),(888,17626476957897),(889,33885641444),(890,1921854081697749949991),(891,207629),(892,199439),(894,207631),(895,7789308166874244),(896,8600958062096953),(897,17479206497820),(900,201509),(902,4403690527253647421),(905,9024343203475122),(907,12389946041485),(912,12393570708109),(913,24200687668),(914,16868131830452),(915,4511953607518925965),(916,8601235780072044),(919,42803341),(922,204601),(924,4403831274281687125),(925,61429391),(926,25811298449),(927,64828040),(928,27824829073),(929,222017),(932,201541),(935,33484826825),(936,208709),(938,2356526289790286267554),(940,4545197467452587037),(941,1154012533642957436501533),(942,4477021452532756),(943,215893),(944,33887214314),(945,50425496),(946,39919681),(947,1182883713315296285231),(948,208745),(949,25809723488),(950,9294250176156166),(951,25811255324),(952,220001),(953,67239607),(956,17626478009534),(957,11772274744966),(960,34154076905),(963,215929),(964,2198555244460713729548),(966,2198555242811446287884),(967,6624438944561169),(968,6765864145661969),(969,32140282060),(970,3843903803834835594),(971,7614145858209928),(972,17139119786120),(973,31869474987),(974,6413464358108700),(975,2328765853883132373140),(976,2310120247737570400922),(977,6836922120737924),(978,1211179749604359986244127),(979,14252498297486),(980,15695473642133),(981,2199348511588986419247),(982,32930613901),(984,213885),(987,27019522705),(988,52784793),(989,66092),(992,1792258112626897789572),(995,3681984076846471689),(996,16793230977077),(997,24199113355),(998,66707173),(1000,2365439574108043237900),(1001,3844293032159814285),(1004,9024618749833365),(1005,9019453372170293),(1006,31322360469),(1007,4403828994703911461),(1008,6344409482553373),(1009,4402209556885172277),(1011,17209454072986),(1012,17139791923348),(1013,7436841672275993),(1014,4473139872877788189),(1015,3284964924640218661),(1016,9018489146763829),(1017,2328566991812086310042),(1018,24444170791),(1022,4619543832922708517),(1023,53552781),(1024,9023988857634869),(1025,12599598592648),(1030,24442594855),(1031,503812127652751586157666825),(1032,33876400736),(1033,24199113351),(1034,12386852729396),(1036,13426109235776),(1037,8597929985077813),(1038,1210709359815559384955957),(1039,31859231381),(1040,2180468788219767463981),(1041,34142502545),(1042,2198555244323287889965),(1043,15146920528537),(1044,32140270796),(1046,7190825384819213),(1047,8915967357323404),(1049,27692703373),(1050,1894048284620626441),(1053,17419647444658),(1054,8880506338050093),(1055,12389946041481),(1056,1737062242570145390116),(1057,3807312189445138980),(1058,7436843795895821),(1059,28501420683),(1065,38609037),(1066,2179928144054429436436),(1067,9024343203475110),(1068,7755433906366629),(1069,8316453934667821),(1070,8597241712372266),(1071,17414663260825),(1072,14592735259277),(1073,16791480109621),(1074,28501420679),(1077,7471476963617412),(1078,8918855859934362),(1079,25807576080),(1080,62496963),(1083,53549703),(1086,19339434509),(1087,4402949392941738532),(1088,28491950096),(1095,9908635319836),(1097,27425319565),(1104,14595956746893),(1109,4256186977183603208),(1113,3392699689545527343),(1117,28507678796),(1119,8880500969331224),(1121,2310106995448637972),(1124,1182624552886484941218436),(1126,4584397540019192404),(1129,34426681503),(1134,8876374039215645),(1136,55624276),(1142,3699788614818142854),(1145,7187520407484941),(1147,10877030119952),(1152,73753),(1159,4584534145881129496),(1161,7469545284469276),(1165,33336422017),(1166,62490254),(1170,33327493240),(1172,108628),(1173,17626207196860),(1174,28494047261),(1176,39919647),(1178,17626478013678),(1179,17131724417160),(1180,8388270361223310),(1181,22279223282185),(1182,4620675452684843208),(1183,8707407369835161),(1184,29031207047),(1185,33311),(1186,3465180459479367737),(1187,55673428),(1188,55617565),(1189,4474338760936452153),(1190,17143954774676),(1191,1885177189232777915416),(1193,93238),(1194,49888918),(1195,4546042442144842297),(1196,1755833384619359358472),(1203,1192346509959135426065551),(1204,63823566),(1205,4186249528665739836),(1207,3392699551838138413),(1211,4584540746040000536),(1212,4510297601528113796),(1213,8954168253661720),(1216,4584540746845306910),(1219,12390749988892),(1231,34154075303),(1232,4511425017169654925),(1233,34272269471),(1235,34426666638),(1236,32931145365),(1246,4366182001142480526),(1252,3681346702626024476),(1254,9024341595752584),(1257,4548362410733382197),(1259,8915898636247692),(1260,28476211228),(1261,9024343341372057),(1265,1125660465450394721476141),(1267,30917873291),(1284,9024341597590152),(1285,14321488055943),(1286,15970888659592),(1288,66184941),(1289,8918854247750298),(1290,4547982818469323930),(1292,21231852561),(1293,300138674135202012154173146266),(1294,4548368741397228062),(1295,14320815146638),(1297,17003288286858),(1298,21381067406),(1300,33461973649),(1309,17625659050120),(1314,4294053208595132463),(1315,620148162032834503482875524),(1316,61158036),(1324,7507624618439313),(1325,37558916),(1326,34154061995),(1327,8950866228075053),(1328,31871062732),(1330,4511425704483954829),(1331,27419548298),(1332,2291222509005597346368),(1334,12939161532441),(1335,17625670341273),(1336,50405392),(1337,8811378326978195),(1338,2365440632115133732909),(1339,2364574882970855560741),(1341,4566455298993501326),(1342,13215362735133),(1350,17063668138513),(1352,7261750340919872),(1354,4620037651069671947),(1355,4566173758384342178),(1358,17075374771400),(1362,315039960048729654530997296188),(1363,83238055164820403734165703236328508),(1370,8954172011758132),(1374,22186109061),(1388,3591766132924431),(1396,2309813579994122501775),(1402,2309813013807095421572),(1403,34426683544),(1409,4403685648710821900),(1418,39879192),(1423,17350658451109),(1424,27017948308),(1425,20081805642249),(1426,17626462246541),(1427,34157461633),(1431,8388269809147015),(1434,17557354545304),(1435,10877030128669),(1437,49217),(1438,4618310318302437897),(1444,98400),(1445,50397777),(1449,1921853940830338829329),(1450,25811298440),(1451,17557489051864),(1452,16313948932749),(1453,13214848986254),(1460,4259255867573033508),(1462,38871176),(1463,8318859110013477),(1471,29970737288),(1472,28105085065),(1474,1211216607521379960780817),(1486,9293627272469001),(1490,619897339776818115637693961),(1499,20217631100425),(1514,4403832096503683125),(1536,62215821),(1548,8601229862164533),(1586,33065617046),(1597,34154073259),(1600,10384339718376452),(1601,16237696440345),(1609,17625670871253),(1612,66928281),(1619,4566420599288202402),(1629,33468265108),(1630,17626477220583),(1632,66974401),(1633,21380014731),(1634,196477),(1635,93855),(1649,34156413057),(1653,17350247147173),(1659,4257672570829038637),(1664,3753621256284446765),(1669,4492423457056567953),(1698,18156055965705),(1716,2198590285407066021390),(1718,16791486146613),(1722,7330603511881781),(1738,34558804151),(1741,16860746704530),(1743,4620286973400348729),(1849,9023997992301106),(1851,31863177917),(1866,2365583970761425308180),(1867,17418833472196),(1905,4566454199868529291),(1924,16654588274325),(1925,31588436629),(1926,8811378329066123),(1927,13449243308622391),(1930,16383207117454),(1931,2310106995455191572),(1932,27017948296),(1933,13833189533832),(1934,2291763998764915852450),(1935,17279518606498),(1937,32138435755),(1938,17209454042763),(1941,8739484307071497),(1942,8883521541429865),(1943,63788682),(1945,20217227660815),(1946,17626478013630),(1947,4545971523241130000),(1948,25952075418),(1949,33460399252),(1951,22183746186),(1952,34426678943),(1956,32140284620),(1957,16797136956100),(1958,33885115625),(1962,34289608370),(1963,14042972367501),(1964,8777913827689634),(1965,34022468244),(1966,50675350),(1967,64848543),(1969,1107159247668909791855770),(1970,66928278),(1971,50675353),(1972,3511010781704006969885),(1974,34291942071),(1975,8989020060222626),(1976,3500503712831706249),(1978,16452047937679),(1980,33885114084),(1981,28636426900),(1982,48053902),(1985,9024618898758332),(1986,49888921),(1987,34291970750),(1988,9024618900871373),(1989,34425137303),(1991,19364385929),(1993,17626208522421),(1994,17625667169945),(1995,51734693),(1997,64828052),(1998,3898336713567707784),(2001,28628559496),(2002,33468265096),(2003,25543128217),(2005,4313548934653516954),(2006,32125832838),(2008,13449243309407287),(2009,26267918594622),(2012,10877042236038),(2015,62740106),(2019,20036262538),(2020,34425131207),(2023,34426711230),(2025,34426711199),(2028,15695473642125),(2029,27425327757),(2030,4493762392988131464),(2031,29032788616),(2032,1197068533533461661705877),(2033,13769686417425),(2034,29031214225),(2035,17626477228782),(2036,34291970798),(2037,40183953),(2038,32125832847),(2039,2032968233056112547972),(2044,29039080072),(2045,34290130110),(2046,19364911748),(2048,17350658477748),(2049,8530729728574626),(2050,30648912525),(2054,61429389),(2055,3500820990655270020),(2059,31856872068),(2062,81048),(2063,50675347),(2065,49888915),(2066,17075375286452),(2067,5569595503295512),(2069,15969947823752),(2070,49888910),(2073,14175577119366),(2074,31856872077),(2076,15147331820165),(2077,16314218419850),(2079,4403268670215762066),(2080,8883537143519924),(2081,8989220301000326),(2086,14592727393421),(2087,34291942077),(2089,14252095644301),(2092,62740109),(2094,3429009824099616799),(2096,41496673),(2097,20426538520),(2099,31871047845),(2102,3897946999632505999),(2103,9024343484254936),(2104,34022468292),(2106,14183645102673),(2107,8315765919869461),(2108,11439870881041412),(2109,20079520533005),(2110,16455819415183),(2111,62215823),(2114,17556665624210),(2115,17625670865049),(2120,16930540694665),(2125,122591),(2126,39489129999),(2130,58531465),(2131,20218436406793),(2132,8738939655454749),(2135,17625670343397),(2136,2365785831087581267106),(2139,34156380718),(2141,29039080081),(2143,2365441265849369393197),(2149,4620004871875349005),(2151,4619543834538301989),(2153,8178604274946182),(2155,27690344069),(2156,58531461),(2158,50381343),(2159,25811272256),(2160,50412608),(2161,27418237575),(2163,62740111),(2164,6977933679333511),(2165,14321486209675),(2166,34425137317),(2167,34425138377),(2169,17140733544596),(2178,15969947824776),(2181,29987254920),(2183,8813096316015770),(2184,4294794424961043598),(2185,10947105727117),(2189,28360124552),(2195,27835835019),(2197,34426711233),(2198,34426684092),(2199,34426707137),(2201,9017388024492057),(2202,16317309627028),(2206,17350658479796),(2209,31856872085),(2210,4619544387520626741),(2211,10877042234505),(2212,1163910547654643625309334),(2214,17074301029576),(2215,17626477223095),(2218,3500503713100407434),(2219,16315023724741),(2220,28636426897),(2222,11497396838026),(2223,29043274376),(2224,24333586565),(2228,14044568524831),(2230,16317309628629),(2231,50347548),(2232,25786596893),(2233,98335),(2235,14594320924703),(2236,14592735267477),(2239,28367743155),(2240,4511425704498371204),(2241,24201998485),(2242,3898442266671648901),(2243,13216042483743),(2245,4475784625183890062),(2246,8390194910039181),(2247,16383207119502),(2248,8742591207155380),(2249,11407241090701833),(2250,2365440632115133700644),(2251,4259152724485021836),(2252,66181863),(2253,8883330581113012),(2254,30648912533),(2255,17625667194584),(2256,8950044011315728),(2259,14183081222673),(2260,3897948924718953110),(2261,17350251357876),(2262,12390349482628),(2263,17625670871193),(2265,17618139442847),(2268,18151609473545),(2270,28367202948),(2275,34559082176),(2276,7046784136519689),(2278,16386830994574),(2281,2364720687567690043964),(2282,10947106513543),(2283,34291942047),(2285,20080193718788),(2287,17625670849177),(2288,34426682551),(2289,34426684087),(2292,3840672102620681),(2293,16796195593360),(2295,52769430),(2296,2051558879628159169685),(2297,2365477294646656792623),(2298,34291970719),(2299,2143215012239865051183),(2302,34154062479),(2304,14114511200901),(2305,17625670300296),(2306,33460398227),(2307,3483512069511215146),(2310,14863981684881),(2315,34426712766),(2316,11439871954783236),(2317,20217633197577),(2318,37558921),(2319,17625667154580),(2320,16797136160921),(2322,9293629689696774),(2325,54889101),(2327,31994217006),(2328,33887215341),(2330,4277237836005866125)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26072,get4 s26072 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26072 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4802a081805e08aa0b2090877e1f3808a5a59c5a76b81ba658834e765408b0228c9a01782422758d1600487aa2d4802a081822a02d840a2ad867e217a0a68a6891224384863aa8bfa17898ca8c182e253689f63f242e30e99c5a6fc9d4a3f79cfd090c01200a820608aa0b23c990527a48a922a3925682988ea243a0de350a3ee0b881b908ac226123405f081848e08a821a017808a326820600a80121048a963c989d634587f67f595ed08ac2061238206022822a04182410c9d5f203e94010b8c7521c795a65858d82584422b08b81e6017808a326820627b801200a822a0b890521df89d61ec8d160c98d420f5816661c96a261b91a63668d2d11ae0f249d43d78fb841245987f61a58c6a7f594da4b04327017802a00482e22c48b922ae8206022a10e57b4323119834d0b8c22a017802a0048862067cf262a58411017c20600a80121038ab619f832283f880a01784ae35083d65a9819e10382e20d5846a2389fbd0b8cab68a6867e204881620283260b8895611a44af081805e103808a3268c3612b8d1631e860f538846a7ef835512bc01233fa35e045c46a538405f004802a2ad867e0c8880a83f840a29f808a326820627b8b123dd9e9212b92de68089d615593ae27d86961ac90927b7805e8a6a402045872d0c8c01200a8ab619f808a32682060c8848d179c97633f881e23a8dbd176cf1e0f543232ad8a7e2c49e9227587662178862345a29a02d8bf601780267f742fb83a9612589883258c4243469833905bc71e05b4207896808906ecdea716411709081b9022c116004802a2c482fa3c08b962e38f9a2ae808a08682122d68a164eb8c8e2548411022c02a0048b120be8b8e2ae8a3628c8b96204a3fa34e8f9a3c0811608ca1de2d68a1633f8bf62fe832241782067f7808a10443230c8841201f948d11aceca11a8f210bec2fa045801200a8b122e38aba3c0a10e173c48a1ff42fb00a80122c48b8e2af8b96173848d081df2e4178f2507bccde3f341170ec99c6004802a2c4848a3dd8f022e58b8e85b83b62af8a16045a3fa07b84060be820669181fe65842fb04a9e7d07bc02a67180120ec8f763c08b9685b848a0ed8b122e38abe28581168fea0fe07ba43a6808207081970a69241ef00a80123c08411067d01e4ac41171d989d6217881e1f082fa84d85da055848a3c781ee0599f7e5c781167b3819e4cb41ef420843e07b9aa5176d9e65ba999e059860d174c7c27ee8a923c945cf3d38a15166d92e10f9915076c0fa42440b71ad86ba50f402b02d801200a858e2a5a25e076458f83f923a2c783a27b78dad076c01200a83a22c780b683f923a076848e469841207cc1060ce41db29fa1627a6411b2c7811902dc1da02d848a59340b7076848a00a801283f923a02d8b1e0e881f267141db00a80122c781da0ec838b0728b590bec4063c741db00a801283f923a02d8b1e0e881f2004802a2c7a01a3dda0fe0eda16e0768d3107cc1ca07c411700b811507cc73232040b710380b60048a7e00a8b1e0e8a0fe2d6923a1218cd5046cca61ba40b70ec99c60048a7e00a8b1e0e8a0fe530923a27580b6046879a122a16e1088ca605194f621d8aee7b197c661f84825c8411b01e822e0ed40b7004980200ac0b6101811a00480b607c838a12280b60be802a046858e32087ea1fd8d7e3c494da07f82de283458f02d80921fa9ffa2fb402b0e2811a00480b62a5839a0be83227c98c827e483ce2f9848a006801e00a80a2163939a2d38b1a21e881a21081d676d807a062446b0df8ed50e2c11a02d801207c964e02d811a1238f7610182fa320a45e1fd8bfa4f194da1a59fd64af43237c9a0690bec40a02d41f32a589ee2249fd27f3897a2699429046c11a122811a07c821e02d84069178d7e2e7846907cc11a2fb848a917411b046848e89781f104ecb4e7b7411b02d809252d801248e8bee85b838a1c440b702d848a9178f762fb8212087821a6808b9e35f40b7123a25e00480b63dd81f20be859a3c4811a26f81561d0411b02d80123dd811a07c82fa1668f1235e81ca12b84862d389d6173879a17481fe35f840e8528c8233789aa04e83228a345d33eb8faa16345cf4389a0216389f6433459b072893a1fa84862d39062163c23233587310bec48e02d8f7641281f20be8f12163887a2bea1de320927e1ff458f68089f6149d1e64fc42fb465950a544951e0578d2a68f865a50c41f33dda16e3c483b6076c1562de411b0048bee85b81ca1498f7611f811a68040b7004858e07c818e02d87c2004848e07c8aea06387d21ea82fa0728b5a2c586aa203865a07642fb43884860be41f301ba16e11a89f607c91f9163cbee06385271fa8bee85b80121218b4e149954e32045272fb954a85b4267354826512bc00a42296e9065d27211f89762678195121cbe636e447f2d78b1a49c43d7472920a36091f90e2d26a3108c4a0bece5e54b818d0b8c40e1d3a29902dc4127e4a31a02d41f3082a43a35f41cb2a3a15d) (ReplayFast.packedGroup 6 0x6340c300a997202d803a7728012122800203e80c276e813a1df9d5e104820a0b380d26a28d2e6958dd676a830a39a9f2e6d384b61fd9b3e16741471df872a02b802a004976e0d38e3676a8dda1f38eda69540c38fe9eea202a3ae8cc867d00ec02a004a0fe72d848a71a80ae1029d5e701803a776a3e68538d8a38d9a56376812a0639f8e1f387c26d39daa76e872291240b700a9c6a65c9ace12280c276e81fa02d919611e84667649cb619794b904ec02a76e99720048f260638a926959daa1d48f8d02dc02a02d9acd030c0c2122802a6b39c6a65c80120519dca0569dda120813a05ac1962d8415b00a997271a848a03081467729ace6229886004819e1df87ba1ec816676a832272d414700a9ace02b801229f840a7579c0601880ca776847e120a14e1f087b238a8e366959daa3848dda07a8a7a0ee858603540cb29f8f262ada31619f40c3122802a6b39c6a65c80c276e81fa0329dca504a391032c48a00a9ace00480b66608f01030c012072802a757848a6b39c6a65c80c2772841232087f66d382ca0329dda11f848204ec77e1ec9749032c02a77299720048f26174877e1ec9a5676a81ea34b40c300a848a0048afa14b9a5607a803a02dddda120919500ecf020f98c5500ac02a0fe80c202d803a004a0fe3dd848e084821e4b7816a68040c3032868202d802a00e80c2004813a0eca3328f183ed04ed4222d88f7683f83fe0308c5a32081ca7e48ec29188a2a0fb853a30f8c8e2528c1e12d81461df82e2056904a4b78aaa16481d239b8ed22b88ad61ca8a6268087b26fb40cb02d803a004a0fe00a83fe030848a3dd813a7b6807a03283b605ba3667dc416f4b7815a4128c6a595967234a80761989519032deda01e848a83f83fe2e18c3e0729f92032887a0638b5e6808b1a206884104ecf76122802a02d803a004a0fe0ff80c27f683ee2b28ac6285926a032a16e0ed813a051e31a419413b1df82e24b7815a4128c6a59c81d22dc963630887b207f9a41032c9d612283fe0308c8e32088e23379e4a8ae81d630895d21aa40b70fc8029025cb122b08b8e1999fd9022c0fa4f2407b2c4933d00ec02a0fe807a022803a0eca25e0f1407b00a8012072808a48e803a0e7807a7bc820501ecc5a022923a00a83fe00e809600487ea26f8b6204e8daa3d582b21df807a1ec80b5022c02a0ff803a02580122c48ac219f8b8e02287120d483c62d68b622338a921d9885e051852e032870619981da05b9ca26af846e76041db6b0996607e9dad051c03a022809607b408b0048b120e2803b00e809600a839e004808a0ff848e051923a0769eda49a8ac631083ee54ba1c5076d80285b8daa3d5948a31a82b206341471238b122b08b922e39eda01b818e5059f59022c03a02585da3c7808902dd48a36a824231a81d1022c03a02583e60ed403b00e8096123403b0228c5a025802a00481ca0518c827e48be62fd86f600e8f3202d81da7f4882607d877e12192d60f5a34e584448776599620749dad0f5d2d647741f721099626af9db607d8189076c39e2c48ac219f889a2e3408b025802a00483fe0fc8f7600e80b601e941204e815a680a3920b8403b00e8de24e68c461ec81da065403b7e4839e21e88762d3879a20a8ac22e3808a7c3866600e41ef3c7835106ec83647e41470ff802904ec39e2c783fe1088bde05181ed025c02a00483fe0fe848a04e980206ea45e36a8f565228c6a02582b31df87ce0748241025c02a0ff813a08981ba0049802122a45e3d5948a31a83fa079839e2d88a160c98f5636a80b600481ca7e494120229fb28e682420be8095090c3d676841bb04e8226122802a0fe80122c48ac22e48b8e06e87aa505a0a60fb88ea0aca1760ce41bb00a80122d88f263268a8e0319256345a0a625f88ea88981730bb833904ecf76122802a0fe83fe0fc81e60e78012090923a91781ba121817221a87525048a9267183c604e9269121cb1e10d8bde05181ee67183c62d4858d07bc1ca3209eb22d68cfe07b8c8d05cc77e36a92de412815a31a81d20f587b21e89a022089e561ca960e32080e61fc82ba05c43d76ae847672741bb1228242917923a3dd802a0fe83fe0fc80120f58daa4b7815a3c68c6a06e870e2b88f0a376a3726a9843e6a541bb004802a0ff848a090923a0f58a162d8839e06e8a921bb8f528ab8ca20069eb60fba29e67143d72858b620e78b1e10d808a48d93cd06ec0122858b6212282423dd802a0fe83fe0fc839e4b7815a31a832648e808a7e48b1a8e681ba0be9a01090cf7600a83fa0ff83f20048b122b08b922e388ce4b7815a31a8242218885e1d99a022079f9279582e316698e5090c02a0fc8f760ff8ac20048b122e388ce05692de31a848a3c981ca0c9422b01986c9081c1ca32a403b00e9f59076c39e2c48ac23e68d3a29341bb4e69f92888408b6538c81017c1da402402b081805e00a80120f18b120e2405f081805e0228212123408b081805e0228222123408b081848e)) (q (ReplayFast.packedGroup 6 0x12b403300680320a445335598d765584177487817514bd0463e744af0da80fa17392bd121c01e108448368e8c666a0447f2ba8a6911dc072392446b01c8d2104ec0fa04e40971628095032d28e032446723090bd10bcc322b343db01c842d0f5c07218a43d31f396b10eecc9e41d426301c82610e7c0720f442930a482790adc8fa0ad438b25f8c750dfc07214c42d702082d50bcccba0bc406b01a85350decad280041fb2be941100acd5a00a40731888071065c19607e434f0da940d0d1c63a52643230a6a3510b8d00e03e90950acc7ca1e9403b8b08051001cc963589f0a663862e00e80d60dc8f7a4ef80064ec428f56a883e571403b00e91cd075c1d60d2835a45441d74ce837245e41d359b930a0d6912106cda0a1169b9d01cc0721869691047d46603e932901cc61a047861a01ca2e6663946a03e932d069d62a4af4073069807235981b24a98c967878f8a3a1863617d838203e8682404901649181d20c983860d794e2685932d074c5761a641b301c80fa069940901cc61a06ca1be426909e0749a1601c41b3186a1be18681a60ec81b226d832657e92be309893632580727c28e823db862e548828d069c1d659d81a607580fa1d141a706981d60ac86820e1945253842b307580fa090c38249141fb4cd835a45341d718681d507de30e40b41d7578a1be64c81d507bc3fe42b41db813837e0da9119075c61a578861a074d2be06cc36a4ee41ab4ef93f60d79331069c1a664c81aa06c92864cb41b31868ede06ac1a664c861a03ea1c1069c61a59a419f4479305065c34a3ac418b0d28fd9061cc2a0d1416f025850d05ac58a143415b7be937904ec13a48a856648b41470578fa104ec57215f936d049d40e03e95fd047d5f603e9405037d25a4fb40d77d99f6255f40d32cf9479032d46203e9325030d16203e911902dd45a03e931902ad1b603e9131025d28a4a5407b4e1940e15b93a101bc8823f940073d88005018c9c2227403b47491023259f666628005004d8e24559929001c9c2334400300e802a65c800203e801200181e60189ace01e806e76e9fc6080875269587ce061406f00a801265c800601b967901ec02a65c800601e820a76e407b00a840a70199720189ace0ff9c6a004a0fe72d806e6958d8a776880a030406300a813a004400700e802a00080fa004800683f9cb601883f20254063001803a00a997200080fa71a80ae0189dba02a9dca1ca91ca00a801283f9cb600e997200080fa084807a6959c061f1830a3759b4e7578e6a1fda2860b39b3e12d859d02ac01200aa0fe72d800203e840a025dc06472807b00080fa08494ee531406300a800600e800203e821e472400700e802a65c800203e9ace0019c6a0ff9dca0189dda01e9dba1ca87f25699e2a570407b00a800671a83fe77283f27019972757803a00080fa004806e0259a5672d94c605882ce34b9daa2a487b23cd406300a800671a83fe77283f270199720189d5e6b380aa0048b122b0807a2e487ee2339cb6049809676e872a0378dca3738df238481b28ed964611b84ea12f9dde7649b4e743854a4d4409700a8012000806e695803a025400700a99726b380aa02d9dca0329dda84e80d61208e3676e8dda37e872a1fc800603740cb00a9ace00e99720329dba0349cb682c822e12340d31ca8aae02a802a0048466799906a0518e3669581a63769c0601880dd032c02a6b3803a00080fa6229886004806e695952a056846672d8166531848e1ee81623cd905256d8a923e688660d2a3a64d3945902dc02a65c9ace02a840a7579c0601880d276e80b6776a13a38d8dda0de40b700a9ace034988a62180122c48ab602d9cb60598c560328f021798b9102dc02a0349dba65c840a70180620048a7e02a803a00084660259a563c987ce76a872202d80dd034c02a1029c060048a7e00e9972000988a621806e0359a56776809672d81661ee8f35025c0fa10f94c500ec03a00a997212283fe772811e05a809677680d259e40970049fda01e80968f0416b00a8012047a0fe72d803a0fc9c060ff9dca122816a77680d2695843e460416b047802a00e9d5e0ff9dca12299720048b1283e9fda01e9dba7b6872a9188b5a3209b3e2a48752478411f00a99720049ace047813b07e81ea76e806e695411f00a9ace65c803a0fc9c0601883fe772848a0479dda04e9cb62f7a25e05a8822062416b00a99726b380aa004816a1df87b276aa3a611a413b11d9195047c02a6b3803a0ff9dca0fc9c06298848a65c80122c48ac201e8b922339cb6047813a465941611b83ee1999d91047c06200a801201b9a5610fa0f63878dee376811d056c02a65c81ea02b80125db906a38d870e8e98dfa1ec81b21fb886d035c02a004800201b9a5601681ea54a848202ba14e38d8dda37e81aa03540c32ad867d02dc0123728dce2828e920f689fe1b1877e3c9403b00a9c6a65c801202da0fe1229cb600e9dca0309dda8f980d2695952a43e8595034c02a00486ce) (ReplayFast.packedGroup 6 0x5b87621af853206e811202a4433122818e1a9861e73b816e1ad86be1a6853210c86cb89589be1d081560dc902269844330b8848a18786a61ac86b61af869a14c818e1a79cee01c802605b88ee2418e7e03c840e371843267b850e21284be26f874205599cd10cc2e201c8026371a37a2f785c226a89da22b826a22c80522a98c8210c86c70db83b11a6c69a245a3dd1afc6b212280721aec27a80f81d91adc48a1a9861e21e869a2459ebe8f781d91acc48a1a9861e0918fb619f869a7cd9ebe076469b895a1de0ec467f21e85326ba424712286a61a7861e091867e66381da0b79f360a8a12119fc2e201c802612c9b362878a3a2ec90020db83b28d787fd091dcee05b848a06386a6187a03e09181da0b79f368f79e76895970214c83b21d8466f13b85026ce466b6c3843e66d462b18a9ad5195c5de6e6462b6bb844e66845df70b844e67644bb12e84d213aa0ee1109c7112ed0aa1109b0612f9b010d4c35229689bd0fad7965e689a90e9dbb270684c66f4437701c903e55ea02d07dcfb26b641bb07d81ba20e884658941f758c8836214961d035dc9675e844e68e405f020a309012c43e6f94027009862a012805e00e8ff1017c02618a81f6012c026017404324c9d2a6be4027035861e0b880d62928a4201280260108a261a783ea4a98a26035869e290848a2d6816e0e8839a0dd8e5e143437705b8e5e0e8839a0e999ee14f8625035c5de19a83a20e683a61a88376035865613784ba6f040d703590110ddc39a0e9802a7019d0e12f8375115c6a2115466b3fb907200e8fc1199d56a5554663555826f09b937d196c2e20e8a01d070c70a070a1d100dc03603b82de00bc2e200b8031195c16e6f9837610e9c950b8c2e219686550b8c2e2196d01609290d1195c65603e9015195cff600e9031194d0b605b464f6f284fa758416f535816e4d2803a507416f0d2934905ac16a05b445785f845670c844a6e7445710e8456733464756d80fa4f4463b8b8946918dd98e1d1462f426862b03e9011078c1e208b462327c8355186c562168855d185c03a0d946075b796d1180d35e4f086524c545fb86797b9174d7ba865970d0f8c48a076430f12283e20929ece0c3419f291990611294d9018c48a663824a06781da36d81da174928e09280621998d8e32ca3c6259880217e83fa0fc86a60b7824e4239f8e24b9f7e42d8ebe4c38b3a3da8ccd17ecbca2f59381018c5d24a3892232f824a4c381d62f58606018824e65d82de3058d961019001174d98e17445e77cb90b1174e0c28ac85d1051ccbe2ef85da1b48b6206381464f68bce4dd45db79b9149174c30e253a1760dc91ed167dc3a781845a6a0428f1979d624c3856e0a3459b07486460a3459719493650aac9ce910404f008804e08f82a915dca7e78e453314c8b6a47e43470d18575164d12a00e91ad152d2e21529245163c3724c4458b454824a48143af16283420eb458b451834a47e45332159612213962512bc53212b45872bea3be044895e320891622d926d15cc19615c93f915fc1128f790d60b7454f2baa33d03cc0f24a04347153915a192834515dd1b245e8646467457346e949d156c372525454f193834514bc8ea8af44af557902a55643e366381d90ebc35a4fc41a3446912a448915244e81a26b4436f7b79f9d0d1d18a194915d062c36e06283450dbd3f6452835a4cc430f4cb835a45141db49881d90bdc37245b428f0a385fa4e5428f0d28f39076c1da0db932909dc656156424b0dc8249035c0d600a419b06694a909bc03a0d29441092c48a0d2803a45b419b35894ad035c6023dd40ab2558f2d00ec00664c84ad001c54a00180fa57e40070dc800635a8d2615280fa8d0858657c40070dc854a12b80fa02a854a03e909a00184ae15280fa09d8039001cd2615280fa42684ae001858a0668e82035419b15280fa473998e15d40d712b8f6e15284ae26e80fa3559f0a663819a18b91c203585720f89532061956d001c54a12b80fa00180ab3a091c9001c4ae00182f615280fa02a8f6e47240ab09d84ae09289e60bf854a26e80fa035828e309826e3e091be02a86fa463428f03e89ba15289e60358c2612b828e0c386fa7f590dd0c3c276092829a46f99868aa428f7f591b5035d57e57195aa1fe9501001c37203e854a14b84ae001803b52c91c9001c54a16383ae12b829a03e852e001960247595de0bf9986663a3aa561818654f824a7b88039001c00615284ae03e91c20358f6e47440d715284ae03e80d63de8ae63d88c9615284ae03e857d001c54a12b80fa0a38e82474854a03e84ae3a091ce440854a12b80fa0019f0a0c3862e3ae428f15289ba03e828e049950656b8ece572428f03e854a12b8c96035828e47040d77c2998e18b80d50a3c0fa3de8f862b98f623b8854e7b4828d15fded215f458f0dc858b15280fa472858751484ad0bdc0fa12b854a472895a41182f515fcf6e473457744080fa468818646a457303e95360619571152dece))) (q (q (ReplayFast.packedGroup 6 0xca08223282aa0238f96122818100cc2e201e87c28c787ce27388821a786a6008a332508807200981ca2528a5287989fa81c82ae00c898e635989262b972e17c831a1fc9352521806251f40330b8808e273802618f94ca7868031008d42201c80228cd8d5a02a81ca06587422528145066e05a247831e4aa41470b8869e01c802612289be0d881460c88101051c9be0d08559008cd5a02a81ca06587ea35680aa32081ca0658146008819a1029ad9066cd5a02a81ca2d68b1e2c5819605182e240f9f1601c802606e88ee08c85aa0c081f9008c2e235680aa066a332508807a01c802616d80221b79e1209d8281008c2e201e80aa4a681ee356819a0728b5a2c68b162c48196051942205b807200985a216d87424a3825e00882061f482b63f38c85008cc8280b83f600890ae12c420708184726b98fc613b9b55081d9b210f9af107bc2e235680aa0668c820728b5a2c78b1606581468cc942201e8072009874208186de4a3825e08c85a207b9e1212c9b066c3802213ba02e6b542331a785f1081c2e27c5807200985aa16d830242e903e06e88ee07ec33e0278dc603c827906ed9268d78281066c8e62418c85059c16672484be71f416713b84d671c40ab05980aa08c83b227b8072508a08206e8d5a01e816e895a25e3b98cb2197878623b891623e8b122d68a920cf9e1216d88c6393928e092825e07e8669059c1ba08c83b227b8072508a082356807a895a25e16c88fa6b68166273842d02ac2320ec81ba8cc819a0da8d5a895a25e02a88fa15b82050dac2320ec8072508a08206e8d5a895a25e3b98cb2197878623b89162c48b5a2a4833e78488c64a3824a09781fa6bd433f01c85f26b6897e0c09e960a2849a0a042330ec8d5a2a58b5a2c4a25d066c3b201c942282081ba3569be2066869e08c9bde25f89a62c48d4a2d688ee245a2da4aa928e50e87860d281f908cd77a0ec8072508a082356a332066869e6f78c56258820623580728958ee6212924a7849f35081c9ee01e9f7e0598a068959e461ee818a243a1d5066c3d61a9869e0669bca6e18b1e83f85be3b09e9a6a483322588c820c694a5066cb6e8cc86a61a79be66f284720b8807200987ea0818711065c2e28cc8b5a2908b1232a40d31a8869e05b80d2065843a53b4197701844667740d31a8869e05b9a0a6e78452903408703494a901ec07a122920101ec07a06683f202186a61028c82101869e08c815605b861e16c85be408917e1549f4e39f848a06592a5066c0861a9807a1028c82101869e08c815605b861e408830e4a9819a45f9ece39f848a065c196062a2560348f4a52f419b05b861e08c90220c392a602186a601c807a1028c82101815673b82be0da856a1e1a2667ab80d5021c2e201e87f6148801e01c8026008891a0218232055816e187902245f830e4a9856a06686a6899419b0b8807a1fd852200780720098022246816e08c861e45f90222a78d5a10c819a1d042330b8807a73b8072009833e35682322a787f6148801e0088086246861e0de84330b88026197a42e89e836d0ded906040423308c815673b837a16882450dec61e08c833e356815601c807a7cb9cee091840616e85b60b79906040924627ba3c67e7a25e235a2fe23b925e231928e09292ce3ad92e908cc2e20cf8d5a01e80720098d127858a1e08c861e0ec865e8f18cb27e7a25e78488ee0de85f21019f7e39f8f9510bd08e7df437b026897e0c085e60a24247091837a73a84da75d437b09184f21309d310cfc15601e9cee1a99d7a187833e6da84f21309e0674d868616d963e1229e7265d81d90cfc0721fd8d123ee9e062879e0232084c63199d36784830e0d993f5066c03a0cf8199091db666c784c66ce41fb22893a506ec07212b407b01e815701c8661051c07219941137bd8c15040d2f64b840ab8f192a501ec6a61879cee01c816e122818e02a8102044815606e887201e82463ed407b1a9809e51d82e202789ea12286a61a7861e01c802605b81fa076828281682fe6639eba1858882201a0562bb8af678f89aa22c871616785b2051807a14341fb05b9ece09c818a4a38c162f4859d06ec1561d881fa06e86fe1b68c164008282255805d055c87a14c8761040c0aa1228082040842d044c6a601c861e12280aa044837a0ec847e006815621e8b862bea1a5055c61e73b86a6122818e02a81120de83b205b815607e809e10bc24619f437b23581d9055c3b226f87423cc815614c9a2a69898ea0b3917d044c48a06386a61879cee05b80fe1a68e7e1ad85321b240ab0b886a61a7861e01c80261ac80aa08f827a0a2894e044837a7848a1e28e842e1b1437b3b99ff20ec840e7ca41131ac807202a823e09e848a063816e73b85b214386a6187a32a13b859e4d4830e3dc902221e853277d40ab1ac848a1a9861e01c84321c58b2602a887221e86ba0b889ea0de8026044857e03d9f46882858622c8dc60148af689e87767b140ab1ac86a610c87162c9848a0639cee) (ReplayFast.packedGroup 6 0x2a58de50cfc31e0ca430327c94e60e680520cf80a21f6402b00a98850bdc43e64d426f0a3a2d219141a709b925e15281a509be0c603d4243349800700180ba09083ae4cb424302e9ece173400702e80060eb80b9001c0f600182f502ec0ba4ee863a02e93ba00180f502ec38653880f603e862e0d7932e02e93e60da824102ec0fa0e1847a03d826e0d7932e13394e235c83824918e824da8f6e02e426f0e194e209b80f603e862e0e092460c0874511ec0fa18d80f509bc0f603e838249180f603e84de0d7932e66380fa0e180f60d7932e500826e1338d72538862e4a9936a11e8f7e3c3892a11f44df0e180f653880fa0e0835e49194524cb44cf57e80fa50244af7e3839e42389ce786449b084a0590d6c4865a482e60d6834a0b944870b983af12283ad0b9c2e6121849a525946a0bdc48a0bd449b00e9ece5a444870b993ba7b3932d0b9c0fa0b9940a64c932d11fc36a4f942e734980fa1a090124cb83864518da225682e511ecc2e03e89b23a093dd0e1c0fa0e193f1115c2227c741b705f81b5059c1666e09b9a1319b85114c43e00c443b12e84c218a417705d92ed0dbcb2a06842e30b8836d0c8c2e20c840470b880450fdc2e2464437b0b88fa50ddc2e250d436b0b894b10b9c2e20b9433f0b891d90a4c2e20a4431f0b88f450c0c2e268542b70b895e90abc2e2335429f0b88dc506dc2e206d429b0b882ad0a5c2e2801422f0b88f29078c2e265341cf0b89edd06cc2e278f41a30b88a4d014c2e201440d305b86a6031d4ea8ca844206c40bb4f293f2500940a4f789ae38186f9021cd5a0684083340802101dc2e2088817e07340631878021006c01a0208cf6339891623c8c8601d806267180c6352926a7e98f9216880ba0219e9210440870b889162ee84b6009952e2ad8411018c01a33d8ce624288fe12d87164009be616d85b27849c96237816e3938061020c2060064077006820624588f20068cf632180764008f927e799c501dc2e200684b624588f233d8c86025829a3428ce601d802602e80821c58bba671926a0318b121048ab615d408312d80960a680ba0a7890a78485b68f888de1e6876e1d987aa078407712d891623c801a01d8c86025829a0d5407733d8205006c4b613284ce78480860278302006829a0a088f274b9e962738b55006c086133801a03483560c78302027808202384b61329e1228e8a2e287890a05b8b5e50893ae869836a8a68d8601da1ae08b4077275835612d84ce132879a087a3e20ff85d617282b601d868a18e860101dc29601d42b712d82b60cf8c060c6847a18c942d0dac91223c9f390cfda926ad84fa6ac431f0c084ce12d84ca0c79e11034c30213384b61329e12034831f36e9421034c4ce021808e00784b61329e1228e8d5a0c78436034431f13384b6021808e23c809e1329e120c0942274b8cf20a0928e0a68cb67f08d92356824e12185ea26887da20b848a0629e2e03d4303133808612d84ca0238652784801e79742b70a59d41021c4b613384ca08f827a13384b61329e1208f830202188f20a29d2e0aa8b550a3d45e03e931d021c2e20c0833e12d802613384ca7848cb60ad823e0a780520c789ce23c9d2e25d98320a6891624490220218d5a8d783c6068e2560ec40870b8983212d802613384ca08f80527848cb6068813217a828e86e808605b435b0d793b90a3c45605b41a313384b61329e1260c823e19485c6196816e021834a0d7835a41e828e34e882a12281a10a3c65205b80860d7907a0d6834a1718d8e122818a16685da0a3433f0b884b600984ce132823e0a7908e01443030b884b600984ce132823e0a780527848cb60ad830237f831f0b8890a23f89aa57a814a194430313384b61329e1232d82b624288fe31484ce12d84ca2379e110adc2e200985ca371829e4bc429719384e61379c0d09dd522578423304182ea0a582a26cd420700883d506ec1ba61a41fb07b977a61784d660541ef07b90865eb41ef12f84ee60d41cb61a97ba12f984106ed7ba13b98dd065c95a3224147811998e12c934500cc03268d84d6683403312f84ee686402300883761734023508807200ca3361a9802205587164009e120c380f70d993f101bdc3a10f9a81018c43e68e40331a98022508807a05b807222089ce00c806e89a80622d689fa7cb8b1e17e8c5203d8f3e16d8fb606589163239492051419716d9e761a98fb601c82fe391414701c894103dc0727cb86a625388a6400894101bc03201e89ce1a786a6008816e40f848a03d806e23c894e0cb81d901be2da01b8b5a2c785f903dc2e2122803201e89ce1a7807200989a2269823a066830605187da07682aa2538272014a4620b88072009902603d829e836965d051c2e208e89ce00988b622a809e81f80f201440ab69c9c2a10f9cc500cd42201e80721f3806202394b66008031018c9ce3f4a082232403301e87ce1ea87c227386a68cc80322c4a4627a588ea23b881e8958b8900cc07201e87ce2739422)) (q (ReplayFast.packedGroup 6 0x12ac88245d93ee4ec8b3e17f98750f2c99625c8d1e22083ca139928e12a9175139c1ae39c845e5b288965bb44ab22080fa05895da18296e90f2d75a5c1831662043c30f0975a138985d0f0c4e613f973d0c3d75263184da60b430310288f623884061d541bf266899626488fe25c81160ce886a661832a06f83010c2d28e4ad80fa48f40a3288888a22383ca02480a202683c212a860e18b975a5b0985e5c182c20c2922a1309836490830e12c462f220928e18b8bfe22582c613c96ee0c2922918bc8fa23896ca5cf968607f82ce0d1848a102975e31f8e02443460f220888a23e88e28d58c1a36486031028c8d12aca2212a899a26088f623e88fe23880565ad44ab238860d04ac99a23f8356045832a12aa23604a9f8d0a5d40e4e8857a49340330a5803267045eb5ed97ba26a45db25885d670e8c6a70945d73198c6270a402f6e8977600b45731228571166ce7e07645972d883e600141ef07b83550d9ca8e8208baa3938b55074c1d20d9932a16593fd163cef620a419b2f788da2cb8199161dd521139a1d121c72649d806690c43471228485074c30e074859a0758346192858d160c1c628e87790edc8fe23d888e0ed448712187fd120c48269b9a2e3189a71120c4823179605159c07e02382dd108c422007a02d14ccd867f496ae29d8b8207843a332b8585051c0fa53e404f19d814500fc03e013426735682650d3c5820d342b31a08531034c0d219441c30e882b103bc0ee070440340e81550a4c0260a443b703380510b6c99626482da38698710dbd82e13097510d3c0fa159939d0c8d67e5a089a90b6d8b662c89a9097c25e46695cd0accab60db428f30f819507cc58215b81f1080c5da13d41f712b818d07cd57600e938907bd1c600e912d07ac4b60ce998e185813904fc2da12284b6009832207b8bce15c402f00b857e6ef90366b684b6009813e1a786a61c58c6207a81ee1879bbe40d86a61c58c621759bb633092fa0d3966107bc48a0b6832206241eb40d86a61a79baa3898c821008fea6dc413f6b6802e12d848e086810604f82a641f413f00b81f2123411b579803a4ef402f15f813e0e9802e046990e6ef90361a9871608282ce31889f6441a40647f411b00b857e04f83a6643816e6b6903612d83d632981ea275811a12b99ee2f787e107ac18e0a58202416914500bd03600b807a05b83d6329857e04f83a66b681ee1809bb607d8cfa13d81ea67b41f740d83d63299ada12d8716179869627d82961e295b500bc48a15f813e0e9990e05b9ada07b903612d80260f589d632981ea0469bb667b81f6431802e0a741f72ce99ee08482b26a39bae0b3a3d107ad0360f58ca607b863104fc28e12d9ada05b85ea04f857e6439a8e0a581ea40d81f617583d667b869e1a985c20d4871507dd90e6a3829607a848e40d84b61a9a09e1c583b690181f50a3c4b640d9ada05b85ea0a3863618b99ed18dc1ee40d863612283d518dc9d6170863316982f316f82f118bc5d618781190a3c4b640d9ada05b85ea0a5813e15f862e01e85a68169baa82e828e1a281624c54603180903518bd03667b860301e811917ac2267e3818e4238f961ed82a904fc57e643816e15f85ea873813e40d9ada0879f8e0a5848e1a9861e897871607f89bd17adada12d821e17a9bba18090c67fe460305990360a599ee1758cf604687161a7a09e6ea847234a81fe46745eb087880a8f5898903ac03a03a457f05b818315f90c640d9ada12f84ee12d802652d85ea1a7829a12281821cf818e076908e05989ce91084421f39d3117ac4ee12f90366b6857e43194b66ab81ee12d83d6329811a3ef84421799c7e33e813216f912682c87a611589aa1e79d3a74699462169d1d179cd0e7c485db274914115fc4be13b81ee40d8296114845a71f9d321758b1e3398d0a1ba44cb13284ee12f9839132d7b213197750a5c03215f411b13281fa1758cf61c585da0a5800629f84ca3398cf612d80267aa997a068811a2c49fd10a5cd0a33d84b60098c5a67189ee49e9eaa0a586922c485aa3bc45db13285d633d87161769ce631a8c6212f9c25176c4ca1758cf6320811b1328cf61c599c627b8d0a07e811a14c93be4d1a151175c4ca0f5802213245cb61884d65df45c76cd9352902459f0a78849161c9ee2c89fcd15fd9be13199d915dc716055455b6b68155010c1563408cf6010454b6e79b121409cd514cc0f63608325133c7ba3d040430109bc21339d3d146dde670485026d644fb7079b5e1349d21137dc1e77e85026d744cf1409b2511fc2764a180f651c883e52040bb13380ba11f869e1a981da7cd9f9e00144cf11f80ba0d5447f12280ba39e43335139316061946d02ec0ba11f818e05580720bf848e1a786a67ae9ebe187833223588f252d8c8e02486e230583b2400447f11f84ce02ec212122a05a19d80b9133c40e5b6447f10382de80e447b7229d721139a2d0ebca56146413b04e92324dc856a4e242f30bc86e90e1c406000436b) (ReplayFast.packedGroup 6 0x161408738e8ed21c983ad016c50e7239a320e484460489d520558406037801275a872601686ae297808675d87f60fc9b3a71380ae0288e2a0548e920948229028c0ae2ab839290d976e14e841e1a19cea005c4921258015021c44675480de75a8a5e1c9844675481561ab83920fc9c4e2ab806a2b78bd22f0822a3a38a0a284841e5db406b1c98efe3c28e923769276057973900ad0f200a90f60d2910500ec3461aa402b441803a43c4003220802a4a38406288800226688fe021861201a40870008092220888e0a18512021406b000816e024806a00a80ba28888820c2873e067400326688fe23888f623e89820008882142806a00a899225c87e645d80a221e80560ca97022888339028cd365bb96fa1e096f101ac0a201a973e101969e0b0840688d802a2208309028c40601aa23600a888202896860b18309028c06a101a23600a88820b3830901ac0a2101802a220800214288fa23f88e28a187f610283f212d8512322855e3698cbe02c80be01a97ce406982901ac8fa23f855e00a8882000850a01a8c6660d98a25f58726150958d02fd84a5a7981661798522e98a722d2822902cc02a22088fa23887f61028c8a4a493e9028c02a22088fa23f80b202f99c602898668a187f610283f214498da62f97da157983e319854256640bf23e88e218040a3101a23602c80a20e1802a22099c6619975e02f868e4ad40b3028802a220899623f897223888920da8d1612392921fda41a4ec92264f840a31018a96028402b00a8a9610180b2028c07202883cd02fd8660b296c502cc02a10180b288d899a23f80ce02fa0fe0ca833a26688fe00a80ce02fa0fe0ca840602ca2360f840cf10180b288d899a23f809252d832a80e40bf02c802a05b8a962208002142899a265888a23e88e200285ee02f99d61458c1a33a860102fc1ae11196ee04396c902cc09a10188822238a2209f402b220888e02c80ce02c8882000850a264897204981be145802a0498882000850a02c81be14581ae038839a024816e112800a0fc813210183b608480bd06fc882000850a04981be02c99d62a7888a306888e12c8c0a00141bf06b83c2198412702c888a22388fa23f807216884b20fc8561043c8965c140e302c8882000850a222888e23e88fe61580e239c851612c810e0fc8619043d75261d84e219840e3220888e033c09a144828902cc0e2615982e02c81560db84c61fd98c502cc0e260b98562208002142989e264897203387e623e88fe61d810e00283f215797d215080b20c593924e340b30fc97d206f9856150816e0e58882000850a62786ae1fd812629c8ba61278e5a2998e321d780b22c08e765c941bf2228ab22ab98c262c8a8a07040b35f480b20f7410f266899610540e30fc888222388fe238825602684060438072038410f05b840609588fa23f855e2648972220800214280ce1f9899a265810e06f824a1fd8542347825a117986e62096a21e384c6562959654987260df82d9096c882000850a5bb84aa56586c25644257101899225c8882000850a03387e605ba23623e88fe1578882000850a0958156102829661296e65a7973e614878e1c9825a4b242970a5856a0c883025b8432313085425cd4303220800214298225a6982a1e387264b24297220800214282960c0825a130929e6084303220800214297465d396861e387265624297220800214296ee5b2825a4a7425788d88fa23f855e2668996264897204381be09285420958fd611796ca0b28321095c882000850a48b92a24a781625bb424b5b9845e61141bf607845e5b8410f5f0845e5b540cf0e6899a2658092021840602e85ee0fc813252d83b5021c0920e6899a265888e23d88fe0e785ee0fc8132014840652d80cd01ad69e31996c100ac7e60f240030c0888214d8002102810e12340030c0816e7cb807200a8cbe2208aa222288f623e88e201a84061028346221a1de0008086303812633298cd049d70611798c500ac02a0c080df01c9f2d00ac40a23d88e200a84061d6402b00a88820c08aa222288fa23f88e21ce80de3078c0e14a8c8e49b8125037c8820c085361ce87b226588fe7c180de14a9e36049c30222085360d181bd037df2e0c0402b00a80de0c084a67cb40df102802a8bf85120c0888223d88fa23f88e2322964204980de6179852092806a0d198567969865092c8820c081be14d410f23d88e221a810d049c302220899623d8972238806a34740df22082960378256049824a59842574ab84e609284fe09592e913fd75a319974d139d58215e92c500ac302265888223d88fa23f8972238802a7cb8e9e01a837e0fc8d1e615982e394855e13f97d100ac02a611816e0c09f2e117837e10188865b9402b26589722ce8d1e0c088fa23f816e7cb8e9e0df84060fc888615784e6117802a0d18da5139d7065b896f613996d513fc54256844e71508c6656843175be98760c5975112ad6ea33297050f2c16e265897234783ca12a81ae39c84e61179705)))) (q (q (q (ReplayFast.packedGroup 6 0xf86a6016802e065405b33d803e1a980720168ec60ce861604e9bd9016c03e016802f168802d046c6a633b805204f8119016c1061a99f0a00f823e33d81261899b960149c22646a2e6051846e6a6821e005941a0164147051930908fc03e16c802d065c3567c2811504fc10639f8195049c03e33d8cee049813e0559c2e6bb84f26f6413f33d8156049866e04f423301c8026045833a16881b504fccee33d81560499b6613a9d75049c03e1a98cf63368cfa33b805204f802f0558cf633b97aa049857e00b9c2d04fc08e0e78072430804e39085b616888aa7c287a6623835624098b652da456088972a62a875a5ae831a016c72a02d404f01c90c29108e4100fc6a63368cfa101800200f85a616f819a2f781220ce8fce885403f1a9823e0fc840608c813e01c8cf633b80260148d5a01681f27f5846639f824e8ce809a08d8292065803e4948a1e368804e054423f1a9848d08cc6a63368cfa08c812a79f835627c9e1908cccee01c8cf61a9813e08ca00a28780923368cfa055823e09581923ff8ec60ce84b227c830e7864067019872602b990290d4257024810688d96fe8c0423f0248072009817a08f8e7908cc07208d82327e3423f0c7825908cc07208d94ce1df9f2e08c9d7677a81f207982be0418d2e664423301c809208d829208f9f2e055823275a84c674542373e584664234233024807253382921df823608f8232095833a096deca001425707982be0418d2e65442331df81e605584c607c82be0418d2e65041f301c8ec60ce80968fa800504fccee33d805207c8cee33d805277f815601ca33a2879d72131813e74941f377f81566d884f275c411b04680fa096411b87099323684077190811a66381f1011c046239890a7f28339011c07605b83d63388d063408a820148072095827e10399c648d997a49e816a255823209a8b9a36b85aa1b5804508cc50e055807208c843a67b426b01c828e09a82720a4428f3388d0634080720098c1a81292d20b8886616a804509fc3d63388d0601c8a8207b8121095c3d63388d0601c8a8207b812201d81c30f58ce23418d022a0805201c822608899c665e927a0ce80267f58036159829e011407705b83d63388d0634080722a081ee0148026068814a07082220ff96aa0cea2e609394ce023829239f837a00f8075052c30678689aa05280c507bc8828c841c304880c5068c15607298d25ee85b23fe411f4a18d82047405f7d592d22208c19011c29606889ee009805e1d3a37a2c994267d58045068c9ee244890e23d86fe8a49269067c07208f85a28428d4903ac0f603a93b9056c656067843e1169cc902fc0b203e80bd03bc8fa048407705480c9014c0760148bae0f640530a38346369807601c80ee06881ee7848a2e08f828e0d1815a3688afe01c829607083fe01441ef06880ee33d80760a3840a0d1807205b85b21688da207b94920ce41ef64c849a05a41a30d1848d03bc28e0d18da233e807605689ee31386722ad81a101dc16e05580ee33b840a0a8816609481fa6b68cda33e8cf60a3834635680720098da24d1833a123840e0ff827e01d8126143844208990c613d81ee6f49e320fd847d01dc33a0559ada093807625382550a8c15610280ee33b825207e8cda33e81210a5c9562518281068c3fe068428f0d183d609ecd8600141ef01c802605590c60ad4077055816609481fa01c802607a802e06085de0d5807608040ef0d183d5014e24e1bf8866009805e09e80ee01440c3030928607b42870d393be15b938909fc2a26ca855d09ddd6e6cc84da73741af06b88d1094c4ca094425b8b782e5054c1568b9815203e8331095c15603d92a60c991864944253172981908ac072423802645080767e3415b0d683462a18a822a2807208a815a09282820f5a0e219d8da1092cf92055415b08a815a0d180722bc8da219e8095056c07208a83462a08a7e2a28a1e286815605b83d60bf8cda0569ada17c8f9610d415b01c85b2056850e08490a666384b108ac3460ce41a301c802624f861a06888fe25a41c37aa85a221f41bf1d08d8e1e1402f13b84c600b41af06b9a1a1309a3506bc4f21369a0d057c9aa17a85025d74017410815e116801501ac7262ab806a2b7413f784823e1688fba02684b6147828a0a3846625383d604f9ff1067da061109a75057d9ce698844267f41538b9815604780ca4cc91864c44127329815601c985a6159bda33b8cfa75d866e1359cea16c823e16d850e1e9820282682aa38b412316985b20bc410f256854d01bc06e735408b09d872202240e32e68d4a2c481cd033c2de04540bf09091d502cc24245440a30909205021dc36734843e69f40176e4844e6734013143847a00584060044017016850e005808611383f270f40870fc99e1005c05a02880661ab8a560e38aae02b84a2021a43602c99f21128b0a118841a6879a2205585a20059a0d02cc05a028872601a83ad028c50e028844e1179c860379c81028c50e68999f2037844a) (ReplayFast.packedGroup 6 0x101810e088807e002815601c845604481ba400871616e81f5044c00a05b8072009869e01681da04b81364298156044a37a42388b204681ca10089aa32c81d1046c00a16e81a20524113005800a05580723ed9b361878111043c5961f487ce020804f0028156400804e1c540ab02a816d01bc01e002806d02ac0aa123800a0538406007806203140ab103810e101814e007800a05b843e03180aa018800a0869a9e0fe9b7e2ab81e68b995b1043c01e002810e73384060189b9e055847673584ee725410f101801e0538b3a00280ef031816d036c07234082620d9401f007816d026c00a05598de17a85025d8401f00780da11d8099036c062007c00a055807216c85a616f85c2007809a043811a18781fa6b6871609480da07d817600c8d4e2819f7e15c818a048908e35d88ae2728525036c01e1228099007c5a600280da148801e7df8b9a00140db2f7819a17085be16985b201c802606b8d060398fce03b80da04ca01a1158a1a28a8a3a81281ee0dda07227c890a064873e1f588b608540ef17085a600289ee03b8d49036c5a606681ae0398d062f785c216f85b2055807206d90da048a04a10d908e03681b22d9864209741b7169800a03999c617441b35b297521169731036c00a055a28a036814906bc3d6066c5c2169800a01c861e001964a3538a5a10c9f7e3058a9a2728079008c3e600841771e587360dc83420d893027d38175046c09a101811a0b785cd046c0720269f2e785807a0148435043c09a16985be005800a7c5832e0f8409b16980e60f5810e01c809a170800a1089f11043c09a01c8422026816e0f580727cb83aa17085b2169800a0558d0e274819a046824610183f20b78552025810e09d878e10a411b02683d601c8119066c09a7ed809a0f585b201c815606b811b785823610d410f05585f603e816245d850656f409b04385b2026410f043811a16c81566b685c2169800a01c83c667182667e788ee077842d046c5a601c802600299c60998b2a0b8410f16980e7002a42e00140db002815660f97b6134975d032d29203293e20d793b1027d9de07f991d026c00a15d4017005800a524a43d005c00a25680163238c3600140170268016081800a043895a01c80262be840e2bc82ba06c809e660848a1a782d201e80f27d285e214b85c624281f60e287de8cb85f221d897663d858d027c09a00583d5026c00a5378c81005c95a01c80260028bf63418d02338822a02789a208e8c920a287e602693b60398016036886d039cd06340809e2688bf62568ce208a807208e8c921f9800a4ed80260be80db14c8005005c98e266816e0488015027cd062fd895a338822a340800a043807200981e2036876a1f982ba027a3be8dea21d036cd062fd895a338822a01c8bf2340800a043802607881564ed80e6102840e046886e0be800603683ea29683a2168982612f984d046c9ea1dc8a2226a40db01c8b3203640e700293b63418bf62568ce208a8bf2340810e01c80260788c8e23e890626a8b321dc886e0be80db05ba33a005406b3428691016dffa0a64057144a2f1014cf960aa908d002c346002403f2978069002c3d6002816d00bc726039400b036805a00f802e1a98cee014815601c811a23888fe23e88f6260899a00080565b3979e0ca9712113833a00285b216990fe5e2a37a0b5831a027968a1d597921c980b504fc0ca4a1a2ed046ccfa04685a6066805a1a98cee01481b604f833906dc6a60468cda33ea38e048411b09e80da1a98cf601480720468ec60258011046c11a01640db01686a6036809208480ba046813904ad98e01c80261688bb612ca05a06d813616040db016803e1a98cda33e8cee0148212088822603685a281696aa16d80720e7804e43087a622a97165e3831a04a40db0168226088821200f86a63368cfa33b80720098156036839e023813a35582b600d825278c83a60a78202509847d04ec072009833a8d68f960cf412b24097a25a3875a02d872a5e640db33b8559016c05a1a98cda06585aa04a818e036835604594268199449016c13a1a984060148cf6033809a01c802605582360d58116016998e0c7801218585e20a1413b1a9805a33b802e04e844e1a98156049816504ec6a633b815606585a200c41271688195016c5a6065403f33b8cf61a9802e00f8cfa336805a0ea8139016c44201685b200280ba18894c9016c05a04c9f8e02e405b11083aa059815500fc02e110803e01685b200286a616885b63368cfa33b8052084a05a0ce813e02ea38e1e9804d016c02e11081560ea8cee059803e1a98cfa33b805204c85a6066a0b25119ff6049833900fccf60ea8cee055803e16c823d00fccf60ea8cee00b845a055803e01686a63368cfa33b8052169819a048833a27b812704f8da100fd6e2135970500bccf63368cfa33b815600f802e04985b25ea821e0484127055802e049803e33d8cee08fc15a13b850d087d8c6135982d04ec15606585a2169805b67b84d6056402f)) (q (ReplayFast.packedGroup 6 0xa801a3e59f8e189850e67b81da008853e663859100ac00200285ba0d48023000800a07683622358101006c00e007815612e80ba18a850e13099ed003c0620f5800200899c627b800e3428d0201c815648d8286025801a00a85a219d81828f7800a00099c60ac927a176a15100acd02055801a3428ce601c80260029e6a03888ee29f8a922d49d2e0c4835604184120ba90ca8214023003815600581e9003c0063398d0201c802600280223209fd265e800e2c49e922e482ae50985b60ee4023123800a27b8ce6340801e01c802605580222d48b4e0738d4a00a8032168816500cc15616881fa91a845100ac00a33980222d380720098b520738d46352800227b8d0a340801e055977a48d88d616a85a23e4a46a006833a133855631480328a481066f49bce0a5808a0ef4023002800227b8d0a340815601c8a16008802a5de923623585aa3e4833a01a81065308b5e1048a920fba442432402b007815609285a211a84520594023285800a00082b23428d020078b9a79a8b122e49e923c988ee2458a928b6874a00895f2109843e1208212088833605c402317694d26f3401357980164ae400305b801e002815601c80220f5802a014800200b801200f8d028a185fa01b871613b85b616897b6677806a03994c217581aa03e816256f403f000805200883d6329807e007807200280c61fd83f234389d20a0805640180220f58ca60028002014801e03187f634389d2876801200b81560a1834e032a2e631c8186513402f002803d004c01e00280720359a3a725a28601240030148022007800a01c804216880e600080127c2998e02580d5004c02200b400300880421688002816802d000c0220f5804216d8d023428ca601c8012013a02e000a1b226a401300480220f5802a3408b1a304814281d81c6833802201085a2014801e0028156146854a021a2e611c8145010c02a00883d601f805a0108a960008b5e0b7833a27c82fe01a405b002805200780220f5807e0b781f2035405302e805200a90ee00883d6329801e01c8026002839e02382024509eae0a7896e2619812634904e11085e9014c02a00883d6002815601ca06a340805206e8469014c05200883d601ca06a01085a20398d0234288ba00a8ffe004815604aa2e604f8bd231c9331014c0220f58ca601ca06a3428d0201085b60138b1a22e86f6055800a020802a3ff801201f9df208994c2137812a1d487228b980b5013c00a055809a26a815e636402b004804e05e817e00883d6329807e01c800a055802a3d682120148fb6093829204e9f460a9801604f81523b98005014c17a05f83d62758ca601c802608c82b60b7822e430402b275800a01c8d0e81a8029013c0220f58ca6007800a055804e0318d0201487160678005014c04e00883d6002801e0318d0201b8fe2055404f008807e002803e01387f65aa404f002802200f83d627580723298d0e8a1802d00fc8d6001402f01f96a900ac7ce0134023122801305b802a014801201e801e00280c6008805900ac07a09080a202c8616075401301e805201f800a00498ee68e802a0b380de10287f66979a72120802d00ac2de00a82ce899401305b803e0048206027401300f807a029807a014816e0f5869e10280de007800a0fc82060049dee7809de271b8546019403f05b840a037807a014807e007800a055809202783f20299c6e0049dee780806615b803d029c0de007800a05b844e72f840a731a3263a88dde1c983f25ce9c45027c07e007800a64d844e665409309080728a180ce827858901ec07e007800a0558072024807a07f993605b844e665a28664282066558d0213c999901ec092014800a055807a18781160d58016029998e0a19a3901ec052002840a69c80de697807e63b83d668e82ce0fc99ea01e80ae1df8485024c05201f801e002809e05b80c60248206014800a0558d026a084ee68e409301f801e00281fe0bd405b00280be23580c1014c052024805a0028072063835606589f223582fe16b80be07d85ae168807e007800a055a23691a934213e820a05b99366478442665409300280723d6a06a0f5818e3299f11020c07e0028156647990a1409999014c18e016807e01c80823d69f2e79f80520b7408306390a6016801601f800a0558072020808e7e3a09a04d812e25389ce7fc82ee242a3e21c580da0444083016807e0b7405b01c81164298e2e076805a002815601c90023ed85b679c9b35016c07200980921a7805901fc16e10180aa020800a0558072043807e08883d6115818e0688306329813677189d612b85ea13a975d01fc406020800a05580ee10180aa034820e01f80820f5813a3408d0a04283d201340d302a80820468622034411b101808200280ee055410f10180aa020801e002815661a9c966f9844275e822203480ef11d9001034c0720f58ce607d40ab10180aa0029a3a020801e05599de13b9a8211d80ed020c0aa007800a055810e68e840667780d213b80826a0410f) (ReplayFast.packedGroup 3 0x7800a01c80067a0a3ea05a40330058026006801e003802e1438002055993201d401b009803e00580026718cb2007800e00b850e181802a002815601c92360d5810600d801a39f819e79a926a67b85aa7d684c6104815a2a0804665e953a341a24e017402f00b803200fc0260ce4033009800200599c600288d60028ee600a8cb227b8016003807200681f6179822200d8e7e49a9f5a0888026000801e0708411006c0267f58126006402b0f58027187869e000801e01c8026002802a00583b28958cb223b9f3639f80f206780fe167402b000869e18781be122800e0078072))) (q (q (ReplayFast.packedGroup 2 0x2358599000c012000861e0ec80121878002005848a1d0802226f4013001800e32c8072101800a23580128a196a9004c33a005801a4ee82be003816e0f58072102840600282de00487f617984827c4816209b401b00080fa04781a9004d46e0d28011003c16e003802e009803200a801a) (ReplayFast.packedGroup 1 0x80f603e92864cb800600288d5000c0ea000865e00140030008039002c35e0e082e60694003004848a00480020038406002a256)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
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
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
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
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3439:=zb 11 5 (by decide)
  intro h16 h56 h78 h84 h86 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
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
  have good : Claims4 f s26072 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1025 84),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2021,(zp false [20,53] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2988,(zp false [17,29,57] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R u84 Z183 84),(zp true [7,11,41] [] 0 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1327,Z1327⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3202,(zp false [24,29,51] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨Z366,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z366,Z366⟩,⟨Z1536,(zp true [31,59,62] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3417,(zp false [51,53,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [11,61,62] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(zp false [9,20,24] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1102,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z2056,(zp false [24,63] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1362,(zp true [25,35,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(zp false [3,24,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3255,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1582,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1879,(zp false [9,29] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2755 u56 56),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1167,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3100 u92 92),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1426,(zp true [26,31,61] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3283,(zp false [29,30,39] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1625,(zp false [3,5] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u16 Z796 16),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1955,(zp false [17,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2827,(zp false [17,20,24] [] 0 0 (by decide)),Z2827,Z2827⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1310,(R (zp true [21,25,61] [] 0 0 (by decide)) u86 86),Z1310,Z1310⟩,⟨Z2204,(zp false [53,54] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3169,(zp false [20,39,53] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z333,(zp true [7,31,41] [] 0 0 (by decide)),Z333,Z333⟩,⟨(R u93 Z1501 93),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3328,(zp false [29,51,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,31,59] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1742,(zp false [3,57] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u84 Z923 84),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1985,(zp false [18,29] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2950,(zp false [17,24,63] [] 0 0 (by decide)),Z2950,Z2950⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R u84 Z1039 84) u92 92),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2038,(zp false [20,63] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2994,(zp false [17,30,63] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z187 84),(zp true [7,11,61] [] 0 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1341,(R (R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u112 112) u120 120),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3206,(zp false [24,30,63] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1541 u29 29),(R (R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2505 49),(zp false [5,24,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z685 16),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1840,(zp false [6,17] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1112,Z1112⟩,⟨Z2064,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2064,Z2064⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z251,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z251,Z251⟩,⟨(R Z1407 u92 92),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3262,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩,⟨⟨Z469,(zp true [11,14,25] [] 0 0 (by decide)),Z469,Z469⟩,⟨Z1592,(zp true [41,59,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2522,(zp false [5,29,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1886,(zp false [9,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2777,(zp false [9,30,54] [] 0 0 (by decide)),Z2777,Z2777⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1257,(zp true [14,41,61] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z2155,(zp false [30,63] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R Z3104 u92 92),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1435 u20 20),(zp true [26,35,61] [] 0 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3303,(zp false [29,30,63] [] 0 0 (by decide)),Z3303,Z3303⟩⟩,⟨⟨Z512,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨Z1638,(zp false [3,18] [40] 1 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1965,(zp false [17,33] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [17,20,39] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u112 112) u120 120),Z141,Z141⟩,⟨Z1315,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u86 86) u112 112),Z1315,Z1315⟩,⟨bk43.1.2.2.2.1.2,(zp false [53,63] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3181,(zp false [20,54,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R Z347 u87 87),(zp true [7,31,61] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1507 93),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.1.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3353,(zp false [29,53,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z589,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1768,(zp false [5,17] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨Z2628,(zp false [6,30,54] [] 0 0 (by decide)),Z2628,Z2628⟩,(m.conC 4 (by decide))⟩,⟨⟨Z936,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z936,Z936⟩,⟨Z1989,(zp false [18,53] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨Z2962,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1063 u29 29),(R (zp true [14,21,61] [] 0 0 (by decide)) u86 86),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2046,(zp false [24,33] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2998,(zp false [17,51,53] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1351,(zp true [25,26,31] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3210,(zp false [24,39,63] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨(R u88 Z391 88),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1552 93),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨Z764,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1850,(zp false [6,29] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1159,(zp true [14,31,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2079,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2079,Z2079⟩,⟨Z3065,(zp false [18,29,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z267,(zp true [7,14,31] [] 0 0 (by decide)),Z267,Z267⟩,⟨(R Z1411 u92 92),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3267,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩,⟨⟨Z480,(zp true [11,14,59] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1604,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1604,Z1604⟩,⟨bk49.1.2.1.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk45.1.1.2.2.1,(zp false [9,63] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2784 u86 86) u120 120),(zp false [9,51,53] [] 0 0 (by decide)),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [31,59] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1278,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1278,Z1278⟩,⟨Z2179,(zp false [33,57] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨bk109.2.2.2.1.1,(zp false [20,29,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z309,(zp true [7,25,31] [] 0 0 (by decide)),Z309,Z309⟩,⟨(R u93 Z1493 93),(zp true [26,59,61] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.1.1.2,(zp false [5,9,17] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R (R Z3315 u112 112) u120 120),(zp false [29,33,54] [] 0 0 (by decide)),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,26,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u88 Z1660 88),(zp false [3,29] [40] 1 0 (by decide)),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1975,(zp false [17,51] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2893,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1319,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1319,Z1319⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3191,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R Z352 u87 87),(zp true [7,35,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1514 93),(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3372,(zp false [30,53,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1775,(zp false [5,24] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [9,17,29] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u84 Z970 84),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1993,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1993,Z1993⟩,⟨Z2972,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2972,Z2972⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u93 Z1088 93),(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2050,(zp false [24,53] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1355 u92 92),(zp true [25,31,35] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3234,(zp false [24,53,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1577,(R (R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1577,Z1577⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1870,(zp false [9,17] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1163,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1163,Z1163⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [29,51] [40] 1 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3076,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨Z272,(zp true [7,14,59] [] 0 0 (by decide)),Z272,Z272⟩,⟨Z1419,(zp true [26,31,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3274,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3274,Z3274⟩⟩,⟨⟨Z500,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z500,Z500⟩,⟨(R u93 Z1611 93),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,51,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 0 (by decide))⟩,⟨⟨(R u16 Z792 16),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2807,(zp false [17,18,24] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1304,(zp true [14,59,61] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2200,(zp false [51,53] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [20,29,57] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z323,(zp true [7,26,62] [] 0 0 (by decide)),Z323,Z323⟩,⟨(R u93 Z1497 93),(zp true [31,37,41] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk45.2.2.1.1.1,(zp false [5,9,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3320,(zp false [29,39,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 39 2 (by decide))⟩,⟨⟨(R Z905 u20 20),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1981,(zp false [17,57] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1323,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3198,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z357,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1518 93),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3382,(zp false [33,57,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1781,(zp false [5,39] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R u84 Z2669 84),(zp false [9,17,54] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u112 112) u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2006,(zp false [20,33] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2983,(zp false [17,29,39] [] 0 0 (by decide)),Z2983,Z2983⟩,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2026,(zp false [20,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2989,(zp false [17,29,63] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z184 84),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1333,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z1333,Z1333⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3203,(zp false [24,29,53] [] 0 0 (by decide)),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1537,(zp true [31,61,62] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3432,(zp false [53,57,63] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [21,47] [16] 1 0 (by decide)) u86 86) u112 112),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1103,(zp true [14,25,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2058,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2058,Z2058⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,20,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1365,(zp true [25,37,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3258,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1589,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1882,(zp false [9,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2757 u56 56),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1168,(zp true [14,38,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,63] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3101 u92 92),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1429,(zp true [26,31,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk109.2.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3291,(zp false [29,30,51] [] 0 0 (by decide)),Z3291,Z3291⟩⟩,⟨⟨Z509,(zp true [11,25,26] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1626,(zp false [3,9] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨(R u16 Z797 16),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1956,(zp false [17,29] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2830,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1311,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1311,Z1311⟩,⟨Z2205,(zp false [53,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z3171,(zp false [20,51,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z335,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z335,Z335⟩,⟨(R u93 Z1503 93),(zp true [31,38,59] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3339,(zp false [29,51,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,31,61] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1754,(zp false [3,63] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u84 Z924 84),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1986,(zp false [18,29] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2956,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2956,Z2956⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z2041,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2995,(zp false [17,39,53] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨Z189,(zp true [7,11,62] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1342,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3207,(zp false [24,33,53] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z383,(zp true [7,59,61] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R Z1542 u29 29),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨bk113.1.1.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z688,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1841,(zp false [6,17] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z35,Z35⟩,⟨Z1113,(zp true [14,26,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2067,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2067,Z2067⟩,⟨Z3047,(zp false [18,29,33] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z261,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),Z261,Z261⟩,⟨(R Z1408 u92 92),(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3263,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z472,(zp true [11,14,31] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R u93 Z1599 93),(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,29,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1887,(zp false [9,54] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2781 u120 120),(zp false [9,30,57] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1258,(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1258,Z1258⟩,⟨Z2175,(zp false [33,39] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1437 u20 20),(zp true [26,37,61] [] 0 0 (by decide)),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk109.1.2.2.1.1,(zp false [3,53,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R (R Z3311 u112 112) u120 120),(zp false [29,33,39] [] 0 0 (by decide)),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,25,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u16 Z1644 16),(zp false [3,20] [40] 1 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1970,(zp false [17,39] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1316,(R (R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u112 112) u120 120),Z1316,Z1316⟩,⟨bk43.2.1.1.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3184,(zp false [20,57,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R Z349 u87 87),(zp true [7,31,62] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1509 93),(zp true [31,41,59] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.2.1.2.1.2,(zp false [5,17,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3355,(zp false [29,53,63] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨Z593,(zp true [11,37,41] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1770,(zp false [5,18] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨(R (R Z2650 u20 20) u56 56),(zp false [9,17,20] [] 0 0 (by decide)),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,(zb 47 0 (by decide))⟩,⟨⟨(R Z958 u20 20),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1990,(zp false [18,57] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2965,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1065,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1065,Z1065⟩,⟨Z2047,(zp false [24,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1352,(zp true [25,26,37] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3211,(zp false [24,51,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z395 88),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1558,(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1558,Z1558⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z767,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨Z1853,(zp false [6,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1160,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨Z2082,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z3067,(zp false [18,29,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z268,(zp true [7,14,41] [] 0 0 (by decide)),Z268,Z268⟩,⟨Z1414,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1414,Z1414⟩,⟨bk45.2.1.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3268,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩,⟨⟨Z488,(zp true [11,14,62] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1605,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1605,Z1605⟩,⟨bk49.1.2.2.2.1,(zp false [5,39,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R u16 Z789 16),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨bk109.1.1.2.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2785 u86 86),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [31,61] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R u93 Z1281 93),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2195,(zp false [39,53] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [20,29,51] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z320,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z320,Z320⟩,⟨(R u93 Z1494 93),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R Z3316 u112 112) u120 120),(zp false [29,33,57] [] 0 0 (by decide)),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u88 Z1666 88),(zp false [3,33] [40] 1 0 (by decide)),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨Z2574,(zp false [6,20,29] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1976,(zp false [17,53] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨bk49.2.2.2.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1320,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1320,Z1320⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3193,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3193,Z3193⟩⟩,⟨⟨Z353,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z353,Z353⟩,⟨(R u93 Z1515 93),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3373,(zp false [30,57,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1778,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1778,Z1778⟩,⟨(R (R Z2654 u20 20) u56 56),(zp false [9,17,30] [] 0 0 (by decide)),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u84 Z971 84),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1994,(zp false [20,29] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨Z2973,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2973,Z2973⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R Z1091 u86 86) u87 87),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2051,(zp false [24,57] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,54,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1359 u92 92),(zp true [25,31,38] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3236,(zp false [24,53,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1579,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1875,(zp false [9,18] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2731,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1164,(zp true [14,37,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [29,53] [40] 1 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3089,(zp false [20,24,29] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z273,(zp true [7,14,61] [] 0 0 (by decide)),Z273,Z273⟩,⟨Z1420,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1420,Z1420⟩,⟨bk109.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3276,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3276,Z3276⟩⟩,⟨⟨Z501,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u86 86) u112 112),Z501,Z501⟩,⟨(R u93 Z1614 93),(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 29 1 (by decide))⟩,⟨⟨(R u16 Z793 16),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2808 u56 56),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [35,61] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1307,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u87 87),Z1307,Z1307⟩,⟨Z2201,(zp false [51,53] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [20,29,63] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z328,(zp true [7,31,35] [] 0 0 (by decide)),Z328,Z328⟩,⟨(R u93 Z1498 93),(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3322,(zp false [29,39,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨(R Z906 u20 20),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1982,(zp false [17,63] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z176,(zp true [7,11,14] [] 0 0 (by decide)),Z176,Z176⟩,⟨Z1324,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Z1324,Z1324⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3199,(zp false [24,29,30] [] 0 0 (by decide)),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1519,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1519,Z1519⟩,⟨(R u16 Z2455 16),(zp false [5,20,29] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3385,(zp false [39,53,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1782,(zp false [5,51] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨(R u84 Z2670 84),(zp false [9,17,57] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 48 5 (by decide))⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2017,(zp false [20,39] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2984,(zp false [17,29,51] [] 0 0 (by decide)),Z2984,Z2984⟩,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2032,(zp false [20,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2991,(zp false [17,30,53] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z185,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z185,Z185⟩,⟨Z1338,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1338,Z1338⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3204,(zp false [24,29,57] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1539,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1539,Z1539⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,20,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3439,(zp false [54,57,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,63] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [21,47] [32] 0 1 (by decide)) u86 86) u112 112),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1104,(zp true [14,25,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2060,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2060,Z2060⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1397,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1397,Z1397⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3260,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z455,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1590,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1590,Z1590⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u16 Z781 16),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1884,(zp false [9,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2759,(zp false [9,29,57] [] 0 0 (by decide)),Z2759,Z2759⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [31,38] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3102 u92 92),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z296 u86 86),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1432,(zp true [26,35,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3294,(zp false [29,30,53] [] 0 0 (by decide)),Z3294,Z3294⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,25,31] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u16 Z1631 16),(zp false [3,17] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,9,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1959,(zp false [17,30] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2834 u120 120),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1312,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1312,Z1312⟩,⟨Z2206,(zp false [53,57] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z3176,(zp false [20,53,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z341,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨(R u93 Z1504 93),(zp true [31,38,61] [] 0 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.2.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3351,(zp false [29,51,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z579,(zp true [11,35,37] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1755,(zp false [5,9] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u84 Z925 84),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1987,(zp false [18,39] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨Z2958,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1045,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u86 86) u112 112),Z1045,Z1045⟩,⟨Z2043,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2043,Z2043⟩,⟨Z2996,(zp false [17,39,57] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z194,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z194,Z194⟩,⟨Z1343,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(zp false [3,17,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3208,(zp false [24,33,57] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨(R u88 Z385 88),(zp true [7,59,62] [] 0 0 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1546 93),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1847,(zp false [6,20] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1114,(zp true [14,31,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z2072 u56 56),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3052,(zp false [18,29,39] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z262,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z262,Z262⟩,⟨(R Z1409 u92 92),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3264,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z475,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z475,Z475⟩,⟨(R u93 Z1601 93),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.2.2.1.1,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 24 5 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1888,(zp false [9,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [9,30,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1275 u29 29),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2176,(zp false [33,51] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z300,Z300⟩,⟨(R Z1438 u20 20),(zp true [26,41,59] [] 0 0 (by decide)),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3313 u112 112),(zp false [29,33,51] [] 0 0 (by decide)),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,26,31] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1647 u24 24),(zp false [3,24] [40] 1 0 (by decide)),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk113.2.1.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1972,(zp false [17,39] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [17,20,57] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z163,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z163,Z163⟩,⟨Z1317,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u112 112),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.2,(zp false [57,63] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3188,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R Z350 u87 87),(zp true [7,35,37] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1510 93),(zp true [31,41,61] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [5,17,57] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3357,(zp false [29,54,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z606,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z606,Z606⟩,⟨Z1772,(zp false [5,20] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(zb 47 1 (by decide))⟩,⟨⟨(R Z959 u20 20),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1991,(zp false [18,63] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2968,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2968,Z2968⟩,(zp true [11,61] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1067 u29 29),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2048,(zp false [24,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1353,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1353,Z1353⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3220,(zp false [24,51,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R u88 Z398 88),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1856,(zp false [6,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [25,26] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1161,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1161,Z1161⟩,⟨Z2088,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z2088,Z2088⟩,⟨Z3070,(zp false [18,29,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z269,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z269,Z269⟩,⟨Z1416,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1416,Z1416⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3270,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3270,Z3270⟩⟩,⟨⟨Z489,(R (zp true [11,21,25] [] 0 0 (by decide)) u86 86),Z489,Z489⟩,⟨Z1608,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u87 87) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨bk109.1.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2786 u86 86) u120 120),(zp false [9,53,63] [] 0 0 (by decide)),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u93 Z1286 93),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2196,(zp false [39,53] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z321,(zp true [7,26,31] [] 0 0 (by decide)),Z321,Z321⟩,⟨(R u93 Z1495 93),(zp true [31,35,59] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(zp false [29,33,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,26,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z883,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1979,(zp false [17,53] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(zp true [59,62] [32] 0 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1321,(R (zp true [22,25,31] [] 0 0 (by decide)) u87 87),Z1321,Z1321⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3195,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z354,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1516 93),(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,18,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3375,(zp false [33,53,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1779,(zp false [5,29] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨(R u84 Z2663 84),(zp false [9,17,39] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 48 0 (by decide))⟩,⟨⟨Z982,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1995,(zp false [20,29] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨Z2975,(zp false [17,29,30] [] 0 0 (by decide)),Z2975,Z2975⟩,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1100,(zp true [14,25,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2053,(zp false [24,57] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1360,(zp true [25,31,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3246,(zp false [24,54,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1580,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z776,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1876,(zp false [9,20] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2734,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1165,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1165,Z1165⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [29,53] [46] 0 1 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3092,(zp false [20,24,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z277,(zp true [7,14,62] [] 0 0 (by decide)),Z277,Z277⟩,⟨Z1423,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk109.2.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3277,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,(zp true [59,61,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,53,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 29 3 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1939,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1939,Z1939⟩,⟨(R Z2809 u56 56),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1308,(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),Z1308,Z1308⟩,⟨Z2202,(zp false [51,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [20,30,53] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z330,(zp true [7,31,37] [] 0 0 (by decide)),Z330,Z330⟩,⟨(R u93 Z1499 93),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3324,(zp false [29,39,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z559,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z559,Z559⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨(R Z907 u20 20),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1983,(zp false [17,63] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨Z2942,(zp false [17,24,54] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z178,(zp true [7,11,25] [] 0 0 (by decide)),Z178,Z178⟩,⟨Z1325,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u112 112),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3200,(zp false [24,29,33] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨Z360,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z360,Z360⟩,⟨Z1533,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1533,Z1533⟩,⟨Z2456,(zp false [5,20,30] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3388,(zp false [39,57,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,59,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u84 Z2674 84),(zp false [9,17,63] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 51 0 (by decide))⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2018,(zp false [20,51] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2985,(zp false [17,29,53] [] 0 0 (by decide)),Z2985,Z2985⟩,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2035,(zp false [20,63] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2993,(zp false [17,30,57] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z186 84),(zp true [7,11,59] [] 0 0 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1340,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3205,(zp false [24,29,63] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨Z380,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z380,Z380⟩,⟨(R Z1540 u29 29),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1837,(zp false [5,63] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk49.2.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1105,(zp true [14,26,31] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2062,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z2062,Z2062⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z247,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1403,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1403,Z1403⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3261,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z459,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1591,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨(R u113 Z2521 113),(zp false [5,29,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u86 86),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1885,(zp false [9,51] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2768,(zp false [9,29,63] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120),(zp true [14,41,59] [] 0 0 (by decide)),(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [30,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3103 u92 92),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1434 u20 20),(zp true [26,35,41] [] 0 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk109.2.1.1.1.2,(zp false [3,39,63] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3297,(zp false [29,30,54] [] 0 0 (by decide)),Z3297,Z3297⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u16 Z1637 16),(zp false [3,17] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1962,(zp false [17,30] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u112 112) u120 120),Z139,Z139⟩,⟨Z1314,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z1314,Z1314⟩,⟨bk43.1.2.2.2.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3180,(zp false [20,53,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z344,(zp true [7,31,59] [] 0 0 (by decide)),Z344,Z344⟩,⟨(R u93 Z1506 93),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.2.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3352,(zp false [29,53,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1756,(zp false [5,17] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2626,(zp false [6,29,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 42 0 (by decide))⟩,⟨⟨(R Z934 u86 86),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1988,(zp false [18,51] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2959,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1046,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1046,Z1046⟩,⟨Z2044,(zp false [24,29] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2997,(zp false [17,39,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1350,(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1350,Z1350⟩,⟨Z2242,(zp false [3,17,63] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3209,(zp false [24,39,57] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z389 88),(zp true [7,61,62] [] 0 0 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1549 93),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z761,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨Z1849,(zp false [6,29] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1115,(zp true [14,31,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2076,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2076,Z2076⟩,⟨Z3063,(zp false [18,29,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z263,(zp true [7,14,26] [] 0 0 (by decide)),Z263,Z263⟩,⟨(R Z1410 u92 92),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3265,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩,⟨⟨Z478,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1602 93),(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1889,(zp false [9,63] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [9,39,63] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1276 u29 29),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2178,(zp false [33,53] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z308,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z308,Z308⟩,⟨(R Z1439 u20 20),(R (R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk109.1.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R (R Z3314 u112 112) u120 120),(zp false [29,33,53] [] 0 0 (by decide)),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,26,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u88 Z1653 88),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1973,(zp false [17,51] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R Z2839 u87 87),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(zp true [7,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1318,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1318,Z1318⟩,⟨(R u43 Z2225 43),(zp false [57,63] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3189,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1513 93),(zp true [31,41,62] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,17,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3359,(zp false [29,57,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1774,(zp false [5,20] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨(R Z2652 u20 20),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 47 3 (by decide))⟩,⟨⟨(R Z960 u20 20),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1992,(zp false [20,24] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨Z2971,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2971,Z2971⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1068 u29 29),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2049,(zp false [24,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1354 u92 92),(zp true [25,26,59] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3232,(zp false [24,51,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1572,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1866,(zp false [6,63] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [25,31] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1162,(zp true [14,31,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [29,33] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3075,(zp false [18,53,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z270,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z270,Z270⟩,⟨Z1417,(zp true [26,31,35] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3271,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩,⟨⟨Z499,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z499,Z499⟩,⟨(R u93 Z1610 93),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 27 5 (by decide))⟩,⟨⟨(R u16 Z791 16),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨bk109.1.1.2.1.2,(zp false [17,20] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2787,(zp false [9,57,63] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u93 Z1293 93),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(zp false [39,63] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z322,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z322,Z322⟩,⟨(R u93 Z1496 93),(zp true [31,35,61] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3319,(zp false [29,39,51] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,26,61] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨(R Z904 u20 20),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1980,(zp false [17,57] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(zp true [61,62] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1322,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u112 112),Z1322,Z1322⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3197,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1517 93),(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,20,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3378,(zp false [33,53,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1780,(zp false [5,33] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨(R u84 Z2664 84),(zp false [9,17,53] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 48 1 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1996,(zp false [20,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2978,(zp false [17,29,33] [] 0 0 (by decide)),Z2978,Z2978⟩,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1101,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1101,Z1101⟩,⟨Z2054,(zp false [24,63] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1361,(zp true [25,31,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3252,(zp false [24,57,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1581,(R (R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1581,Z1581⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1877,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1877,Z1877⟩,⟨Z2754,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2754,Z2754⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1166,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3099,(zp false [20,24,57] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z286,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u86 86) u112 112),Z286,Z286⟩,⟨Z1425,(zp true [26,31,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk109.1.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3280,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3280,Z3280⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,21,61] [] 0 0 (by decide)) u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1623 u87 87),(zp false [3,5] [40] 1 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.2.1.1,(zp false [5,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1943,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1943,Z1943⟩,⟨(R Z2810 u56 56),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1309,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u112 112),Z1309,Z1309⟩,⟨Z2203,(zp false [51,63] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3158,(zp false [20,33,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z331,(zp true [7,31,38] [] 0 0 (by decide)),Z331,Z331⟩,⟨(R u93 Z1500 93),(zp true [31,37,59] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk45.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3325,(zp false [29,51,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z565,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z565,Z565⟩,⟨Z1731,(zp false [3,54] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨Z908,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1984,(zp false [18,20] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨Z2946,(zp false [17,24,57] [] 0 0 (by decide)),Z2946,Z2946⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zp true [7,11,31] [] 0 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1326,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1326,Z1326⟩,⟨bk107.1.2.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3201,(zp false [24,29,39] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1534,(zp true [31,59,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3413,(zp false [51,53,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [11,59,62] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2675 u120 120),(zp false [9,18,29] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2020,(zp false [20,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2986,(zp false [17,29,54] [] 0 0 (by decide)),Z2986,Z2986⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
