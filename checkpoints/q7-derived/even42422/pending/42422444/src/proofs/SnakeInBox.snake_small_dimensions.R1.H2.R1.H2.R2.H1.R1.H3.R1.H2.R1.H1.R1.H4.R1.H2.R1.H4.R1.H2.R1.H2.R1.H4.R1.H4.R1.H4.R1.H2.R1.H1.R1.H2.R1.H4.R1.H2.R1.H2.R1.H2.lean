import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s27362 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 7822239225953552613400) (lf 106505) (lf 106505)) (node (lf 64324987412501) (lf 1157533965952270358) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538446547) (lf 7305586274501646270484) (lf 133055538446547) (lf 133055538446547)) (node (lf 8523800631) (lf 945864781318471750) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704687637) (lf 9298059819944828796958) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648923) (lf 675616911396012040) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 7231871356900223533078) (lf 16711884953) (lf 16711884953)) (lf 3187075)) (node (node (lf 122606218076311) (lf 9372080991117006307372) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564857) (lf 891802890870751240) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 6272640672762163413028) (lf 14966972575) (lf 14966972575)) (lf 3195211)) (node (node (lf 95119232770189) (lf 9298122895628379537484) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 6124994649384040972300) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868396) (lf 909818392113397798) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 9371765723749927010320))) (node (node (node (lf 108862792450190) (lf 9371846792941266337816) (lf 108862792450190) (lf 108862792450190)) (node (lf 134702322458773) (lf 1157533966891794468) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 7231871355800711905300) (lf 117112149942421) (lf 117112149942421)) (lf 1702429936633724986)) (node (node (lf 12282175639) (lf 7379508369780556333096) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 747675606019325960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 9224254824853300346902) (lf 122610245066907) (lf 122610245066907)) (lf 3457297)) (node (node (lf 125906229469349) (lf 9371765743541136310324) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 882798990016725000) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 7305712384087305895972) (lf 2105565) (lf 2105565)) (lf 3391829)) (node (node (lf 25841409253391) (lf 9150666042126304673878) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 9002758782482003574796) (lf 44535523139599) (lf 44535523139599)) (node (lf 16174932143) (lf 7453376411968333201450) (lf 16174932143) (lf 16174932143)) (lf 7600770210677578252312))) (node (node (node (lf 43433863553039) (lf 9298140881439586730008) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841239) (lf 1157559256062263338) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 801722105451659284) (lf 52232641470535) (lf 52232641470535)) (lf 68727731888189)) (node (node (lf 1269787) (lf 8043618178033072422952) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 891794094777597960) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 6272640667264605274138) (lf 6241869901) (lf 6241869901)) (lf 3162411)) (node (node (lf 10920724719606218145800) (lf 8043681236124437119030) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 909834881834975240) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 9224281854147646013476) (lf 16443547845) (lf 16443547845)) (lf 3457393)) (node (node (lf 7010555477762724118670) (lf 141303082745864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165199) (lf 6051198666989325418510) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 882803391418892338) (lf 16443662547) (lf 16443662547)) (lf 7822176175558769311768))) (node (node (node (lf 44531361898505) (lf 7379472335485979164702) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 1157554860163170378) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1062930883839623188) (lf 1777753) (lf 1777753)) (lf 14093889002893577273406)) (node (node (lf 12684796045) (lf 9371729710346070769708) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 1098960780235292680) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 7305712378589747757082) (lf 6376087639) (lf 6376087639)) (lf 3309875)) (node (node (lf 1053944579064430763) (lf 9372080996614564446262) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119860593524939) (lf 1062964968028782600) (lf 119860593524939) (lf 119860593524939)) (node (lf 1941739) (lf 801732001056309286) (lf 1941739) (lf 1941739)) (lf 3244411)) (node (node (lf 16174686353) (lf 1157518572252381198) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 7231889366900686536718) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 7453376426261984362564) (lf 136905641074869) (lf 136905641074869)) (lf 7600842268271616311320)))) (node (node (node (node (lf 172045) (lf 9297978751853001097240) (lf 172045) (lf 172045)) (node (lf 93091568025198314593337364) (lf 1157559254720086038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 693635714394570772) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 1126008766682021958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295670933) (lf 9298122870339612098590) (lf 14295670933) (lf 14295670933)) (node (lf 105015911276699) (lf 801717702841434120) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195851) (lf 747680009434742806) (lf 67626341195851) (lf 67626341195851)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 7822320302841473335342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548465) (lf 90167872618504) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 7453232293481722200100) (lf 778329) (lf 778329)) (lf 3342667)) (node (node (lf 130304007577765) (lf 9372026965513663807564) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 7231862344203410636812) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 945847189132427302) (lf 132507057627309) (lf 132507057627309)) (lf 9371900831738748370960))) (node (node (node (lf 22541666230281) (lf 7896134288639582126104) (lf 22541666230281) (lf 22541666230281)) (node (lf 9002857884217955877012) (lf 141298250989604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 8707610881700160389140) (lf 134704738771093) (lf 134704738771093)) (lf 140204578857179)) (node (node (lf 963870386419859607) (lf 8043591156435308150824) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 891790796242665480) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 891795197510860822) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 125356406538405) (lf 9298077846437966217268) (lf 125356406538405) (lf 125356406538405)) (node (lf 125358017413317) (lf 1062942977795899400) (lf 125358017413317) (lf 125358017413317)) (node (lf 1153043565163249872) (lf 882795694837497892) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3408225)) (node (node (lf 97318524510351) (lf 9372026973210245202010) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588720590862) (lf 765688910386118668) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131957100495022) (lf 9224263843047671382058) (lf 131957100495022) (lf 131957100495022)) (lf 8855148807692109463576))) (node (node (node (lf 1216014783430770703) (lf 6346436652957855711262) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 828762948696850582) (lf 141299190513714) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 65427317907479) (lf 9002893894868871446548) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792889672121417788)) (node (node (lf 155037179789339) (lf 9298059825442386935848) (lf 155037179789339) (lf 155037179789339)) (node (lf 1564735) (lf 81371779465224) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 7453232287984164061210) (lf 8389369933) (lf 8389369933)) (lf 3309867)) (node (node (lf 11879653543) (lf 8043699250522946633782) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 107760058925064) (lf 14564270279) (lf 14564270279)) (node (lf 974887) (lf 6567806593440074252326) (lf 974887) (lf 974887)) (lf 3178869)) (node (node (lf 7583703085) (lf 1157516373094875148) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 666610818095415310) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 8707755013380910923826) (lf 16309182643) (lf 16309182643)) (lf 9150341748868272947224))) (node (node (node (lf 97316511015053) (lf 7896017198347805163550) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 1157554860700041298) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7231817313704694988822) (lf 5973385241) (lf 5973385241)) (lf 140204578693311)) (node (node (lf 120958896783500) (lf 9298077842039919706156) (lf 120958896783500) (lf 120958896783500)) (node (lf 12819226783) (lf 801725399422943240) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 7748515301152875118618) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 1417261) (lf 9150485882748046737466) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1099008059235991560) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 8707745999584586399782) (lf 2056427) (lf 2056427)) (lf 3391869)) (node (node (lf 168229171789875) (lf 141296774594574) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948497) (lf 7305793436785970806798) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513076) (lf 891820486278299716) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9150368770466037219352)))) (node (node (node (node (lf 565269) (lf 7896044216647034552344) (lf 565269) (lf 565269)) (node (lf 103915996995749) (lf 1157518573057687578) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726246480931749908) (lf 7305649324896429572116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410180837560) (lf 1126010965705277514) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 47830836387863) (lf 9372080983420424912926) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 945832893064773640) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 765694407944257558) (lf 67626072629275) (lf 67626072629275)) (lf 3482023)) (node (node (lf 270367) (lf 9371864819434403758126) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 882796790993436680) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 747687706016137252) (lf 729169) (lf 729169)) (lf 3359055)) (node (node (lf 130303739076749) (lf 9372026966613175435342) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 738667312621846540) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1098969576463302694) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 6198817661073102192664))) (node (node (node (lf 11611021453) (lf 9371873814539030609944) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 1157536166049300518) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 7231889370199221420052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372081034555501134010)) (node (node (lf 84628054252200188107210760) (lf 7896026211044618059816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 1098956382188716040) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 1125982378402955286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 1324087980348211239) (lf 9372026952319524274228) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5839118407) (lf 891810587452260360) (lf 5839118407) (lf 5839118407)) (node (lf 16242262244) (lf 8707755005684329529380) (lf 16242262244) (lf 16242262244)) (lf 3514795)) (node (node (lf 96218744414351) (lf 9372081032898448162936) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448519) (lf 882782500697964556) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132188794928) (lf 9224317886243199926314) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6346436649659320827928))) (node (node (node (lf 11745353871) (lf 6862945487022662680606) (lf 11745353871) (lf 11745353871)) (node (lf 3825655861) (lf 1157559257807093828) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 7748524305053594992660) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513900345131228)) (node (node (lf 14698373275) (lf 7896161319033439420456) (lf 14698373275) (lf 14698373275)) (node (lf 4228309023) (lf 747680004065902600) (lf 4228309023) (lf 4228309023)) (node (lf 1810651) (lf 747682208457998362) (lf 1810651) (lf 1810651)) (lf 3440941)) (node (node (lf 828759099802173604) (lf 9371900852629469298742) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663051) (lf 1062958370958917640) (lf 1663051) (lf 1663051)) (node (lf 16174882985) (lf 8707628905994274553894) (lf 16174882985) (lf 16174882985)) (lf 3408249)) (node (node (lf 11879702697) (lf 1157536164304470028) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 7231862345302922264590) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 7748542335944778924082) (lf 68727597867061) (lf 68727597867061)) (lf 7379472332187444281368))) (node (node (node (lf 114358941237388) (lf 7896044219945569435678) (lf 114358941237388) (lf 114358941237388)) (node (lf 33539064487979) (lf 1157559260491448428) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 7231862349700968775702) (lf 14564384969) (lf 14564384969)) (lf 1056895)) (node (node (lf 34636696870927) (lf 8855401020266358947884) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 945840589646282760) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 7748524308352129875994) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 59927477723179) (lf 9298140900131284402234) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625469003) (lf 137447141720072) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 7453376409769309945894) (lf 16846250155) (lf 16846250155)) (lf 3359103)) (node (node (lf 102266796671155) (lf 1157532866306408468) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505580115) (lf 891790799464349710) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040562678857908) (lf 1062957272118689860) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7379508360984463310872)))) (node (node (node (node (lf 1630351) (lf 8043681219631762702360) (lf 1630351) (lf 1630351)) (node (lf 134702322573461) (lf 1157518573728776228) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 738671710668357652) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727731871803) (lf 1126034055449460852) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047977422454807) (lf 7379481348182792060968) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001260044443) (lf 1125976880843948040) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 7305793441184017317910) (lf 138003542139083) (lf 138003542139083)) (lf 3211535)) (node (node (lf 3557138469) (lf 7379517383576880857140) (lf 3557138469) (lf 3557138469)) (node (lf 5167980613) (lf 1098969576328445960) (lf 5167980613) (lf 5167980613)) (node (lf 1827025) (lf 7748398213060121411620) (lf 1827025) (lf 1827025)) (lf 3227987)) (node (node (lf 8707709976289488437388) (lf 9371909876321398472788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 7305658327697637818380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 7305712387385840779306) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 6715326495137909162008))) (node (node (node (lf 112161729937549) (lf 8043744270026546003992) (lf 112161729937549) (lf 112161729937549)) (node (lf 65424633159703) (lf 1157522972178006058) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 765693308432629780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372076526007534436538)) (node (node (lf 101165338640532) (lf 7379535391378320605224) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548475) (lf 738671705165299720) (lf 1548475) (lf 1548475)) (node (lf 9224362949183415074970) (lf 7453223280784909303834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490079)) (node (node (lf 12282355879) (lf 9297996782744185028662) (lf 12282355879) (lf 12282355879)) (node (lf 14430101703) (lf 1098976173398310920) (lf 14430101703) (lf 14430101703)) (node (lf 1876133) (lf 7748542328248197529636) (lf 1876133) (lf 1876133)) (lf 3285391)) (node (node (lf 11745452175) (lf 141297176444936) (lf 11745452175) (lf 11745452175)) (node (lf 14966972619) (lf 891789699952721932) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 7305793456577180106802) (lf 16175177905) (lf 16175177905)) (lf 6862945483724127797272))) (node (node (node (lf 927837191354318991) (lf 7822176178857304195102) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 108859570569249) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176150) (lf 9224263830953043476500) (lf 999917878962176150) (lf 999917878962176150)) (lf 9445872510601273245884)) (node (node (lf 12684845205) (lf 9372062974519473537064) (lf 12684845205) (lf 12684845205)) (node (lf 8523341855) (lf 891795194289242120) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7305676349792728727578) (lf 16980353229) (lf 16980353229)) (lf 3162419)) (node (node (lf 163831125213227) (lf 9371909859828724056118) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459019851) (lf 1062960569982205960) (lf 181425459019851) (lf 181425459019851)) (node (lf 131956697792680) (lf 7231925408891845099558) (lf 131956697792680) (lf 131956697792680)) (lf 3506553)) (node (node (lf 11879686289) (lf 1157562552583929868) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7305658328797149446158) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 9224317890641246437426) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6715398552731947221016))) (node (node (node (lf 1220629) (lf 7822320294045380313118) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 1157562559563251828) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885013) (lf 738672810179985430) (lf 16711885013) (lf 16711885013)) (lf 2105599)) (node (node (lf 86441664369572614550798358) (lf 9298239971626505338924) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 747687700647411720) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 9224263834251578359834) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 90673421238059478307602444) (lf 9150548940839411433544) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 6124985642184786214924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 891803993603883046) (lf 68727060930605) (lf 68727060930605)) (lf 7895918111459421437968)) (node (node (lf 1482805) (lf 1157509776696098838) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 1098956382323769358) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 9002920943954426413126) (lf 8121147479) (lf 8121147479)) (lf 6863008534118911098904))))) (node (node (node (node (node (lf 172041) (lf 7896026202248525037592) (lf 172041) (lf 172041)) (node (lf 64324987297813) (lf 1157536164975558678) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 675621315885056020) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9224317901636362715206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147957909) (lf 9298077834343338311710) (lf 12147957909) (lf 12147957909)) (node (lf 138001394393267) (lf 693631310173929480) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 122606218076303) (lf 7379508373079091216430) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 909817289648668680) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 6567788577942053109796) (lf 17114587295) (lf 17114587295)) (lf 3244363)) (node (node (lf 130303739125925) (lf 9371909871923351961676) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 7305586270103599759372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639371844329504812) (lf 9224281855247157641254) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 7822338300747308433424))) (node (node (node (lf 1677860873) (lf 7600977376260437671960) (lf 1677860873) (lf 1677860873)) (node (lf 9002857885867424759972) (lf 1157536165915082788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 7305658332095684329492) (lf 134704470319253) (lf 134704470319253)) (lf 140204713140467)) (node (node (lf 14429659287) (lf 7600869298665473605672) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 765690004797243400) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356811) (lf 7453376400973216923670) (lf 138003676356811) (lf 138003676356811)) (lf 3211543)) (node (node (lf 125906229502117) (lf 7822320306140008218676) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 891806189405683720) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 801730901544681508) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 34637770743823) (lf 9372026971011221946454) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 747674511876603916) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114456239) (lf 7748524317148222898218) (lf 17114456239) (lf 17114456239)) (lf 7822131139562495524888))) (node (node (node (lf 43433863667727) (lf 9372026936926361485336) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 141298653642794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 7305793440084505690132) (lf 65426781003847) (lf 65426781003847)) (lf 68727329235005)) (node (node (lf 50031738740763) (lf 7822320299542938452008) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548461) (lf 909808493555515400) (lf 1548461) (lf 1548461)) (node (lf 8389369947) (lf 6567788572444494970906) (lf 8389369947) (lf 8389369947)) (lf 3195179)) (node (node (lf 97318121824421) (lf 9150485880549023481910) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125765) (lf 945863679390810120) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 945846089620799524) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 3288719377) (lf 141303619682312) (lf 3288719377) (lf 3288719377)) (node (lf 14966972559) (lf 6124985643284297842702) (lf 14966972559) (lf 14966972559)) (node (lf 16443662515) (lf 9224254840246463135794) (lf 16443662515) (lf 16443662515)) (lf 7895963151853741735960))) (node (node (node (lf 82208726765350394861289480) (lf 7895981169550786134046) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 1157559258209747018) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1125981278891327508) (lf 5973401685) (lf 5973401685)) (lf 14093889002893308837950)) (node (node (lf 14832279693) (lf 7896026213243641315372) (lf 14832279693) (lf 14832279693)) (node (lf 12819292335) (lf 82471291109384) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 801725403986542618) (lf 6376087631) (lf 6376087631)) (lf 3326259)) (node (node (lf 128654538801323) (lf 7822320309438543102010) (lf 128654538801323) (lf 128654538801323)) (node (lf 128656686547147) (lf 1098993765584617480) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846266603) (lf 7305793449980110340134) (lf 16846266603) (lf 16846266603)) (lf 3277179)) (node (node (lf 1466419) (lf 1157533965415399438) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 7305676343195658960910) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 7748524331441874059332) (lf 139104664461493) (lf 139104664461493)) (lf 7822203197156533583896)))) (node (node (node (node (lf 303117) (lf 9371765728147973521432) (lf 303117) (lf 303117)) (node (lf 93091568025198314593222676) (lf 141297311465494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 6125057704176870785044) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259286072) (lf 945866980341727306) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 116560313385109) (lf 9371909846634584522782) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001528610995) (lf 882782497342062600) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 9224119716864478986262) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 999903581552459926) (lf 7896107279136445759534) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2105533) (lf 1125990074983677960) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 7748380198661611896868) (lf 778321) (lf 778321)) (lf 3391821)) (node (node (lf 130304007577741) (lf 9298276018015710412876) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 7305649320498383061004) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 9224317884044176670758) (lf 139104127590573) (lf 139104127590573)) (lf 9372026932528314974224))) (node (node (node (lf 40133852274697) (lf 8043708241229526974488) (lf 40133852274697) (lf 40133852274697)) (node (lf 9002857885867424645268) (lf 1157562554194542628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 9002758786880050085908) (lf 134705007206597) (lf 134705007206597)) (lf 140204578660539)) (node (node (lf 13745439023113) (lf 7379517376979811090472) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 909805195020582920) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 9224263832052555104278) (lf 120410684874907) (lf 120410684874907)) (lf 3490073)) (node (node (lf 125356406571173) (lf 9371864822732938641460) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358554284229) (lf 1098971775351734280) (lf 125358554284229) (lf 125358554284229)) (node (lf 1925349) (lf 9224254832549881741348) (lf 1925349) (lf 1925349)) (lf 3440993)) (node (node (lf 11879702699) (lf 9372063002007264231514) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 7305712370893166362636) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084542638) (lf 909820591136653354) (lf 139654084542638) (lf 139654084542638)) (lf 9150296712871999160344))) (node (node (node (lf 11745239183) (lf 6420223629252828135454) (lf 11745239183) (lf 11745239183)) (node (lf 855785096552431766) (lf 1157533969039278148) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426780905495) (lf 882786898744475668) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792886373586534460)) (node (node (lf 1270064576834289691) (lf 9371864816135868874792) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 1125981278890524680) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 7748380193164053757978) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 12416524455) (lf 9298077847537477845046) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1126007667169984520) (lf 14027399365) (lf 14027399365)) (node (lf 581671) (lf 7231889380094826070054) (lf 581671) (lf 581671)) (lf 3309941)) (node (node (lf 3288670225) (lf 1157518572118163468) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 6125012664882062114830) (lf 5436465169) (lf 5436465169)) (node (lf 1126034063570387122) (lf 9002902918560800620594) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 9297915701458217795608))) (node (node (node (lf 114908697059469) (lf 6863008537417445982238) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 1157559258746617938) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 7305604289999667413014) (lf 8120901705) (lf 8120901705)) (lf 17114587327)) (node (node (lf 120958896734348) (lf 9371864818334892130348) (lf 120958896734348) (lf 120958896734348)) (node (lf 17114325167) (lf 882790193923571720) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 882790197279359002) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 59926672416811) (lf 9371864826031473524794) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 129750291808264) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925323) (lf 9002893904764476096550) (lf 1925323) (lf 1925323)) (lf 3416479)) (node (node (lf 168229171806259) (lf 1157515274120101908) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 7748515294555805351950) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 9224263857341322543172) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9297942723055982067736)))) (node (node (node (node (lf 565285) (lf 7600959361861928157208) (lf 565285) (lf 565285)) (node (lf 103915996995733) (lf 1157536165243994138) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400518164) (lf 7453223277486374420500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 1126015363751788626) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 7379472340983537303592) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 1062926485121237000) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 7231925400095752077334) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 270361) (lf 9298140893534214635566) (lf 270361) (lf 270361)) (node (lf 1153025970829459632) (lf 891803990382395400) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 106390194915959185433296928) (lf 7231889378995314442276) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457359)) (node (node (lf 6936768500368374268044) (lf 9372062995410194464846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 6272640659568023879692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 9224471006431507546150) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 6346391613663047041048))) (node (node (node (lf 13758505101) (lf 7896161310237346398232) (lf 13758505101) (lf 13758505101)) (node (lf 65424633258023) (lf 1157554857747251238) (lf 65424633258023) (lf 65424633258023)) (node (lf 8117540287063797563540) (lf 7305676346494193844244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372081034555501002938)) (node (node (lf 84628054252200188107194376) (lf 8043600163634562908200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 78073244532744) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 6125057707475405668378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293467)) (node (node (lf 100617059377319) (lf 9372062981116543303732) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 909824986230177800) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 9002902910864219226148) (lf 1941733) (lf 1941733)) (lf 3539297)) (node (node (lf 11745452199) (lf 141303082745889) (lf 11745452199) (lf 11745452199)) (node (lf 14027448463) (lf 7453376395475658784780) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200477232) (lf 9224434979833511772202) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6420223625954293252120))) (node (node (node (lf 13892837519) (lf 7379454321087469649950) (lf 13892837519) (lf 13892837519)) (node (lf 8120639543) (lf 1157540566243360838) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 8707754996888236507156) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 8043744278822639026216) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 765694402843820040) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9224119719063502241818) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 1400875) (lf 8043744286519220420662) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 1098987168514752520) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 9002776811174164250662) (lf 16711753897) (lf 16711753897)) (lf 3424633)) (node (node (lf 11879702673) (lf 1157554856002420748) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 7305649321597894688782) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 909824989183164466) (lf 66528305913909) (lf 66528305913909)) (lf 7600833261072361553944))) (node (node (node (lf 936845489248256140) (lf 9297996769550045495326) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576115755) (lf 141303082827884) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 7305649325995941199894) (lf 16711885015) (lf 16711885015)) (lf 1056893)) (node (node (lf 34636696838159) (lf 9150548925446248644652) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 1098962979258581000) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 8707755000186771390490) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 59926403964941) (lf 9372026955618059157562) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 6051171644292049518604) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 7748524314949199642662) (lf 15772246187) (lf 15772246187)) (lf 3383707)) (node (node (lf 133053122248883) (lf 1157554856539291668) (lf 133053122248883) (lf 133053122248883)) (node (lf 185823505596499) (lf 9224263827654508593166) (lf 185823505596499) (lf 185823505596499)) (node (lf 8523817079) (lf 1098986069137719364) (lf 8523817079) (lf 8523817079)) (lf 7600869289869380583448)))) (node (node (node (node (lf 1368215) (lf 8855337958876459368472) (lf 1368215) (lf 1368215)) (node (lf 101716973625493) (lf 1157532867380150308) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 9224110708565712601108) (lf 121510330785989) (lf 121510330785989)) (lf 69827243499579)) (node (node (lf 1252047979033067543) (lf 7600842277067709333544) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010609527555859234970) (lf 666610811518697480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 7748515298953851863062) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 1315079681447624741) (lf 7527091336166825705524) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5704884293) (lf 91267384262664) (lf 5704884293) (lf 5704884293)) (node (lf 2105567) (lf 765702104525652004) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 1433647) (lf 9371927890719907987540) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7453232280287582666764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734827) (lf 7305793452179133595690) (lf 17114734827) (lf 17114734827)) (lf 6862900447727854010392))) (node (node (node (lf 1171471) (lf 9150548914451132366872) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1157533967294447658) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 9224137730163476873236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727732084845)) (node (node (lf 118757524684948) (lf 7600896320263237877800) (lf 118757524684948) (lf 118757524684948)) (node (lf 16980091067) (lf 747678904554258440) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 7748371185964799000602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178789)) (node (node (lf 100067236446375) (lf 9371783759039157452854) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 97864454127624) (lf 117661570236615) (lf 117661570236615)) (node (lf 16443613413) (lf 8707773020082839044132) (lf 16443613413) (lf 16443613413)) (lf 3375473)) (node (node (lf 12819226791) (lf 141298384551944) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 9224263826554996965388) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974481) (lf 7748515314347014651954) (lf 1974481) (lf 1974481)) (lf 7379454317788934766616))) (node (node (node (lf 1187857) (lf 7895963155152276619294) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 108860309160006) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 909808496508747796) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089087)) (node (node (lf 14832328853) (lf 9372080988917983051816) (lf 14832328853) (lf 14832328853)) (node (lf 12819325111) (lf 909809593067159560) (lf 12819325111) (lf 12819325111)) (node (lf 1810637) (lf 7748398207562563272730) (lf 1810637) (lf 1810637)) (lf 3195187)) (node (node (lf 163831125229611) (lf 9298140897932261146678) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416455883) (lf 1098989367538040840) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354744303784) (lf 7305712385186817523750) (lf 136354744303784) (lf 136354744303784)) (lf 3162491)) (node (node (lf 16174686381) (lf 1157506477624295438) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 7453232281387094294542) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 1062947376514039858) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6862972505321892069400))) (node (node (node (lf 3556974613) (lf 7896107270340352737310) (lf 3556974613) (lf 3556974613)) (node (lf 67623924949019) (lf 141304022384758) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 9224110709665224228886) (lf 14564368537) (lf 14564368537)) (lf 2105597)) (node (node (lf 86441664369572614550798350) (lf 9372026947921477763116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056829) (lf 765702099425329160) (lf 1056829) (lf 1056829)) (node (lf 17114587351) (lf 909811795043631130) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 97318390292645) (lf 9372026963314640552008) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 7231790286609372577804) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 9224263840848648126502) (lf 62129722466349) (lf 62129722466349)) (lf 7895981161854204739600)) (node (node (lf 64325255864371) (lf 738672804677034006) (lf 64325255864371) (lf 64325255864371)) (node (lf 119861130461395) (lf 6051207677487115059220) (lf 119861130461395) (lf 119861130461395)) (node (lf 8121147447) (lf 909835984299442246) (lf 8121147447) (lf 8121147447)) (lf 7379517368183718068248))))) (node (node (node (node (node (lf 303113) (lf 8043600154838469885976) (lf 303113) (lf 303113)) (node (lf 93089501971846011145191444) (lf 1157540563022135318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 6051225691885624573972) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1062958371630317638) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295441557) (lf 9371864810638310735902) (lf 14295441557) (lf 14295441557)) (node (lf 138001394393243) (lf 738667307118723080) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905995) (lf 7453232285785140805654) (lf 52232909905995) (lf 52232909905995)) (lf 3252619)) (node (node (lf 122608365592731) (lf 7527172397661583638574) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105535) (lf 945846087204503560) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 7231871364596804927524) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260747)) (node (node (lf 130303739125901) (lf 9371927886321861476428) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 6125012663782550487052) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441399271468) (lf 8707809049979369701414) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 9298077826646756917264))) (node (node (node (lf 2751602697) (lf 9371864807339775852568) (lf 2751602697) (lf 2751602697)) (node (lf 9002857885867424759956) (lf 1157554857613033508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 7453232284685629177876) (lf 134704738771141) (lf 134704738771141)) (lf 139105067229371)) (node (node (lf 118209782161559) (lf 7822230227550390878248) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227823600260169882) (lf 801718802353078280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 7748524306153106620438) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 98967590600869) (lf 7896107282434980642868) (lf 98967590600869) (lf 98967590600869)) (node (lf 1026937276964864197) (lf 909820588183601160) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105561) (lf 7305793448880598712356) (lf 2105561) (lf 2105561)) (lf 3318163)) (node (node (lf 11142112670088899674150) (lf 9372062999808240975958) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 52232104534031) (lf 9224119711366920847372) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654084772046) (lf 9002902914162754109482) (lf 139654084772046) (lf 139654084772046)) (lf 7895918115857467949080))) (node (node (node (lf 1215997190170869775) (lf 9372062965723380514840) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 855785096552530086) (lf 1157554858552557618) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 47834326425623) (lf 7453367392674450538516) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658419772)) (node (node (lf 155035032076315) (lf 7896107275837910876200) (lf 155035032076315) (lf 155035032076315)) (node (lf 16980091053) (lf 945837291111350280) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 7231871359099246788634) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 101716168335525) (lf 9371846809433940754486) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512069) (lf 1062957271447273480) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 9224317882944665042980) (lf 15369543845) (lf 15369543845)) (lf 3506545)) (node (node (lf 7583703087) (lf 1157506477490077708) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 7231790287708884205582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 7453376416366379712562) (lf 16846315731) (lf 16846315731)) (lf 8043537104443686584344))) (node (node (node (lf 82209907429036952849072140) (lf 7379481342685233922078) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 141300801126474) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 6125012669280108625942) (lf 8120901719) (lf 8120901719)) (lf 17114816735)) (node (node (lf 120956615032972) (lf 9371765739143089799212) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819292319) (lf 738675003700232200) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 9224173762259030786074) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 128655344107691) (lf 7896107285733515526202) (lf 128655344107691) (lf 128655344107691)) (node (lf 128657491853515) (lf 115456640434184) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726091) (lf 7453367402570055188518) (lf 15906726091) (lf 15906726091)) (lf 3309947)) (node (node (lf 32439284441139) (lf 1157554856136638478) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 7231925395697705566222) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 8707755023276515573828) (lf 139104664330421) (lf 139104664330421)) (lf 7895990173451506008088)))) (node (node (node (node (lf 565261) (lf 7379535382582227583000) (lf 565261) (lf 565261)) (node (lf 101716973740197) (lf 1157562553255018518) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 6567779561946705330196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528070710125068344) (lf 1062960570653573194) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1237015) (lf 9372026940224896368670) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 891789696731021320) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 7231889371298733047830) (lf 50033349713947) (lf 50033349713947)) (lf 3416479)) (node (node (lf 999903581552459918) (lf 8043681231726390607918) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1515697) (lf 765703198936973320) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 8707610890496253411364) (lf 761945) (lf 761945)) (lf 3457357)) (node (node (lf 103915460010125) (lf 9372062994310682837068) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 7748371178268217606156) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 9003074048749571244070) (lf 139104127393965) (lf 139104127393965)) (lf 9372062961325334003728))) (node (node (node (lf 1155085) (lf 9150512885654113337368) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1157518573862993958) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 747678909923115028) (lf 121510330671253) (lf 121510330671253)) (lf 138005018534075)) (node (node (lf 48929945346057) (lf 7600878305864728363048) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107771) (lf 945833992576417800) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 7748542320551616135190) (lf 138003407855771) (lf 138003407855771)) (lf 3195163)) (node (node (lf 1368103) (lf 9371900851529957670964) (lf 1368103) (lf 1368103)) (node (lf 125358554316997) (lf 93466407550984) (lf 125358554316997) (lf 125358554316997)) (node (lf 1990885) (lf 7453376408669798318116) (lf 1990885) (lf 1990885)) (lf 3473761)) (node (node (lf 11879702695) (lf 9372063014101892137072) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 801717707405148172) (lf 14027448523) (lf 14027448523)) (node (lf 139653681889454) (lf 9224281857446180896810) (lf 139653681889454) (lf 139653681889454)) (lf 9297870665461944008728))) (node (node (node (lf 13892722831) (lf 6641584558137745408030) (lf 13892722831) (lf 13892722831)) (node (lf 855784546461073558) (lf 1157536168062566468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 9224254823753788719124) (lf 119311441748167) (lf 119311441748167)) (lf 139105067180221)) (node (node (lf 12550660251) (lf 7822347321140702724136) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 693636807732150280) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 8707610884998695272474) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 11879653541) (lf 9371864823832450269238) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 909835981346619400) (lf 14564270277) (lf 14564270277)) (node (lf 16175112393) (lf 7305676356389798494246) (lf 16175112393) (lf 16175112393)) (lf 3252619)) (node (node (lf 7583703057) (lf 1157532865769537548) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 7231817309306648477710) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 891810590673649714) (lf 2007157) (lf 2007157)) (lf 9371702677753190219800))) (node (node (node (lf 114910844559501) (lf 9371765731446508404766) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622809) (lf 141301337997394) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 6125057705276382412822) (lf 8120901657) (lf 8120901657)) (lf 1153061709118423230)) (node (node (lf 1302559) (lf 7896161321232462676012) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 891797393312530440) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 9224254827052323602458) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 24741897609229) (lf 9371900854828492554298) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 134148338384904) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925291) (lf 882796794349125670) (lf 1925291) (lf 1925291)) (lf 3441021)) (node (node (lf 102816619602099) (lf 1157516373631746068) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 882783600209592334) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150688575524852891828) (lf 909834884787814468) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9371729699350954491928)))) (node (node (node (node (lf 1237135) (lf 7822320290746845429784) (lf 1237135) (lf 1237135)) (node (lf 99517816152213) (lf 1157559254988521498) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 7748371182666264117268) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979483) (lf 1099008059370274924) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447049751) (lf 7600833269868454576168) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001260109995) (lf 1098955282677071880) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 7305712376390724501526) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 270353) (lf 9298239972726016966702) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 909818389160312840) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 7305676355290286866468) (lf 1827037) (lf 1827037)) (lf 3162451)) (node (node (lf 8707709976289488486564) (lf 9372081009808703979598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 6567788564747913576460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 1125991174495977510) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 6420178589958019465240))) (node (node (node (lf 112711552868493) (lf 9298113859841822457880) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 1157559255793827878) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406036) (lf 7453250299084138692628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372081034554964132026)) (node (node (lf 119307280507029) (lf 9150404808059149271080) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107381) (lf 675621309442588680) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 7231862351899992031258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326235)) (node (node (lf 11745435815) (lf 7379535399074901999670) (lf 11745435815) (lf 11745435815)) (node (lf 13893181639) (lf 945853783786012680) (lf 13893181639) (lf 13893181639)) (node (lf 2007269) (lf 891802894092255268) (lf 2007269) (lf 2007269)) (lf 3178861)) (node (node (lf 105015105904783) (lf 17247944737) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 7748524300655548481548) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132188794928) (lf 9224471008630530801706) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6641584554839210524696))) (node (node (node (lf 13892968591) (lf 7527028273677414498334) (lf 13892968591) (lf 13892968591)) (node (lf 8120639541) (lf 1157554859894734918) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176198) (lf 9002902902068126203924) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445872513900345000124)) (node (node (lf 119859250970779) (lf 9150548923247225389096) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228243487) (lf 801723200399654920) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 6567806586843004485658) (lf 16980353237) (lf 16980353237)) (lf 3506477)) (node (node (lf 32438747504683) (lf 8855401025763917086774) (lf 32438747504683) (lf 32438747504683)) (node (lf 181424653697099) (lf 108859570569224) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355549839560) (lf 765703204037279782) (lf 136355549839560) (lf 136355549839560)) (lf 3449251)) (node (node (lf 16174686383) (lf 1157559254048997388) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 738668412133474318) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 9224281861844227407922) (lf 68727329169461) (lf 68727329169461)) (lf 7895981166252251250712))) (node (node (node (lf 114361021636750) (lf 7527172388865490616350) (lf 114361021636750) (lf 114361021636750)) (node (lf 67624193450035) (lf 1157562559026380908) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 7453223278585886048278) (lf 14564384921) (lf 14564384921)) (lf 1056889)) (node (node (lf 52228882882575) (lf 9298122878036193493036) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 84670314397704) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 9002902905366661087258) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 59926403915789) (lf 9372062984415078187066) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 6124958620587021942796) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8707755006783841157158) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 133053390684339) (lf 1157559254585868308) (lf 133053390684339) (lf 133053390684339)) (node (lf 120410953392339) (lf 7748542316153569624078) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 1126007667170394180) (lf 69827109511255) (lf 69827109511255)) (lf 7896017195049270280216)))) (node (node (node (node (lf 1630359) (lf 9150485864056349065240) (lf 1630359) (lf 1630359)) (node (lf 134702591025317) (lf 891802890870751265) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 6272640663966070390804) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936701104186)) (node (node (lf 1252047979033116695) (lf 7895990182247599030312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9224227824150620029098) (lf 675618010907656200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 9002893895968383074326) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 99517413531813) (lf 8855256909476329340980) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 1125991174495322120) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 9224137738959569895460) (lf 1810649) (lf 1810649)) (lf 3293523)) (node (node (lf 26941189349415) (lf 9372026969911710318676) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 7748380185467472363532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175161551) (lf 882798993372381226) (lf 16175161551) (lf 16175161551)) (lf 7379409281792660979736))) (node (node (node (lf 25840603766799) (lf 9298122867041077215256) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957911) (lf 1157536166317735978) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 7231925398996240449556) (lf 1761367) (lf 1761367)) (lf 68727732019293)) (node (node (lf 118759605084310) (lf 7822257249148155150376) (lf 118759605084310) (lf 118759605084310)) (node (lf 12685058221) (lf 801722100888010760) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 738675009203240986) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 1384489) (lf 7822320307239519846454) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1125997771565187080) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 9002920925262728740900) (lf 15906676933) (lf 15906676933)) (lf 3408241)) (node (node (lf 11745419407) (lf 141300532297736) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 909804098462236684) (lf 13893197967) (lf 13893197967)) (node (lf 1974449) (lf 8707746006181656166450) (lf 1974449) (lf 1974449)) (lf 7527028270378879615000))) (node (node (node (lf 9346855575561) (lf 8043537107742221467678) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 141300532691014) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 9224281845351552991252) (lf 999917878962077846) (lf 999917878962077846)) (lf 69827243728959)) (node (node (lf 12684845197) (lf 8855220876281263800364) (lf 12684845197) (lf 12684845197)) (node (lf 12819325103) (lf 945838390622994440) (lf 12819325103) (lf 12819325103)) (node (lf 2072797) (lf 9224137733462011756570) (lf 2072797) (lf 2072797)) (lf 3227955)) (node (node (lf 102816082665643) (lf 9372026953419035902006) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 111058593857544) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549610152) (lf 8707664934791293583398) (lf 136355549610152) (lf 136355549610152)) (lf 3187075)) (node (node (lf 11879653521) (lf 1157507577135939598) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 7748380186566983991310) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 9224434984231558283314) (lf 139104933028083) (lf 139104933028083)) (lf 7379481339386699038744))) (node (node (node (lf 5704458261) (lf 8043681222930297585694) (lf 5704458261) (lf 5704458261)) (node (lf 67623924883483) (lf 639588113840177160) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885001) (lf 6272640665065582018582) (lf 16711885001) (lf 16711885001)) (lf 2105593)) (node (node (lf 86441664369572614550765582) (lf 9298276000423524368428) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 801730896981164040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 945840592062660634) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 97318390292621) (lf 9372062992111659581512) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 7305577262904345001996) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 7748542329347709157414) (lf 68726792233005) (lf 68726792233005)) (lf 6715398548333900709904)) (node (node (lf 29140480991253) (lf 1157516373765963798) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055269994707) (lf 6124994653782087483412) (lf 133055269994707) (lf 133055269994707)) (node (lf 66528440148023) (lf 9224281872839343685702) (lf 66528440148023) (lf 66528440148023)) (lf 7527091320773662916632))))) (node (node (node (node (node (lf 565257) (lf 9150404799263056248856) (lf 565257) (lf 565257)) (node (lf 93091568025198314593337380) (lf 1157554856673509398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 7231817312605183361044) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1098987168649347142) (lf 2039929) (lf 2039929))) (node (node (lf 117110136316053) (lf 8043744273325080887326) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 747674506507681800) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626341195859) (lf 7748380190965030502422) (lf 67626341195859) (lf 67626341195859)) (lf 3285391)) (node (node (lf 855771350710796430) (lf 7600959373956556062766) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548473) (lf 1062939679260966920) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 7305658340891777351716) (lf 778333) (lf 778333)) (lf 3293515)) (node (node (lf 97318390243469) (lf 9298239989218691383372) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 6125057699778824273932) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 9002956955159259398182) (lf 139104396091597) (lf 139104396091597)) (lf 9371864802941729341456))) (node (node (node (lf 4899086345) (lf 7822347312344609701912) (lf 4899086345) (lf 4899086345)) (node (lf 9002839869819446395028) (lf 1157559255659610148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 7748380189865518874644) (lf 119311307415701) (lf 119311307415701)) (lf 139105067032763)) (node (node (lf 118209782210711) (lf 7896017203845363302440) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 882783596853706760) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 9002902903167637831702) (lf 138003676356763) (lf 138003676356763)) (lf 3408153)) (node (node (lf 125355869667493) (lf 8043681235024925491252) (lf 125355869667493) (lf 125355869667493)) (node (lf 116561924391109) (lf 945849385739436040) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 7453367401470543560740) (lf 2105553) (lf 2105553)) (lf 3375457)) (node (node (lf 97318524510375) (lf 9372081014206750490710) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720623686) (lf 7305676342096147333132) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139654084772014) (lf 891806192627138602) (lf 139654084772014) (lf 139654084772014)) (lf 8043492068447412797464))) (node (node (node (lf 1216014783430656015) (lf 9372080980121890029592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 855785096552530070) (lf 1157559256599134258) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426781003799) (lf 7748515297854340235284) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658288700)) (node (node (lf 155037179559963) (lf 9150485872852442087464) (lf 155037179559963) (lf 155037179559963)) (node (lf 2072765) (lf 1098959680723648520) (lf 2072765) (lf 2072765)) (node (lf 8389369941) (lf 7305658335394219212826) (lf 8389369941) (lf 8389369941)) (lf 3260715)) (node (node (lf 11342766245) (lf 7896125297933001785398) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1098986069003108360) (lf 14027399367) (lf 14027399367)) (node (lf 974919) (lf 1125990074984349732) (lf 974919) (lf 974919)) (lf 3539313)) (node (node (lf 3288702993) (lf 1157515273583230988) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 7305577264003856629774) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 7748524321546269409330) (lf 16846315699) (lf 16846315699)) (lf 8855193843688383250456))) (node (node (node (lf 82209907429036952849055752) (lf 7379508364282998194206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 1157562556744679498) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 6272586621870053474326) (lf 8120901717) (lf 8120901717)) (lf 17114816703)) (node (node (lf 120958896783508) (lf 7896125292435443646508) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325175) (lf 747682203089190920) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 7305793443383040573466) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 128655344124075) (lf 8043681238323460374586) (lf 128655344124075) (lf 128655344124075)) (node (lf 128657491869899) (lf 1126015363751493640) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726059) (lf 7748515307749944885286) (lf 15906726059) (lf 15906726059)) (lf 3342715)) (node (node (lf 168228903354419) (lf 1157559254183215118) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027399313) (lf 7305712371992677990414) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513108) (lf 9002902928456405270596) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043564126041450856472)))) (node (node (node (node (lf 303125) (lf 7600896311467144855576) (lf 303125) (lf 303125)) (node (lf 101716973740181) (lf 1157516374034399258) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 7231862348601457147924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114393) (lf 1098989367672602698) (lf 16712114393) (lf 16712114393))) (node (node (lf 30238650343447) (lf 9372062969021915398174) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610987) (lf 909804095508938760) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694811) (lf 7305676347593705472022) (lf 67626072694811) (lf 67626072694811)) (lf 3449251)) (node (node (lf 999903581552427150) (lf 9150485876150976970798) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2105529) (lf 801731996492808200) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 9002758795676143108132) (lf 761937) (lf 761937)) (lf 3490125)) (node (node (lf 130304812884133) (lf 9372081008709192351820) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 9002749775282748817420) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 1062940779444273190) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 9372080975723843518480))) (node (node (node (lf 42334217707533) (lf 9298086838244058185752) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 1157533967026012198) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 9224119715764967358484) (lf 134704470204565) (lf 134704470204565)) (lf 9372081034555501134042)) (node (node (lf 84628054252200188107210772) (lf 7822239234749645635624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 1062927584632881160) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 909809596020375574) (lf 138003407790235) (lf 138003407790235)) (lf 3244315)) (node (node (lf 3691372583) (lf 8043744285419708792884) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 882803388063301640) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7748524313849688014884) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 11879702671) (lf 9372081028500401651824) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 7305793435686459179020) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 945849388155682858) (lf 1974385) (lf 1974385)) (lf 9371657641756916432920))) (node (node (node (lf 113811198713999) (lf 6715371534432717832222) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 1157554859760517188) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 7453376399873705295892) (lf 119311441748119) (lf 119311441748119)) (lf 139104664527069)) (node (node (lf 14698143899) (lf 9150512894450206359592) (lf 14698143899) (lf 14698143899)) (node (lf 4228309039) (lf 738672804676943880) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 9002758790178584969242) (lf 16980353243) (lf 16980353243)) (lf 3391789)) (node (node (lf 12416524453) (lf 7896161326730020814902) (lf 12416524453) (lf 12416524453)) (node (lf 972891882211819716) (lf 945864778902454280) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15369576617) (lf 7748398214159633039398) (lf 15369576617) (lf 15369576617)) (lf 3375481)) (node (node (lf 11879702701) (lf 1157533965281181708) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 6125057700878335901710) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 9224263847445717893170) (lf 68727597867093) (lf 68727597867093)) (lf 6420241640352802766872))) (node (node (node (lf 96766755192972) (lf 7379535385880762466334) (lf 96766755192972) (lf 96766755192972)) (node (lf 1531963) (lf 1157562557281550418) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 6272631657866327261206) (lf 14564384981) (lf 14564384981)) (lf 2105473)) (node (node (lf 17044242358287) (lf 8043744281021662281772) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371806279240076607646) (lf 909811792090447880) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 7453376403172240179226) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 59926403964965) (lf 9298122885732774887482) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 1126034055449444360) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 9224254833649393369126) (lf 16846250187) (lf 16846250187)) (lf 3473789)) (node (node (lf 133603213631667) (lf 1157522970701611028) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823237144659) (lf 9002902898769591320590) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298262528114529304756) (lf 945863681806843972) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6715425574329711493144)))) (node (node (node (node (lf 1368207) (lf 7896107267041817853976) (lf 1368207) (lf 1368207)) (node (lf 134702322573477) (lf 141297579900954) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 9002749779680795328532) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 1126029657402949740) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252030385236410391) (lf 6715398561528040243240) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001260109979) (lf 76973732888584) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 7748434234160559046678) (lf 121510733439131) (lf 121510733439131)) (lf 3383707)) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 945847186716147720) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 7453250307880231714852) (lf 1827033) (lf 1827033)) (lf 3195219)) (node (node (lf 8707709976289488486540) (lf 9298122900026426048596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 7231871351402665394188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 7231925411090868355114) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 6641539518842936737816))) (node (node (node (lf 13758734477) (lf 9371900836136794882072) (lf 13758734477) (lf 13758734477)) (node (lf 65425170161687) (lf 141298385207334) (lf 65425170161687) (lf 65425170161687)) (node (lf 9002984002601856041108) (lf 7748398204264028389396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298289549712696230074)) (node (node (lf 119309428007061) (lf 9371765736944066543656) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107373) (lf 693635708220506120) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 7305649328194964455450) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 12282306727) (lf 8043618185729653817398) (lf 12282306727) (lf 12282306727)) (node (lf 14430052551) (lf 1062947375842476040) (lf 14430052551) (lf 14430052551)) (node (lf 1876165) (lf 9224263839749136498724) (lf 1876165) (lf 1876165)) (lf 3244397)) (node (node (lf 12819226795) (lf 141296773742600) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 9002902897670079692812) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 1125993373519233066) (lf 1974509) (lf 1974509)) (lf 6715371531134182948888))) (node (node (node (lf 113811198828687) (lf 7600815249972386922526) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 1157559257941311558) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 891794097999233044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513899808129212)) (node (node (lf 10403094669) (lf 9372026945722454507560) (lf 10403094669) (lf 10403094669)) (node (lf 8523341871) (lf 882787994900283400) (lf 8523341871) (lf 8523341871)) (node (lf 1810645) (lf 7231889373497756303386) (lf 1810645) (lf 1810645)) (lf 3359023)) (node (node (lf 163830319906859) (lf 9298122883533751631926) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459003467) (lf 1126008766681628680) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549839528) (lf 9224137740059081523238) (lf 136355549839528) (lf 136355549839528)) (lf 3473785)) (node (node (lf 11879686313) (lf 141296640376844) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 7231871352502177021966) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 945853786202193970) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 6641611576436974796824))) (node (node (node (lf 114361021636748) (lf 7600959365160463040542) (lf 114361021636748) (lf 114361021636748)) (node (lf 32439015923739) (lf 141303619698804) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 7748371183765775745046) (lf 14564368585) (lf 14564368585)) (lf 1056881)) (node (node (lf 86441664234464075638292494) (lf 9371909854331165917228) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499769) (lf 1125984577425457160) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 891797396534116378) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 90671650296583557193433100) (lf 9150539933640156676168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 6051198665889813790732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 9002902911963730853926) (lf 68727060930637) (lf 68727060930637)) (lf 3506559)) (node (node (lf 133053390700723) (lf 141297177247764) (lf 133053390700723) (lf 133053390700723)) (node (lf 133605361361107) (lf 909805197973864462) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 7748542346939895201862) (lf 69827109511223) (lf 69827109511223)) (lf 9297969744653746339864)))) (node (node (node (node (lf 1630375) (lf 9298059816646293913624) (lf 1630375) (lf 1630375)) (node (lf 103915996881045) (lf 891802894830452772) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 6567788569145960087572) (lf 134704470319301) (lf 134704470319301)) (lf 1702428837122097210)) (node (node (lf 118208171548823) (lf 6715425583125804515368) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 738668406630367240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356819) (lf 882787998256103446) (lf 138003676356819) (lf 138003676356819)) (lf 3440913)) (node (node (lf 125905692598437) (lf 9297978767246163886132) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 801734195516096520) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 7231925407792333471780) (lf 1810641) (lf 1810641)) (lf 3342675)) (node (node (lf 26941189349391) (lf 9372062998708729348180) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 8707610877302113878028) (lf 1695823) (lf 1695823)) (node (lf 16175161519) (lf 9224254835848416624682) (lf 16175161519) (lf 16175161519)) (lf 7526983234382605828120))) (node (node (node (lf 43432789811215) (lf 9371909843336049639448) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015642841255) (lf 1157554858015686698) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587207) (lf 7305712375291212873748) (lf 48934106587207) (lf 48934106587207)) (lf 68727732019261)) (node (node (lf 118759605084308) (lf 7896044225443127574568) (lf 118759605084308) (lf 118759605084308)) (node (lf 1548469) (lf 882786895388639240) (lf 1548469) (lf 1548469)) (node (lf 6241869909) (lf 9224110711864247484442) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 22542605918217) (lf 7896107283534492270646) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 891820483057057800) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676901) (lf 909817292601770020) (lf 15906676901) (lf 15906676901)) (lf 3441009)) (node (node (lf 12819226767) (lf 141300800765960) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 945832895481266188) (lf 14966972615) (lf 14966972615)) (node (lf 16846332147) (lf 9002893911361545863218) (lf 16846332147) (lf 16846332147)) (lf 7600815246673852039192))) (node (node (node (lf 26939175854089) (lf 9150341752166807830558) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 1157562556476244038) (lf 12416639129) (lf 12416639129)) (node (lf 999917328870719638) (lf 945837293527777300) (lf 999917328870719638) (lf 999917328870719638)) (lf 115457138711704186634616894)) (node (node (lf 14832328845) (lf 9297942734051098345516) (lf 14832328845) (lf 14832328845)) (node (lf 12819325087) (lf 1062931982679457800) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 7231925402294775332890) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 102266259734699) (lf 9372062982216054931510) (lf 102266259734699) (lf 102266259734699)) (node (lf 1053962173398221003) (lf 1126010965704917000) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664285675688) (lf 9002812839971183280166) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3219847)) (node (node (lf 16174686377) (lf 1157516373229092878) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 747675611388231694) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 1125997771565744178) (lf 136905641320629) (lf 136905641320629)) (lf 7527055291976643887128))) (node (node (node (lf 46732801155093) (lf 9150485867354883948574) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 666609712007053320) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 6567788570245471715350) (lf 14564270233) (lf 14564270233)) (lf 2105585)) (node (node (lf 87421577519247) (lf 9372062976718496792620) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 882795691481792520) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1125984577426210842) (lf 17114587343) (lf 17114587343)) (lf 3162443)) (node (node (lf 103915460059301) (lf 9371900864724097204300) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 666609718583787532) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868428) (lf 8707773021182350671910) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 7896026197850478526480)) (node (node (lf 64324987412517) (lf 1157518572789252118) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 7231799298206673846292) (lf 133055538430163) (lf 133055538430163)) (node (lf 8523800663) (lf 9002956972751445442630) (lf 8523800663) (lf 8523800663)) (lf 7600878297068635340824))))))
set_option maxRecDepth 524288 in
private def p27362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8236ac4c50af61b52752c149182d312628b83c4982f0cd401046d18cf619f433f87ad0f561ea426382b30b9e119c2bc841302f21c8c3aa86d094370afc0eb8ea5023a00dc50d8b8f8a9e0cb2190c0050002001c001811500c2017c0128023004e03040778861040a1e743c887971d8a2e3c76a82a705860b1c3c987ad0e1e3b5c3cf84db1db21e8c2ea8c49181e305c1908eda989304ac2a2854318913b6618f8c0f0876150c0954ed581ce0c4c26d84dd03ae1e7c3d6879305621c3a5c7c0ef00460014000800700060454030805f004a009c0608861040a1e5c3ce87911daa0a9c16182c701c21e4c3d6870f0f3e3b6418f83210f4604ac2ea8b8f1db7154c2f84ed99712153c0954ed788c211c423e84770f4a1eac3d182550ba6131c224470f899215f436ac17906f21b54398870e9dab045402f802301de001400080070006018401280270182218410287971d8a1e743c8808d0626075c0ef81d10f261ea474082af0cee01043d08ed31d9203a425e84d709b613743d1879f0f5a17542be81790c961b4c3a1876e9d93038c7644ed38cee0abc000800509be13cc27f84f90f4e1ebc3d282d71da2025c35186830d5a03140aa861b02ee198476586cc9da309443018ecf85fa394c766c6eb1d971dcc3b84ec987b214a4763c47701153b1600180050cde19e433d867d0f5e1eb43d582b10ba2095410586e50d1a1bb417e82cd05a6031404b8ec38d5a1d7e3af86a29d8319bc33c867b0cfa1ebc3d687ab05ae3a5615882551d27174475d4205800a00040038003022a018402f80250046009c06080ef10c2023401d810702120b7c17282e905da3a4c74a82c905fe145428b851909ee13f428080e701d23af475f867103ca21d475482050f6601043df4ea98fba010440942058112186c1818023000a08140a8854f0aa6007c1fd834f1c720cb401b815f0dce3aa47438d2304ee346a743c5f70c0620ea373cd45091a3502102c08d000e085408e8881028e057c7438549046237020f2c2a904a2079417e86e704093afe3f6804110613af63ec80410ffd22060a38345004121d63eb80410fe52186046803b017202f423085170a3a149423d847f090211d4084885310f621e443f86750106219c2e982550346112426284c710ea2204163831301d20b2401b8861055e3aee10582fd0dcf1b943b586ec889319d420987210d1a1ca43a88513089218220d1c1d703a2218474082af04161b94373868d0d1e1bb436882fd034605da75cc3f11d6f032c38c86af8e9a1aba75ac01f069d286e50d83129b2f09ec6cb4eb38a6e0caa758c1290a7e15140cb8b9702ba04ea757c5510f513ab62b88eab851e059a754c28b047e171c0fb4ea78a8a04aa752c1d7057a04744e383129d470adc0fa4a2b94560c4a750c0bd0a4a0c4a732c5bf1cc93a7e08e82bd04453a762b18e9b8a6614c274cc2bd03ae0c4a74bc53f0a8a0e4a74ac03b02120ba428b84f70a0202f43f3804110553a4e01d810905be0ba428b8501017a3a4640780410fb5214642882690f353a3e2b481bb0cce16b24f6c9ed06253a3626c86589d171f2c73988c8947328e41894a2d945a0c4a744c56f0a613a1e6ac82771a953a1616d829a9d07086c0a281289d03219473987949cff0fcc71ece3d0d4539f63588e7b8e721b1a73cc3551cef388c0ac4e758b8e14c2739c47f017939c600f8d2e8e030b7c083469980920d5434c875f0e0139be1f88e6d86ae39ae71d87189cd3032c30f86b31ccf1c943b24e658ae214c2731c269017939862b685309cbf15cc1b34e5d8ade0d9a72bc5c71cad396e2b583669cb315b414a81669caf15a42984e558ad21692331c67109d6198a729c6710cc5394633b85b305fa1d043a186f09c9f10841ff468781961ac4343870506b1393638c87618e9a1d823a5c34506751c762a185308e231cec3b987108d130fc438e85db0d121d2a725c1f103ee171c6a3821518c5392636087358eba1cd2340c6c10d021cd42c24e47844204aa381c12d0cfe19ec33c8311060a15a438185c70c620a542d285a700aa0702722c1a102b51a2e34586ca9c870d64711815a8e0715243814e2b81de032c02486ad12371d7c34c47038a360c1433c85690cfe1c0c2d3830b0cf614b4318829b037218bc2d2812d061e091429385211492152c52e85350a7214cc29b83b714ee088c5148a73072612cc0ff8e3f1c56246a71fc5270a3612a400e83c48e0715a433f86790b4a38fc18285690cfe19ec33c830b073e390c31a862f04de0a6c2df85c50b4e05742a5854914da285c52e8a77076e299424683590e061a1436e81e91c4e07e40958a289c87390c1db854b0a922972721c5690a42146c2598e418b8a14c271fc549149138f63af87169c771d343814e318cfe19ec7184e3987060cb2719c67f0cf638ca71bc1e91c5a0fc271ac7250e3900be01789d28e371ce438d4e3383061642718c3810b1d38be1f981eb1c5b1c7439286e09c5708cc714491f8ebe1b6a48ec07f13e9246e33f867b123624742bb891e9c5308c450546bb8eba1aea713c1ff03d1389639c86de922b19f433d82170bd1237633f867b122a2372711c6c91c431c943834e1f86da0d5a37cc75d0df1245633f867b0af615f448a48dd91be15dc46e46c58e9a1b1270ec54914c91af63af86bc9c3719fc33c81b30b4d) (q (ReplayFast.packedGroup 6 0x16aa460c231185921060fb8e4b0b86171c30d86170caa210245ec115117a1ed43e687bf0f7219c402082cb0f661edc09c824a917b22f433888550aa6208245ec115117a22fc36b48bd822a00ec45e81d110ea3a441658ebd117f04dc12548bd8626037406c88b196f622045bb48a982420cb2452c7cf00821f4a42ac6710cea2112399c27903d51a5634a87328e1b19c436b46f38266090a36bc7fb0fe20b2c4064205811a009c012805f00c2045401d8003000e0014102830104ca09a412f826d020e043c28b84f709fa140c05d86d7019a0214379870d059622cc45884bd115d1c3645f88c1097a22f2379c8a9114a12f445346d78ce219d446c46ad85a63b42351c91f0d4518963478752840b023405c80bd0a2e11ec23f848108ea042408782c905be0b9417680cf0106189434182050ce219d44be42058d5a12fc102892503ca24fa356c92703ca2502341c977124624f433a81e48c4b25a433a896312ca259c25ec4bf04090d7625e84d109ae1e9c3d1820589c23b8204bc11500c2017c0128023004e03bc04b803b011a03041808107040a1e4413587ab000a000c131879704ba1e6433a82cb018a1ab434186a30132119421e88510f3a0c3c183824f00b60d740d285cd0ba617443d187ad09ae11dc32c865501d2189431381f308020a6c21881850da30c7c01c42cb859607921aec11500c2017c0128023004e03bc04b803b011a03041808107040a1e4413187970f3a0abc154879310a20c861868301007608dc3ca80410f42052c60b423782ba04d40e04205860e093c060808d0006001c002826504d2097c1368853109e213442f847f0176021442c85d308ce069415782a91092031420886ad10aa1a0c26286a3089202620d2c67504161b9434686ed0ea20bf411b8608812f03bc06080270046009402f8061022a000c0038001000a218410287910f3a0c8417f8097034a039c26b84db09ba1e8c3cf87ad0da204743c982b306b91b46607822b05f714d419641a5812e0c8418182ff01de008c0028001000e000c08a806100be009401380c110c208143ce879101121e8c3688793034a1e7c1ae82b305f61eb436ac4dd01d10d7636a8eae85f7016c0d280050002001c011802700060454030805f004a03040778861040a1e4419082ff0606025c3688038834b03bc01180050002001c001811500c2017c012802701822184102879106420bfc18180970da21e4c04487a305921e74046803b05f61bcc3d08335182e04b409a8e8106ba05540bb86cd0d2e1b5c0d2435d8006001c3cd80c505c21ab43d786830ce21a8c04c84e90e1a0f7c1e2835d1d1b15442d346f385921e7408a80411d020b8c3cc85510aa61ea43d582531ca10bee0028001000e000c08a806100be00940118027018203bc4308205012e0c8417f84db01d21e4418186d10f2602243d183050f3a023401d82fb05560acc3cd80c50f5a0b6c17082dd0d5a1e643d78e810d06010435187a101320cd430184e90de61c3627987a7097e3b82379c3df078a0e1c1c18e8d044234a2368c08901de1e74060808d023a05442a78411065a007c09a8d251d0201043d083d9069e11c43d2844b1a51104626d803701d1025e19082ff01de008c0028001000e000c08a806100be009401380c110c208143cb809701ce12f426884d709b613743d384110f45025e0028001000e000c08a806100be00940118027018203bc43082050f3a023419087971d8a3a0402087a1060a0bfc3c880970f260abc2a887a91da63b2407484d709b61e8c36a879e812f0c8417f80ef00460014000800700060454030805f004a009c0608861040a1b443d1809701d212f426884db09ba1e9c208c79f0f5a3b5c33985d50de61864323876d0ede1a3c34887230e1a10442468376812f03bc0118205000a00040038003022a018402f8025004e030443086d10f461e7404683211d8a3a0402087a107b20c1407180370f3e131476b86f304de3b6c3d782ef0ce208b404b86a30d061ab406384e51dc21e9423884f90a513b8623183ed0a26103476fc7291dbb1dac3904edb87b20c1416482e709fe1e6429481e508fa19d43d546f385921e6c06282db05c21ab43cc87af0d06094433886a305fa0264379846309d21cbe349872f0a253b1616e8ec50f353b5e2628321059208140028001000e000c08a806100be00940118027018203bc430808d05f60aa43cd80c505b60b8416e86ad0f321ebc740868300821a8c04c846309d2180c28987270e521a5c34687710e16197c1bb8ed589221a1a368c321060a03bc01180050002001c001811500c2017c012802701822184102879d0f22023401d84d708ee1b441378ec51d0201043d083d9182e14a409b84ff05dd3b1616482e305d61e643d78a1b8ce20792368c0050002001c001811500c2017c0128023004e03040778861040a1e7423b83210f22023401d879b018a0b6c17082dd0d5a1e643d78e810d06010435187a101320f6419a8c170c060d3c0a384211a6a11146a1432181de008c0028001000e000c08a806100be009401380c110c208143ce879106420afc36880e709ae136c26e8a1b0f3e1eb43c98ea585661c3a368c0ef00460014000800700060454030805f004a009c0608861040a0c8415f879d0f22023401d80890f46286c3c986d10626074474080411d4a) (ReplayFast.packedGroup 6 0x201426287d90ff90b36046882910f20b321edc08d07b5198e0e8808d0d0a198c1ec8553120e21e43b88803107619d4165881105720b741898679107e17dc3eb4771812a201c34d87710cf2202c2fa87d793ee285c3e7c0d713ad1dc618982eb05ba202c3fc85f503ca2014352c4d110e91a6e12a8675054e0b1c17e88090dda174434686e50415198e0e888790ffe094434d8553105a19d4165880f05720c4c33d8663105d1a6e17582dd1062286c4074685811a1fcc48383db8fea025443c87ee85db00f4046811500761ee43eb82ed08c211c423e84770fca1fa43f1867504aa174c25e84490fce131434c87de85db0f6401e80f501e6045401d85530fd219d412a81330fca025410283db05da19ec3f5866385623a4a176c2ed0a510f6e26884d70fce12f43f142ed84aa19d427984ff0fce1fb42fa81e50fb621f40eb886f0f9d0b5e34b87711ca5079612a867507b504ce1ec84f906661a0c1e286790cfe247a04cc0050002001c001806100be0094011802701da041c04b808d022a1e5c0f2819b03a23b1409987990132154c3d5409981da008c02f81150006001433a825505960b5c3cd804905721a6c18986850cf61a943d680990562174423281a4826704cc12542d784aa19d4165879b05720c4c33c867b0f5e1eb416985f705620bb433141e58f2e023408a803b0f723a040f282d708c211c423e84770f4a1eac3d1867504aa174c25e84490f4e131434c879e85af1e5c76083d90d061e9443d85530f5619d416b487b8d061e943cc85530f5617f426fc3d9066a0d3c4408c1883cb3b1c0f2435d88221e7a0f2c7971d82154c3d5867507b21a0c3d281e505af0b5c1ae852885af095433a84df09e613fc3d387af0bea0b5c43d887d0f360f6e154861b07b521f615c82db062521ee16b82550cea075c3c9886f855e3b3a341c3d909f20ccc294834f09ae136c5c741e58aa602343d587990f4a17f409081a381ae2e444408bb0820f023408a80b9017a39cc041808508c2145c28e8523090211d40d1803d01e6041c0e8868310f221bc0f2825104aa250a43cc2e3117d0796437887903ca19d44bc809512851a0e15c82dd1d4107960f286830552250c2e98eba90f324d404a896490df246404a8924820f045408389091216240c48785d304aa19d422484bd098a2434482835b10c2035c433c399072a14f4195486183aa12ca0d1c08d017a11d424080b9010a020c739887b10f22184433887f0ba6036412a8675034612f4750887d0592034443782a91d751f3633885a30f9927362a2812892fb14e40944977860e0c0414d89698542259e2e381f28f2b010401f879492c70c7c0a78cb4927b0b74189492788e2241e27c833308b922960e7819690ef0c7c1a7423785ba08da43ac4f30a51219623b84348f731ee426046eb83ae1baa130c3d909e61c34130852906b6210623b832c8dd7047415e86ea904313c4294481983a22204406c13502a11f864e683128fb313cc1ec8305099a0d6c294834907891ee6020803f1d011c3626584cd06591bae4f583128d330f7c19a84f30c130d6c1e244e585d60b74171870c89831e8401e87e0859b02543ff42ab831a04aa130c3d9124e14a2102c799007a1f620eac3fb07fa171425b4107820e010401f8864820f21dc01e890681db02340138023004a017c03081150076000c0038005040a03b41278301020e043c26f84f709fa140428180cd03aa1eec3e687c50f861ee433882cd0c360aac130825b0f921ed42fa82a907b7197c176cecd05f90aae3e686710f8612f43e0861b059a1edc30182cb0cbe1ed43b8826701121a5c3e48c4b0e4e119418f851309821ef20eac30d0602045401d826304ba09ac386885503aa04d40e0856d0aa216920eac11510ea3af41658e9081db081404680270046009401d81d505ca0ba407687bb0f6601043df833502760082076c1d505da0ba417282df060a0bfc1648205011a009c011805f00c2045401d8003000e000400280ed0a0204240678699104220343fd870d103219c430d84e5114a0f6c2948461127a20742fb82531082197c3b886970dd61d3c17e86090556173474f87d0927b11e42398815097a205a1edc4e50ce20f6c40d866111631dc434b873b0b65229626b84db01be036c1938b7a8d330f6419a83c50ad63a32076c1d505da0ba41728205012e023401380230076001c0028ebd1d523afc07684fd020a154c743812199d6220465e40ed804608140ea82e9000a000c08a805f05be3a441728ebd05da3afc33882cb10ea009c754830501da023402d803b000e000408480cf116211c423e84771d0e22a41b4893d01ae00dc60c8c4b114a057c09083431c7230e462b8c5b02aa0e8c34c493d88ee11c47488bb117220d0c08e83fb177222940af8bbf175211140aa87e491633afc75e805b0076154c458893d07be17dc454c8a918322dfc4a0c11d007122a604480d7176222a45c848b18a52037c06d88b0927b20b402087e88e1b1c34410492786860f12491c3c5123f15ac2d348d9984222f62a48c4a83ab081404680270046009402f8061022a016c01d8003000e00040028107021e145428d84f709fa140428180cd117a0afc18988d90f761f343e287c30f7e1ee4338861b097a01043e087b30112073c0ea80eb00720c7c72a8c4c91b30afc18981df03a2))) (q (q (ReplayFast.packedGroup 6 0x93c046811500b6048419081350f2607041578299034a17342e886550f59048626b825d04c60c1c074897712c6057401c410784ba010401d8795040a1304083803d012a1f743f284710265041e020879509820974102826b04c60c3c183824f011a04543ce87970f5619d41658851020e1e8c23385d3034a0abc3c9812108e21e9425e84490f4e1314068835c82430f6434186a50f4a12f43d341078f2a13041ec825d040a0c3c01d84d708ee14a434184ff0f4a1ebc30184df0346098c6758cbd06460c840954041861e0c341838301049e023408a803b04ca09a412f826d0082048407a803f0666228445588c7012a19d446282cb08ea22e405d80851186119c2e981a5055e041c449433384da097c1348265061e093c046847f0176021430d83d90d4a198c19988a711aa2344469867508ce174c25f84ea8cc70254459889f115e22d425f84670ba6112230dc30d060e0c0412788cf114622b4466867508ce174c16581a511760abc0838894824309b412f826904ca0c341838301049e0234429884d109e217c23f867501760b2c042885110b2119c2e981a5055e2124083c15d038225dc09680d71d62064a020c04110a600f444c40418082023408a847f01760214083803d112e0254199889c820f0f64352885f10b221741998675097a216a020c041007a00fc44d40419096010442b409981da025c04680270046009402f8061022a016c01d8003000e0004002809902421e443dd803d01e603d401f87b30f7e041c30d866f0cf619f474587c90ce6198c3e046738cfe1f1c04489c513d627c42a2831f024e1ef40c8857713e5186e04687cd0c360f6c238865f8f8602543db8139182d186e15f83d909ae11dc044852901d613e43e180950f6e0b8c18981cf00720c7c60782518a72049a083c08d0f6a041c337867b0cfa3a2c74a87c8820f1ed43dd808d0f9a09443e083db08c211c423e87c30f92025412a85d30f6e112417184c7020e1f2a1edc7c107b21a9419987c5097a1f0a128c7bb08ee0942199c3d909f20ccc294834f09b60a9e29b832c84a31eec1ec808d09ae14a427c87c3012a1edc17182510626073c09284d7054e0f6c76c84e5807203aa1edc0d7171210845c68345088a2e2a153cc05196a108465d8445068a32da128c4d70f760a9c16182c7024a1ec4745870f0f7a0c7c76c80d9196904860468115017202f47398083010a1184292848108ea214c45088c3118e231401e85d304aa025444c84491156131c17188c9020f0b1c18981ad04950266076808d004e008c012805f00c2045402d803b0006001c0008005020e02643ce803d01e603d401f87dd1026074409082bf04a20c4c17187fb05db025440b8339059b04d401042518cde19ec33e881f103a094404486631029094633f881b0cf6207c18289c513e21bac3e880390af20e444f9412183a21fc42728121062619bc33d867d103e3a5440e412185720b1c40f867310f21b5a04cc0050002001c001806100be0094011802701da041c04b808d022a016c01d8099057e094407980f5007e0484230852508e211f423b82ed03a20b3418982eb05ba0b8c368865f100620fc4088e870c3620e43ec83da8cbf0bac1718855011a02543d0880b100e1f642fa83db9152197a176c03d011a00ec17687b8824300fc07a80f3011a045402d803b0d360f6c337867b0cfa1a140908907105a20bc413866388ce198a090c08d10f219f433c8121100620fc74387d6824319f433c808d012a202c40385f502421f3c4fb46d1900202544194685860a02244e289f10dd61b421edc1d1057e023418982eb05ba0b8c2a988550f3e241c418880f0ffe20b42fb83db104e119c30d882b09a213c429483df0d0a208a3cfc2bf03a20c4c17582dd05c6154c42a82cd07b21a943cf87a1100620ec41f8811106620e42338e870c351e8604a8801097a20123cfc2bf09ae022406a80e68d3700f4046803b0f7204cc176c7e5012a0bb410246638b9e131c275c5131dbe104a128c11500b600ec12888790f3213ac238847d0f4a1eac2fe865f10321dc45d8465f903233aa275c8790f3213ac3d089070f4a154c3d585fd0fae1e643d287ab0bfa19d41ec86a50f4e12f41ed87a289d721e43cc865f0cde19e433e867f0f5e1eac3d484eb05a617dc4588e528cbf21e43cc81d1057e0c4c16482eb05ba1ebc3cd84eb0f3e154c3d585f707b61e8c233869b0c361e9c26888208c3719c425f861b0a26198c32f479f857e074418982eb0f5e19c416488790f321e9430185530f5611941ed87a3097a1e9c268869b0a52048425288a910320e543b8c0d718951a6e275867107be1e7c342c4c50a26394c331cecb0e4d0f6e15f84d70112039c625831f1151094608a805b00761ee412885170a3a11c423e84770f4a1eac3d18675097a1e9c17687ab0f4a1e642fe83db0d3222a21edc2bf01d221841ad8039023a32f2128c25105db0cd409b802084a304cc3d287990aa61eac2fe87d70f3204cc3d285530f5617f433a83d90d4a1e9c25e87a30112137a04cc0050002001c001806100be0094011802701da041c04b808d022a00ec04c80f301ea00fc176866308c21494238847d08ee0f6c166887903a21a14401883b1066094433a85d30596069440882a712791a160e88095100e200433a82550d36174c25e83130892) (ReplayFast.packedGroup 6 0x29c42e8892105660c5c187830b02f2045c270440f8cf20de418b867d12be095c33d8961061e0c2c20785d11242137c270c0890455137e33f867d024604742af44c1862a01e421d440f8cf219f44af8449101609641bc867f12ba095c4a2846b07a20b2c33d89610cde149c2908a710c1a15dc3ab894d0d221bf4260833f081e0c541ce44c18cf211244058257128a00ac1ae878088930c5c04282cc86f319fc33e825706f1103e01686790cfe257433e895f04ae251423583d10cde096430687530d1e044c34f80310f020734033431784ae3acc33d867912c219f44af89510b9e19fc4ae8257128a0b2c2938521062e25341ce83db14e215e401b88e487b719fc33e83798a6a155218bc577062e293a12bc2cb0cf219f44af867f12ba19ec4b0840f04ae25342bb837912a2173c53882fb09810de633c867f12ba095c4a683cd0cf625842bb84c9059619f44af866f0a420c2c1ed831508921e040e685b50e7a1a343858379005a03ac044842f1242174453844498cf219fc219c527062201d4025804d0b550f6e2938525069e19e433f895d0cf6258412b894d0aee0b2c28d8311061e0c2c1828019003a0cdc0878ea1140e256443680911015095e20786790a4e1494188830f06160c141ed88b704ae010400c801d00ea3a843c080291015095e33c867f12ba19f44af83db116e095c207867b12c219bc2938525061e25442e78467098e18343a8868d0e4210cc2bc88e506ba1e04014880b017e02f403c8413062a1122219c67b0cf2258433e895f12a2173c1658a710a6a13821edc3db059610cc538854f09be138620782cb0cf219f433d85250a36179c2e08a7314d2001c527834514aa1154221895889bf0b2c1ed840f063e13060038a4e886719e433e895f0cf6258429285210b9a173c2e8895112420c7c044843a87b70b2c33c867f12ba19ec4b085270a4215e447284e10cf219fc4ae867b12c215e447284df0cfa257c337852106160c5418f89510b9e119c263860d0ea21a34390841300f20f6a207c2cb0cf219fc4ae867b12c2149c29084c10af215dc472894d09be103c21984e1806e0e7226fc6790cfe257433d89610af2239433e895f0a4a0c3c12b825904aa22dc405892100c2006c05e440f8cf219f44af895108ce19ec4b085cf0cfe25742608577129a15e447282cb0cde0c44185860d0ea61a3c34f835d13861e0429a81cd0be2103c0cc811d0aad103e01680350f02045420744c185962702224c01d069d10ce16586790cfe257433d8961063e25342bb89c0881f0f5403342cb8a66158433c867d12be19fc33d85250a42163c165840f08ce11ac2368951128a202c18f80850865103e33d86790cfa257c4b0840f0892173c2e889510112248225fc0770f011126207867f0cf615842c785910aea19e433e895f12ba19bc224860d0ea61a3c39f835d0f0207341ea85b488c30ac4325444984b2095440580831241103e33f867b0ac2163c2c8852106160f6e01b80ea86bb149c188803500ed0cce2e78467098e18342078edd0ea10b2e16583238cfa19fc2ab42cb8cfe19ec2b085910cf219f44af8961061e0c2c182835d0a6217242e28e9f12421744165832306650b2e2b0867f0cf61644188830f1c6606144ea82cb002e05421aec5c10a610cce14e893a864729e45208279148d0c8651f89d302da2892176c5c903ed0b36292830f017d0b2e4f386790a4e0c444e1807500ba1e02127c30b060a1c0c14f42378b8e0a5c0fb42058a86170c48a41e584f238ba076c097026603b453041338cfe19ec2b0858e81db03b433f867903ca16ac0de80190265079633f867913ca0e8c52a81a30b5506963628718826704cc52a41a386220c1400f8019038104ce2a58a3282430c44182801b002a0702083c48b07e103b633f8679013315b42d240978cfe19e429585a4812b19e427f852880c3075c08e815080bf19d423284e10a2501061ef8876804f146c33c8922804b0c1428d810c8047009c011802500be018408a803b0006001c0008005012e03b404c824f061e010408387910f7600f401f87b30f7e1f3409087c107b61184238847d0f861f2404a84bd0f6e1f1412d87b50ba6112426286990f7904861ec830f011a135c23b852909f2197a083c041011a045402d803b04ba041c09980f301ea00fc09087fb05da204a090c26b04ba098c127808d0242068c0f289270da2200c3fa883b08ce174c0d282af05621f5441e820505520574408420584d620ec12e8803061a0c1c18081c1028a168c0c98195107e00dc2c585f7065a34a20f2c26b04ba098c186824f0fe61ffc41688270cea119c2e982cb034a203c15782370fa5068e21e80950da21ffc3f7880708ce174c2248675098a1e8434c87fc824309ac12e8263061e0c34183808d09ae11dc0d181e507b2241c29488030fea20ec27f8675107e0b2c2fb8121102107961028828834711dc26b826b04ba098c187830d060e023404a87ff0fde201c1ec86a50a52201427f880b0bea07943fc81218346048406b8b91066a05140104133807609ac12e8263061a093c08a879d0f2e1e643d586750596214409987a308ce174c0d282af046e1e4a099c26b0f5600ec046813308ca1e94102c3370599068e23b84d701d608dc76c80388267135c13587ab04ba1e64131879700760c3c18683070602)) (q (ReplayFast.packedGroup 6 0x19f433d86790a4e149428d830f060a14d41ed8275069e0cdc29785c30032007c00e858f0496043c05e825702460de442285fd107d0de633f8679081e222c4d1808f06f1103e33f867d0cf217f404989ad06f315dc50343238cf619e429385250a360c4418783050412006400f801d00ea043c05e878f1122211c1ed8c17066e26544d3803f01222772104c5270a4a082217dc67d0cf619e44d885fd134d09d633e867b0bd202242f342518af62402104c34f07b501fe33f867900fd047600f811c827f05442ab4123949238a451b40f58cfe19f42ae407f8aee15f447d405b8cfe19f402d807f0a6a03d407b85570a4e1494188830f07b63ad40a8411d8cfe19f42938525069e155207bc42f05f503d609f807f0b9a016c33e8679131a19fc4c4866f059a2094236860d0ea61a3c39f80f504121e1c0e683d50b6503d608e807f827e19fc33c89890cf6263c07a857911d603dc018878707aa073408a807f01ae01e409181e3005a19f44c6866f0a360c14128897f08ce173c103860d142a24ac3a9875901061a3c34988250d3e1aac0578065011a03bc085888480ff01fc02d86790cf6263c33e898d0a4a1484187830b04560b3421a892b104a25fc2e8891c80ff048c02d83d10cf219fc4c4867b131e03d42bc88eb06160c440ca8521061e172403f8537065a108411581f50526039a128c0790cfa19e44c6867b131e19bc128407f8cf219ec4c7812303c619f44c6866f0a4a148409f807f12fe10ec03c8251810a0224412892b08da081a104c52706220c3c1bc8150840f1744158820902f31834372876b0ea101fe02d86790cf6263c1f5867d131a19bc187830b066601e4166822b104a01fc495413f8cfa19e44c68525061e0964129882504ae028405e41238cf219ec4c7805b0cfa2634337830f0616088c49585d104aa289c52381fd13ea048c1f5833312fe108409f41238cfa19e44c6867b131e016c187830b044624ac2e88a27148e07f44fa8255056203dc33785250a42146c53581231306119430687510d1a1da40bc843112fe131c1f68647130a184c06b84b482f314dc194834514ae110c53b41238246016c18785250a360c440bc853706520d1422b801b02a105e633e8679131a19ec4c7805b061e0c2c111892b0ba2289c09fc01314a1048e33e867f0aba155c29b81230cf2016c187830b044624ac33e898d0cf6263c2e889830bf229da091c5270a4a0cdc1a7411d8a6a0c8a07ac11d0036005c07a411d87a2270402d8a250cf20c44187811c81eb19fc33c89890a4e0c4403a8787039a19bc1ea85b50e821a4439686f10e7e1a3c3a983d113ca26cc33e898d0cf6263c28d830f06160c145038ea1021e2094442846d04b203d4079860d0a26190c17e40f780b60f4433f8679131219ec4c7830b06220664475857901ee1e1c4e98a25061e270402e89e5002e04760a88a33027e232a07fc23104ad03de188852700ed016e02d825101ee016c33e867f024503de4be805b881e0f4433c867d131a19ec4c7867f1312149c2928311061e016c2e885cf125625fc08e88eb0af2270404480bf13e620940558039140e005403a405b8cf2016c3c38527062201d401d840f005a045c1e886790cf6263c33f89890cde1494290830f061600c447581c90af20acc4d98a71138205e42a186cd0da604ac34b869104421adc3b780bf13e6039c3258825015603042838a0701ee03fc442405b881e016c4a0867f0cf226241ea81cd022a103c01681170cfa263433d898f0cde1494187892b056209541038825017e01e410586e50d1a1a74376806505fa00ec33e867b0cf2035c0428025062e22140788a14840f19f433c898d04aa19ec4c782b10cfe26240e6811500b6103c08b866f0a420c2c23684bf00f2039c01c818109be1a343728769040e09d417e86ef0d1e1d4c306427583c619e433d898f0cde138444280cd019e25ac4c282750986191a270c679061e0c1416a82d11222095c09a81210485137e33e8679131a095433784c18ea2183225fc67d0cf2263423682550cf6263c158867f13120f540e68115081e00b408b866f0a360c1410586e50d1a1a7435386ed00ca02bc17e803b011a03cc087888488d715b470d440f87a219f433c898d0cf6263c33f89890a420c2c207892b08d612fc08e88eb0af203ac53880890b9e25fa25fc539064511ae33c840f12561484185822101d5112629c867f0cfa051c2ab440f8a720f4433e8679131a19ec4c7867f061e0c142e8840f14e20814522855714e6051c2248a32881f19f433c898d04aa19ec4c782b10a7219fc4c4852706220c3c182840f040a155c0a38077048a1e1c12b8115039a0f542fd8a49146e08bc728440f86160f4418886790cfe262433d898f0af223ac0cb867d131a17442074449848a08cc12b440f93aa19fc33c8527062201dc4e1878700ba279c2b681b90b4d048e091855687a314cc0994379802e01d219fc5990a56165218bc5f10a5a17aa165c5330aa9095e33f867d0cf619e433785250a4225844ae895f04ae25141e8846b062e0de4224880b0226096420788e5039215e42da873f0d1e1aa437d82cb0166130419f42cb859600b433c84491016095c4a28527062200ac25f42cb8cf219fc4ae8257128a0f4433e895f0cf6258420788e50af219bc0e485b50e7a1a3436783790596) (ReplayFast.packedGroup 6 0x276c0878917007a2232018c67b0cf219fc4d78521061e0c2c15882ad126225cc0738061019a005c09a888d13b600f448b40258cf219f433f89ad037a210c12c846d005a19ec4d7830f061601e401282f905620acc49888fb01ae0224208803100b61e2c1e780b3005600a44bd88d700c20a9c2a7811c804b01e433c867d0cfe26b40de884304b211b4016867b135e19bc078850f098e13244ce805b01ae022401b8033126223ec3c585d1038e081c012888d015e1832059c1130166019c35487550d3d02be08987530eb21a3c349869f0dde1aac03282fd01e602ba103c67b0cf219fc4d7867d135a022449885d11086149400c804112f60f6c01589c281e319e433e867f135a06f4421825908da19bc15480f10032005c103860d0b9a0b2c17b420780f219e433e867f135a06f4421825908da044c33d89af0cde149428d830f060a1d6434986ab015e035c085888d0122023c4d1825708ae090c1f581e30666081c16642cb8cfe19e4292851b061e0c1422e824b1346024c12b40f1855219e433f81bd1086149428d8305021e223407882cb01220d744d142cb80f219e433e867f135a06f4421825908da044c33d89af0cde148428d8a03015e0bdc35385cd0d1a1da4323861301ae12dc4fc8491135103c633c867f0a360aa4182810f111a01e433e89ad037a210c12c846d022619bc1658377134602444ee80af0d521a3c37780d7006e00cc4fc88fb0f1603c40e382fc86ef19e433f851b060a043c44681bd108614941aec45d066f19fc33c852706220ce419b899100ea25ec3c5802b007e26da165c6790cfe146c182810f111a06f4421867d02460bdc04889a306ba0d841b182cb0a560cdc2aa435d86720b2c2b5836485ef19e433e867f135a19ec4d78a0905e3173c2e882cd933a022449842cb8cf219fc28d8305021e223433d89af0cfa26b4292845707ea12ac4ce85cf142a279c0778a08855301e433c867d0cfe26b40de884304b211b4089802d0cde149c292851b06220c3c046801b002a007405786a70d521a34347870b0e56035c012888d0412144c27384ed135226441e2835b06a2016c1bb8315069e03d4129c1510a721552104c6790cfe149c18880750f16149428d83cb07a60f3c4c8897b00b60f141c1834e837b06f4099c67b0cf219fc4d7867d135a0b340428275133a173c09941bd86220c3c18583051d4104ce33c867d0cfe26b405080a304ae268c2fe8a76814b295c504867f0cf2149428d8a6b08ae11144d1405f8cfe19f4293852500be0d3c165409f8cfe19e40de85a6810715842d2405f8a7a19fc33e85550a7a027c33e86790a4a017c099899e80bf027c33f86790cde149c2928311061e017c1e88391008201dc4ce89990f1204541ea81cd0b6a1cf439f868d0d1e1da43548753041224b4154808304b2094c41b8257014a02f2041c0790cf2149428d845d011a02bc04142a98cf211b4041c083106d08262e8825505ee1434306405f813e0824154853d0a4a017c099c0410265017e21e867f0cf619e433785270a42146c188899d097e0e041c880770f1204541ea81cd0b6a1d04348872d00be266c1fe84b10966158c0688630855314f433f867d0cf619e43378525061e14bc2ab858f0b2238c4020835d133a1e2408a83d5039a16d439e873f0e821a3434786910ed21d4c39684611332017c178899b0c26171c3168e9f12da24b415485d10c891186292851b08aa19e4337830f07f217244cd8e9f098624b417bc5d108c10bc633c866f0a42146c187846500be266c25885c91d3e24b42e882550c19017e261805e8413027c33f867d0cf619e433785270a4a148428d8311024614ec104842f07020e444ce899f0bce01dc2df85c10f121154258811507aa07342da899913361d0426186910e5a017a07fca47146a0c3c1828a09048603fa04fc09f019f1494293834f0cfe19f4165409f87a219f433c852706220e4417b809f022a01dc3c6409f8cfa19e417b83d10722149418780cf0a1214442318469134a211425e80c1013e02f207dc6b701f5027e33c867d0cfe26b4337852706220234052809f00ee095c447878d05a20bc225ec3d10722119e29082f3861603a2178c1cd0b6a03e439d87730d6d033e33e867905ee19fc4d683d107020c5426380790cde149c28d82f105e6033c2338512819f0f441c082f70722148418580e90cfa19e433f85270a3612f44d580cf111e13b44c983c50ac201542d344bd8cfa19e4293851b09c6139c4c9888f00a60f12233c3c907aa264c3c683c5009e10362b085a685e7131c03c867d0cf219bc29285210a361c9c394872b0d2e1a3434786b70e421da43548413081a19242ea83eb0c2624cc25889ab0c32123c24583ed090e25d450989a5019a115c041888f011a211407c82f3015d0bc633e8679098e19bc292851b06160bc415682b312ea23fc20880c101a203344d5888f09ce119c28984bd0e4e1ca44d286970d1a1adc39080f9081a02341f5845688cf19e433e867f135a149c28d83c907aa264c3c6804d07890bde18a84c700f219bc2e7846708261c84391868d0d1e1d443b6864b05ee183225fc53d0659103e1f78e2d03cd094652a8a69088629ca03fc67f0cf619e403f8251135d079624581e486f314bc2f343238a8604a213ac67d0cf602140418316824703dc191805b0cfe)))) (q (q (ReplayFast.packedGroup 6 0x28ea199c1eb05ea056217ec5af073e16a217dc2fd0a261a5437a42f985fa1bdc37a42f783d6056c17ace7b0dbd0bc62a38a7a855315c415442d58c420b467338706859f159c0c28164823707fc08d42cd88d60ace15982cb946e152c52e42b38a92151c51742a98cf619e42e382a8856312ac1b342ad8e721d8a129ca5f04a629ea154c2950c6109d651782391401094e2218a6e841712441ac42098412094c52e42098416082212bc67f0cfa26842fb895484a7294c2238a008417110c2258a04841329b42228a0a840f188472683f2840b1b2c31086e90ecd072e30b86151c85071e4e481731465070e4ec837314e906f61f481e100e906c61eb860882f30f7c266852882ef19dc2d94141838a16c2099c5e509aa1952091c53d0651047e28a8519073102be23884f907b214a2052c5610b5902662c684be80cb170421183fe80530194014867f0cfa149c2928311061e006400b834f04a61572032c30f0052005400b8305049619e433d830f0052005429280bd108e00fc4b080a50a4a146c22e40638362059a01fc67f0cfa00ae1a28064805300a433f867d00561572014c67f0cf619e4293851b00c61e3c0148335078a009c031867f0cfa149c2928311061e0c141a785370aae04d40a881c1007e0264057854b137601744e440af937a01744e7409983020e0c01c403f93c6152c4ef40298cf219fc014803f0132048201fc6790cfe16aa014c67b0cf22654031878f0cfe149428d830f060a02f40878847112200fc4db80290b5602bc46d411d89560d92089c42f065503fe29a853081eb19fc33e85270a360f1419a855481e3150c72340cd8a820332052c67b0cf20bec4d38093141501fe2e1853080cf1504298405f84f638ba018c27d02b100be33f86790b49009608e8025005e01fc4ea402f805e009433c867f06161484075867b135e19f4293827500ce0c5c217839d0062017a033c30b004a14840758275014a00c633c867f1086149c188802500ee1e2c033801d11ae03d40148030814b19fc33c830b004a14840758089133a03c433e89ad04ea210c12c846d005e047403c867b135e19bc293805f073a0c5420981130e4101fe33c867f0a4e0c4401280770f1604744e1805d13ce19e433f85270622009403b878b023a270c290830b037a210c01488d7005e03ac1878017040e005407f8151042a022a017c6790cfe149c188802500ee1e2c08e8521061603ac292830f0246270c01788d70052210c09980bc805f0c2c01285210cf219fc0758123023a2754293831100ee1e2c4e1805d13ce00bc33d89af014a017c03f411d8616009429086790cfe03ac33d89af0cfa0bc44d640a58cf219fc2938311004a01dc3c589c300ba00644f3407f8a42009418580eb0246275402d831114e206641ba811f14a20cb42108019002a0292017c05b004a19fc33d867911f60cfc03f802e82271a34260405f8aea017a07ec3f508b103ee2a2832c81e7151419540f18cf619e433f89af098e02244ce40cd8cfa19ec20f85c10bcd02ce2938311009e01d2032c5370aa9009633c867f08660092031c527062201d201ec67f0cf2149c01385aa804b00f4012802b8cfe19f433c8311061e15542958539101a169a012c03d0cf219fc3c580250cfa26b40de884304b211b4089867b135e19bc290830f061602cc01d8015002e00ac4c883cb01e2245c028888d09da018c17a81c711f6018449885d10c1a1d3c0738697018203ea031c6790cfe06f44218113005a0c3c1828065019a0b4403140f18cf219fc0de8843022600b418783050386019406682cf00c7092c12b402b8166005c01d803d0cf219fc0de88430f16019c015867d135a09642368113005a19ec4d7866f0a4a014c02a888d122e0b540e180cd00ca018c28583cf0156016c07e80410d6e267434b85cf0e9e1832066c6790cfa19fc4d6825908da044c33d89af0cde0c3c34f86a10d1e1a443a986f10c1a0bf42e882b31262018447d40b38cf219fc0de88430f1600f403385250a4e0d3c28d8311061e0c1405983c5004e0e0c09a81c1007206040a840b3807a19e433f80b18b5602be33f867906220c1409a80990381019e33f86790cfa146c188830f060a007400c801f021e05444468539066e15544d183350122264401f89dc807b19e433f878b037a210c089802d11ae00a40e580f5007a1a3c34f806700c60f2c01d8991066a082201ec1cb005219e433e867f135a096423681130d521afc058808d0062050409682ca806319fc33c851b060a0cd400c8991136e043c01f888c805719e433f878b004a06f4421803100560f3c1e583d300b626444bd803d11ae00a44dc403d8cfe19e419a80250cf626bc33e89ad0a4a0824020854f00aa26742e785a706f227d2018c0250cf219fc0de8843038e23ec01889b8805719e433f878b004a19f44d681bd10860964236802d0cf626bc292852106220c3c059802b005225ec46b803d02a200c447d8039015e17342e7899d063e10ea057c30b0a42039c33d86790cfe26bc15981170cfa26b40de884304b211b4089802d0cde27d430682050ea21d4c05789ef0d1a1a3c44686cf0dde03340bb82fd04e625ca018c30f062219e433f802911ae00f40a881170cfa26b412c846d0cf626bc337803100c224c42e88179041500f633f86790a360c1400b801b026a) (q (ReplayFast.packedGroup 6 0x119a190c6bf0599009e296809706b6100401385250a360ce422e409390e221ac049879a804f14ac013802e85a70e0c1b140278a5619fc293801d05a6006c16686cb004d0b4e29582cd0cfe19e400b86cb0b4d06160c0812682eb0c840ba8a1902e6271a0bac16f02ea272a067c67b0cf218bc318848304de390a01fc67f0cf60c4418580cf0a7a00fc16685610b22163c1c88193089206144de8001139d06162a589c9000226ea067c67f0cfa149c29285330aaa0d3c16981a3019e19fc33d85270a42159c29985910b1e06141ca46d380aa0f12368ce3f13fd1b3e2b085308d9b18641aa46cb8cfe19e4188830503820ef42d240cf819e159435fc67f0cf20edc2d24205840a056a35cc2ad0d8d1ade13786308d6b159c0c281628d6714fc29844e389c61b22358c48b07e5190614c8166898f0a4c0b342d7803e05420e2c2d70e7505060e281410e761d143a38ecb05f21cbc32084c68d57122c289440d8aca0e1c1b140cf881a033a208c2790665103629e841085a719fc33c840c859315941b1405785920b6416988831296015c053810e81cb039407482bf01151aa626584b68d4f171c34a46a58586065a350c47708de0cea34fc34306551a762e284ad07fd1a6e093812902d207e4126461384ee184a34cc44707dd1a5e2a985ec8d2b08540fa46938a8a05a409581f906d215f407d84030bb51a4629c85308d1f01d401c468d857a073c18946858c7218c4267865887530ea438881768bcb16fc2f286368d071014615467782d20562316c4470c5908760a7821d064519d62e886738d921b842884661803e00645e746198c321c222fec27705ed010e33080430bfa007c2b485c50a8e2c042f880071a4919b633680070006303a336caff00222ae2331c5c507fe0ff422686428cc3010c2e285fd0ad214c429b801f0a8e18d232fc6390c5e0aec1ed465985820f6a32bc23503d5010e2fe80430cae010c2a38e708caf151c00f8655800a2d3a126c15905ea07a2124c24d060209222fec5490bf9192e29b8345065117f632585fd0ad2010c68585c50be1192e32585490bd2194e2e286518ad217c2325c0430a92001458b464984d60f4a323c5470a9235ca322c47108b9190e24a849f0a5118ce0078c2085fb107c1fe41558b8a1002021c2fd02aa007c02185470af7001c58045139cda0fca17dc5690bcd010e02182fd02aa007c2a38d24815b39ac1f8404382aa006c00b864305fa010c0b9801f07d615a430880ad0a0e151c3228b8b1a4231cc65b82350a26035c608427386060c340d6814904e3091c09d40ad82d214dc1b4857b065a0ca423b834b08b6151c5c58d2118e600e411a81bd00ea2554181830d048d010e32180ad06d2141c31982fd0a8e2c043228043196e10240008c1103f7035c5c540ad8a6e0cb420185470087055400d80170c66190c17e8a1d143e2c043228bd318e615a430883ef1a421c5c38c871f046a1d7c3628e3b097a0ccc0f3809d0136055c139827103f6010c056819f05f5191669980678ad2019a321c15505fa007c00d858a85fb0bf42a386330c6b004c0028b3e8c67007c0aa45e78b7e03fa2afc48d0abd14261e9855685fb055428485690c22019c0b7854705fa1b7400f801b000a2d4c5988ad9046a179a284c1550c660da42b480670c2214dc0b783510a8e007c00b832d0652100c1a58635045a190c0cd81570a121b22321c569027615442d485a70cca0f1231ac3ef0e3e12f40028b530bce2cc2319c01f088e110c00d800515b118b611c809c8c331a2c0ab460d8c6a14bc31941558a920554305c5e90bfb34140038af882ab15242b480670c22182c6818d0f0c32183463682350a26302c0aa82f704ee32cc2fe817301ae2e1a30dc7170ebe02722fec5370bfa151c1a28d0682ab15a4308860b1a0614dc3068c6d046a18642a38d07068a3acc194840306d20fbc38c871f05fa12f40aa81ea8c1b007430646198886111c683801d18d9182e2b4853702de186430583450bf9186622184470c1200740028ad08c2708cc17b46118b8e17c2306c5471a0d182e2a38609800a2c4a301c5590aaa09ac239c47307a517f6759832908060da41f782fd0e3117c629b85308bd7004c6b145e98026001458845e783fe079a2e9c1a102ad174671a8e210b9f12341ab83f10b6b0da420180fa89030a1424044858402079a240c29106250dc6240808a86d7087c09542fb86aa0d641b8836b090a0bea2d9c68b04de05622d8c4130db116661c7832c8b2b2b3c0038c708b17110c2238c728abf0d6473584e685fb1b1471d843302ae0d542c1819b05f9153e16283da8a271024100840e80cf16fc033451184ee07a40ac81f902d204aa276c56909d9143e15b81968a1b085c285c5c7052e07d2284ce3507dd141e2468e6d09cd13b62df871c80fb020403e81e70d46026a273c48d07e5138e710835881db0e7c07641418cee050212bc257004913861318e9889bf097437944c98cea182a263c6710cc1130639886b8897b1ba437144b18dd21ad2234c7250d6511863a1871288af1ce435844338e9a1cda209c75d0e9103e608880f8836313cc0d841338cf604ca020c4770081018613180608823159471843db8cf619621e9c67d0c210f4633c866c879719ec32b43798cf619521bbc67b0ca50d7633d8650867f0b0c2084337859a) (ReplayFast.packedGroup 6 0xa640b2404d8b9207d201ec27d02b5009e012867f0cfa0c44187830b060a009c0268051059a28b400b803c80a3009433f867d0aae0064012867f0cf203d4058404d804a19fc33e86790aae15540268019066a02c2026c0270a960cda017c23103cd009e013801902a6068c017403f88420cb2013c2b302a60c2c188803f004e11240ca4027804a013400f80270cfe19f401ec557026a00f2026c153004e0c4418281c1005f009433f86790165009e01385250a36005c00c8015005e11741658547061e0c141258257007e19ec52a82750af2255a017c02f0032009433f867d0aaa005400b843d0412009c01f86790b4e16ac297804d07fa010401c81c70a9200fc539817313ad00be00a8019087a08242938525004a19fc33e8555069e14841858055009600bc29783fd00821084272402780ae009401f867f0cfa149c292830f06160c140138127025604f404f8017003200542aa834f00a6066c02a80510096055c01786c30d921b1c29785690d7a3884156808f087a092c10483fd0802033421080410906089401c835906ae07dc0e1826f0c3e03b431d8114811f149418780bd0cfa19e428d80cf08ba218c47b88f30faa238c04785f71415033e1878305045a090c0988215027d014e293809f00321494012867f0cfa009c2aa834f061e005405e80170256015c33c80cf0b4e16ac2978569073e014c0268110827f0c44187830b060a26ec00189ec8223149428d830f06160c1422e824b022208241fe8401019a1084241822506b207dc2d98708822319fc33e867b0cf219bc431877b11ee23d447988f10faa238c08882d909de0f540e6846d04b2394404781410c7e2832067c0570cf2238433d88df007e19fc2d385ab0ad20e7c36681cb11ba29d204fc02502a619fc33c809f034602ce07a85aa804f009433f867d06220c3c0138017027d009e012867f0cfa027c0138556813f054c012867f0cfa0c44182803d038201ce09a855680af033c4df8449000a288a014c5710c81009601280570052299202dc27905ed00a6012805700e611ac51e86790cf614ac296805b0c62299c01f8a610cfa0c4418585350a72298c51181950c7605bc01485f311f901ce01280570a9228c202dc05b013e01ca02dc53700ae009452685270a4200fc1c98a610a5619fc33c85a700b60dd44e8807302ba00e4295867f0cf2169c05985a480b7015c01285270a4200fc1c98a6114ce19f433d805b14ca17cc4c585350c76298a067ce1d1461027e0a98299013d015e02b8073004a14ac293852102ea3a5c0c080cf02c905d6295867f0cf201cc16685a50cfa0cd4013855c819f015c039852b0cfe19e42d385a502ba02cc01c40738a5619fc33c85a70b4a0094293851b03461b4a02bc52b0cfe19e42d3819b0b4a0e7c296867b00ae18c40678073013e0a644e58373060a14ac33c867f0b4a0e7c29685a70336015c067830b061e0c4433d8631013e0a6414b8a390c5e09bc2418025007e149c290839900b60d4c3828e2503d61804521409f8cf219ec295852d0c6209bc31784830cfe169c0cd85a5073e0094290851b06220c3c18583050e0612cc0ba8a11145a027c4f08e2b0da105d629086790cf614b4295862f004a146c25987030c6209bc241867f0b4e066c2d2839f08d606e450789df1c5638fc4fe4073807e28fc23582a90532093c51940578a420bcc0398056822b0dcc4ea40738a6e094202bc30b062214e4187830504a6015c515800b13b1015e2e68025007e149c290839900b614ac33f86790b4e066c2d2839f00ae18ec0e58a3f08d628cc2a48a7280af009401f85270a420e6402d830b06220664295867f0cf2169c2d2867d0cf619bc28d830f130e23a44c581c902ea06e403981650f0a0a4c08a83d5044605dc49487470e7e095415782f90c4a015c32e84c908ca2602129c5390a6a289c00589d484a30c44187830b060a09441b987e106da094601f8a4f06de274a0e2c1690b05048624683f0808f39dc1ab40258a560c84012402786220c3c16b4025872a14ac01286bf059a0cdc2a38a42804b14ac35f8027004a0824295867f0cf2169c0a98120804b146c2928027004a115401f8a550672148429b85350a72292c2188a57144210140b788ec804b14ac33f86790b4e00fc233802502de151c29c8a28804b146c29280270a5611540cd81c5067200fc33f86790b4a0ef41cf82f104a2110c2228441087e27a40ab86c30d921b0448d84690e6a011c0248253004a160c1e784c284a7009c01f82510a5a14ac33d86790aee0f54261805b06b618bc129863b0a6a29da261c9b50a5a14ac33d86790cde0b64729877709821cbc07c84c30c7a032435b8a7a85e319e4295867f0b4a14b433d88f111ee17d42bb88e706b618bc477861505e117d601f84678a8e29ca0e2c52b0cfe19e42d3867b0cfe119c47c867d11fa00a4013852b0cf2149428d819b08aa23d42fa85a5077a27a41cf81c488cf14e429b85350a4214940138431067200fc33d851b08ce293c538840508aa09444cb446782de151c5144395807e0c4418585390329071601481570d86246c02480470a8e0b6427781cd07aa07140bb4339804e14ac35f8a530a8e29b202fc48f00bd025e07780cb1d860272013c52b06420ce404b8027007e0c441858539032a0ef429383110d1d0ce62958027023a))) (q (q (ReplayFast.packedGroup 6 0x1da614a81648ec711142af475d800a003c55f46d18a5a1b423acc03909b6039a354c4f30d511c2e385809f07560d8a3abc1db03c200e23aac52d0a560a1c0fb82e302cd1d4e13f82bd02c91d461b3836309e2133425a474f876a1c2a3a6c2bd03291d2615f82228e8f0ee41e8443b88de10ea3a2c36506c613cc25a414b829604ea2fac48b0be91d0e31d861e8e8338b41f7473f85c6009239ec54b17e11ce606887388e770b6c039470b86fa1c2a128c25100711ce615c80e684ab0d9c33e82548e6f145428b843a8e63147c291843a8e5f13dc084472b87fa1cac200472d83a601d2395c4cb08751ca613b815a8bb7133c1ae430583660c122d8c5b10bb51c9e24682771c6d1c9624683568e4738f404d47218996134c1b2471d891a0d622a6c52b0692153404f84f50b491c4e1d6837d06c51c4622783fc88730a5402642578a8e2f7a0e3c4a9038e095c1b344378872147421b470f82ca05e414f470b870a027a383c27b091e38da381c0bd1ce61bde23a833a8d5b0da41b2467182fa06ac0b146418ce21ab2293c5430c8101c62938070872b0b741ca42d786820b5a315c3d70ded0bf62e082fc88bf097422f4567870218aa0e4c5370391050600d814082c3159c0b0468d8aca1a32089c541022518562b686148c7f0d3431f439783060e5a0bac56102e903f627880fc82ef15840bb42a98a720aa20e3c56f038d0bce0d982f28d2b172434a44df85c6137a378c57306c91afe29f86f08b9b0b0c35f43e98a7e17320e5c3e90395068e29e81a289930b8426441cd89b20732380c57302cd1bf62a283288df716dc2ab46f78a3e148c1ec8329064e150421a44bb84fe06a225cc4bb0a2a12e237ac4cf06f11bce0e781c08de30644093416183060582377c5330b6e1552376c5a30c19188e29985630b6e3a6c37486230b1d1bae1e886e98ac216dc2d346e5877a396a367c5611d3514ee29d86ce8dc715941c383648dbf096c12546d7839e0662369c4d104a10a0614081f48da309fc0fa408784ca021c23d80be8d9b134407446cb8ae60d8a35fc03706dd07660ec80768d6f1094215809e8d1b0e041b246898ada06e40b34193839e064a33fc587091e3ada33ec36507ae0d9a33dc4cd0731165e0b98373008d04ce0c8853f0b9a0e442c981330b2d00fe2a2803e85670a4c10a81f103ea14bc29684c702ca04a40e782e302fe0aca33cc293059519be15884ab036b14bc20041a9836a06a4039466383ea096c0fb465f87060d8232ec04b00710e5e2b3853f072d190e2b7865e8c830b6c09582cd0645095e1eb85c5027e17140aa825707fd18fe20a8eb28c7b106422783fa8c57082427983648c4b0d1429b85588c2b06cc2d445f7888e38ba2fac63b0d1117ce2e181f28b9b064409545b3842a25f22c3c48f07e515e626880ea84cf155c2ac847d04ce177c1e9445f861a0c1c12d8129024a14fc0cb445b88be145c22d40a78b92029c0fb870105be04342298578814f172417280a7021a15e627b84008aef123c1f8418d89a212d20c4c18f031201ca0c3c187031a01ca04cc099062d15762b583bd06c514a622283ee80e3051c0de807107ce1562293c147024e06f40c385590a4b0f9c03a4521870e064401c451b899e0f2a272c17b09c913be0a3853904ce04a2272c17f028e14e40ae813b05b604a412d8072862314e418844e18302058c0b281790729119e26c8466899313d431583d0898715cc258c2eb05c2059a240c47d08f203ca236c57305c60b6c0b3446b8c1a18e42df83da873715142b983430256049c0b282b50735119e0e683cb08cb0aec0b2445589fe089a224c2e107a111062b983d587aa0d8a21fc0af09f203cc237809e87ab151407d8365065211dc27984cb07b2027a178c4f105e10e560c0818506720e54095439782ca058c093812b06860ad41cb4395856a0e521e7c56d02c50e6e2b982cb02c60e5e16e839583a201ca1b7c4db01d50d6e26b80ea868704ac1318126867306040c2826302550cde237845c866b12c4384432189a6027a189c127057a04a2188c147024d0c3e1cd851f072d0c2e15f812a85b3122c16c430582ce0adc0b142f9834e076c0b142f38ada16b2178c471019d0b661ac8e6b07e50b5e1bf8343013d0b3612e82c8814f0b9405384fd021d09862b681b3059a098416f801b021d09862b68260859b140428185ac859715cc0b242c983ae0adc03942b384ba01ca154c1470ab50a962e483fc82670b042c3813301f50a8e2c88593058209d626c837884c306cc0b3425989fa042212bc46f04ab13e404f42538b8e07d2069c2df09ee034c08542518586039a127c56f06c903f623780fc845313ec113c2e707a108261c082c8839b0b142c683ca8397078403b41c9869a156a0e3c4a906c9070e0d986b483470e44194417982c60b740b241778b6e05d417585a482eb16dc2d441418a3a145400f845c827f133426983fe826b16dc2c941158ad60e141b14025804a1a32088c0250cc503d6012864281db009424040cf804a05e2057c025015d033601282608167009427040b1804a21f204fc0250a5101ce012831280af0a8c17f82a4804f08a41838226804b009c04f852f00ae19fc33c85a70d9619f4012807280af015c166409f804e0094047c56b0a61015e013856b0d7d01562e4840080a705cc0ab40518ae2) (ReplayFast.packedGroup 6 0x101c6c34853896a1334365485185ca07da427c17f04220594295812a909b17240f945278b86085c0f9852703e9212e2e083fd0a821eea424c5c107fd211e0a3897c908b051c2cf813a908714cc2db85930b1e0b1426a8378907f11bc12a483d899611bc41dc4f1013d1eee3dd832a86e30dc42f648378f3e3532178c2f106fe02bc1b347bb865a0bc41ff46f986560ca42378320867b151c6a6431d87060ca203fc2f70a9220dc0038b3b076e0d8c1b483670906001c008801307d620ec060807f080a0fc438a86f9063a0cf419d87510f7614e4584407f80fe2db241dcaf51073035c564407f8a6a01fa41bc549001a001c54b42f785ee20ce003854b105f15245aa476984f238da17bc00700be152457a800d0022001c41783b70a920c541f5808d0ed22a5c59680190ef608c455981a105ee09e406b8aca8ed30edc72f86cb099a1da2418c5390f6d1da629c83970ed120be0038013001a017c18a866d150a035c572482d84420c8a3b4c7b7073a1464320c52307be116419d44e989d219021b0c3d906c1099e2968266838f15bc0e340718a7201c2182c56d06091c4e2b887688df714cc37d45678aca159a37bc56b0e250d2623f86f6819f0d2406748258a9234d240ac54917711e4e0d082f6835706ac0394319856e0a6a0e1c1b30e01060e0c180f080bf017c2228815001a004c003831903861e4c29c81470252049c0fc801702d2030c5518b250ec70e8c3b14319800e004c006881500be0c643ca8539028e04a409381f902d2030c410c007102f151c59647958a8e2c2218cc5730a8e0c623c9cb030abe005c1d18a9e838711140e18539028e061400b8a8f0f2629f20e1cb03150a1e5438c8e3b0f32070c583481580be001c400c54b0fbb151c58d479f8a8e35523a0c5471a21030e13b81e90dba1b143b6406387ca11c41a7405f8186007c0038011002600340618b5500be14d458087dd1581017e3a08447046a017c5ab857100c603bc04e875f0e2e0fbc202879f10011d065a98b23080a09dc3a04063902e10143a08b5704de15c40318aa8818702340f18249018614d40098007104a20b440a8447046a017c2a4882f104213b457c482f963a16fc7444815800e078c04682491636001c0f18231102a2cb413b82fb01820fac02b84b9126e123c2468e10902b001c00880130a6a030404683eb102a2c242018ac904420edc276856b011604a43a8833b04d239ca416c0070022004c00685351cca20b4223823500be209a416cb09105a0884564482596aa111c11a805f05f62d5a410c0c103c60fac6ab80570972360c13b848d126d12ce2b785e6818720844128405018600340098007096620bc3a082770a922c32417c405105e20c438f84bd106608c46888d550a721eca419c1eb04ee2cb2418c78d16b920be58d881584622cb413b81eb0dc238d440a44b3880a15c4259482d8a7204ac0c08a968967006418c8447046a0fbc38b875f013a03bc2a48aa086332c244158a9681872094202882103c60234124800701862d543a082770a923532061c013001a0fac046845b01820c542b8882d088e08d43a083ef129e09bc38b875f013a030c4a984cb0862145c23b84b3127e0b2c18c833f128d20b669a8bb9105714e42704825800e2db42a48b189043001c4108405104a209a414c7b30f19209e5b8854916392096247827b0aee17dc38f84bd03d6208e1188b1a9043001c5b68447046a017c408481f83fe1c9a40ec0bd0a3a03a240dc007160520660d085fc902f005c5f74815876e0fc42418e5a9027001c58e4811800e2dba407c00d17311e8e13d848f0f4520360038b189017007c68a48098ae21382403c5471a3518a61b386290b491d3e2b7874e8ef715bc3bd48038a8e348a400cd3309c22eda3ffc5491bf51ff62ee85908ff7151c64447f9825204ac0a281868feb122c1b680468fbb08840a381288c0b18142ff87dd03d51fce2a48dcc8bef08d42fb47f1891e37f23f7c5490a96315a3f6c19101e11fa6077867e8fcf077403a47e59c7a0fba3f1c21707d11f860cd803c8fbf16dc2ac47dd8ece18823edc5491b5d1f660038b088faf08d4223840e8fab16fc74e409b8156026a065c0ef019502b624680ad0e490cd61b483348fa7122c13c8e428fa312346c147cf8ad239023e6cbbd09c236aa3e5c17f06d50d8628f851907be12d41b04741888e1d0432b47c98aee1ece38c87b30e3d0f061e08bf68f8f060407847c5830204aa3e1c57102cd1f060d0805a8f7f12441ab47bd8a92350a3ddc56f1ce91ee62a48c5a8f6f15b427047b581de1a1a385c56f0e151ece36284bd0a211ec613b827b1a391ebe2768c628f3f14e43cf47ad9c92160a3d5c16f02ad1ea625786e2866b0d5c19a80ca8f0f1e1c0f547a7860606523a7c4af06c9178e2f186308e171d3c25184990e151d3e1b3874f06c91e9617181c08f4703bc75c47a184f636a23cfc5351a651e760b7876c8f33123470f479788120fc23c7c36d0f1d0cc6273833106b11e5622284e685eb05bc13b876d05ea389a3c9c3a30abd1e4613c815a8f1f1234736878d880a04823c5c17302b11e1607787848f1310142944787819611a4370402f840200ba3c2c44b01391e06009801118151dee25783668ee7367c67682771b851dbe13d867e8edb09dc0ac476b8cb60bca3b3c4bd0ecd)) (q (ReplayFast.packedGroup 6 0x7e410a81691256055c0f3819b045a2252496c01b121e181c4108007108e0c440fc821502d22b5406b80c3159924962a38b5c8ff33a0c3fc492380362b5248ec90f003e181c0038923124a2474598892b8a8e2cea48ec215123924964928846925303bc43942d186ae0b443a1492789e212da492c90f03f2181c41080070a720c440b4878901ae030c3e78af69247243c3038821000e245459a884703f20c440b480c301ae2bc248bc90f122e0884423492180be2bb248bc847122e001c5b18607121e085459c801b15c2017c48fc0d715e51fe63fc821f00e5245e48b8846923b219c34a884d05b624660c384dc922f243c41081f90442001c10a8b390a720c440b487cf0f122dba303c01f1042006c303890f000e003429c8847062207e410a816915121e243e78a988f1309e41264607800e00345408a8d02a6243c54889151512211c188814703f2088410f8a950f12101438a871f082612f42ec81e70c0e08b437d88a50275245610a88469043001c0068821122a007c5464915800e003441089118a8e2a5a410c915000e208400f8b22921f243c00380111592151c488491583020c42488c01f158114862b08520921f00440038abb0a922b22290c53f081a0e1c0c88521077a06f42c9490d829a049a485c90b002200340038a7e9217242c55f800116f5242e00480031515091e12382ff044921f643e8b430006311a43ec011000e2b12433c23b10f921562918c488dab08d442a447f8572034436a447b88fe11ec291851d10cd1cee15a873a90a313cc1eb809e896305ec258807288fb11f41e94711842a2142166c2db02560b34094431f8ade1adc18f84a306c919be17f8309038111b60fa846d03ed09b62108e4f0a5e14b41b2826d065518ae20c87108bdb03bc222867e8b8713f4280866e85e3035415c836e84db0c7c1ff83fb0a5e0bc2050c5c30a8217b4089808b03e609b40508e72809f013c39644778dc610342798387113214f431584bf08ee1c3404f490983a2054418081c088db096c38082cb08da0092122c25b048a0bfc111490784820a1c0f849058f9604a409581d700e5240e1a181ab079d2406194832b07ae22123a4c749011523fe2d482eb0b4920fe29684ab080214b429584ab107e0ffa47ec4a907fd178e296852b03da178a46ec4f303620c9c19683d90a5a0f141fe8493015d230602a883f10b514960fa866300490f260e9852487530f241d4446591ba23045fe43d186ee0b1423242eb85d60f4247dc41b065a106c47cc52d07fd0b2616d82c891ef0adc039828f032d21d62e0842307f907860f0887491eb0d34759403587c600d2479c2b505ba01ca2eace250e360ab40f483f10baa187a478c5b7010523be104853d0d1a033444c48ed882a027a376c77b005212bc14c86ec8c0714ac30148eb86c603341b248e98ad6239e1c183d491cb105423f84750a5a0caa425c41f1095238e003800d15091f7e29987de918308d446048e19ac2151c6ad4823961e2c640ff8af88bdf08d441143f587ea17ba46fcb1b0a8e2c4a46ec2310466300a221cc831912110c64348db84ee09e467f43b18762027a46bc6c911ab11a406448d384ca02e2468c4210f751d4e25687530a15233e15c829c919b13dc27e805491970a4c0fb48c984fa0812463caef16b22c945818b5b05ea2cca101c8c71672080c55e48c783fe07f456348c587ae230e1a583288d530ff43548400917f0c1c1318862917733242a48cfa917333142a48cea916f350c2a48d0a916b0e8c16c47bb8f760ff241ec4051cdd201e4038d151a36152400f8d0083b320f40ec874a907b0dec1b141d9907a0d9a01ac03503b122ce43785390dfa16242ac48b187460d52457c1f91d4d22b61c085650b1d22ae24583569153172421182190bdd229e2e386ce9147171474e48a18b921b3a44fc1b3079d093e2548381049d20162e3829503ed139e14a82ec812307ac3708e35091a139c3c38091100922762b685f0913714e472b48998702048a44bc3451d6522560a3813a91270f142d448918b8a223a359c5610d65223e2b186b289c7138c0ab488d910a166434f809e910b109c216809e816f02dc045488385c20a82440c47b017521fe269843490fb0514106885190a204a243cc53910f1214629681f285bf172416f885090f321e44be487b939a21e6164812a89ab11e41e9449586ee0f6c24a84d510b521de22e872a89bb04dc092441d86ee146c20e83ca88eb11d423d83fc86f3137416383db06f20fa428580e88507077403b410d8216005408642538506094a3f8c87719de1fc46fb487790ee380c2488cf090ef12342458cf890eb074c2d5487185b6092a437c545024d21b60c0815e8d4b075c352486b89ae10d23a9c08910b51cfe15f80ea883b1074424473b84b61cea191c14706451c4e12d87130e7e3962368c52b0ea61b423d6c7ad02ad218e04584d701d121862e181f4829306b40a4813a90bf15c431c41ab836e06aa42ec56d05f2169a373c6e7197e32ec2458cb88dcf1b9c248848f1a71162e2c584451a6910ee21d885a8fa31f446c58ccb092235f23e8c7d1091e122c66447d18fa2334a42dc5c907fd20fe390883e90b315cc0b14857810e02a2429c85309711b7e17686df009921562238e7f01391a0e3418d671ad61024610468390aa1a0c61348558816) (ReplayFast.packedGroup 6 0x1dcc24c827d04f2337a24ccd9719ad10c63868430892b09e43c94431803e201a1f9c4a5099a026c1db856b0cf2131c17585a50b9a035c1f0839c816f15246f7409b876e3974251856b06c6026c21e893c81370edc2b58363092a02dc04d800300122a5c1c1890f1691026e05b890f013612541db8e5d0932128c00e81c70ad60d8c320809f0862007c1f9869f0a8a15240078c6c87e700740018ad681370bec24a8011092a0edc72e81c709061dec00c801f016e1c3430d887d04720fcc38b875f01362d1c5758aa7081218b230dc003162112561db8e5d094615ac1b18495127a0edc72e801d038e120c00f80b70ef6006421e870d18422ffc6238bc5180e312c1f980ef0472186a2aac54918bd125648780b7876e15ac05b836286930d24005800115fd0d265c48005151502de1db877b069200743668431067e1c2c28b8e5d003e071c2aa80b7041e22e424a893c91730edc72e84830e16145c1c1877b059609bc067833b087a22e4009800710c22b3c58485f715f922e645c8ce918d233ac2fb8cde91730324357871907e6201a2aac3b70ef60d2419f82bf0ad625a42aa84958d9a10f41db877b0692007400c8e5d0906007c0e38383092a201c45c8987993e152464048b991720fcc38c86af018e03bc4c2cbed0a922f5a403cdef0a92359a24ac1c7100e26140038861162e2d945788aad042a125459a4985838e004c0038981130a2c2457a821500be2cea4c2c985042a152457c49858a921c0e3818b0e9303001c0098633153a2b345718acf092a085456a4807900e26044c18007163e017c5694983800e2c9a403c2150026201a4c0ccd518ce336c17b8cc092d30edc3668e5d0e16145c49ec0cf06752186009800716091c0e5688b1700be2b9a366c3b706920074366877b0862397424c80e48d9b0994381435f921a01ca1a4c3b706be0c1c218808b0692007405e4431876e1a842b5843086bf0edc2b5835f0d4210c60e381d90e420bec218435f876e1dec2b5808b06921c2c07486cd09b60d7a314c3b70a6605d447885b710820bac3148e8890830edc27a8e5a8e1b0d1429b870d06552066452819703b616a2386c56b076e07620a1c143028a01ca302c38110821a34196870d127a10d20f2c48b04f218140f246018ece07aa0f2c279091607943008206902b08644304789865621fc1944685850e01ca2f1c127025205a40fc878885cf14ac2e3828b05da013417385e30d091b5e0ed85a68d471a8c2a588148d472e8c2a38b988c6f151c5d1447988f20a92317c08906b51636296852b04a618ba24ac23310310f3e2e385690c6d094e24a82c104a5028610c80a0813b03bc222809c859307fc35141658a5a14ac3aa816484c7098c479425d858a163436b415d84ba098c42640b385ba0adc0ae8319059202cc4b441358ac214cc09a40d3870e157201ac6e50aba0ef434481b901a60f3c01a805892ff14b412f826503e518b6077862c87770eec04f497b80062be24bcc3830ab925de1dc809e92eb00140058a8892e725cc6ec84911ba125ce246848f1ba925b61c1874e8d4705bc3c446578d46195a4b5c2770195259e24186e492cb001456b49578462255a4b1c5491a51234e1b480ac810f151404388d3043639cc19549618926027a4afc5bd0aad16c60e781d30eb10f9613c863b0b610d3e2ad83e5069d10a62108eb286e310a41b8485790ae2132123c25b048d12c60bf84b08b1702342c548438ac2210a050c42f014102de10d80b690f7151443d48fd895609b2471c5c511f9231600988e2915b14dc462485d8a7a22b20d3c1a710b9213e13f884e859309741644851899a2142338c56d0ce1098600b82608c5315ac314454d868e15324aec3e70fcd25660398187029a21ba42bc015054a029c42b4957846a35b24aac57305a5254e2a38d6c806700cc1ce49518a96366a4a7c54b129b15246d344f989f213ec2d649358612039a3d3c4f909f616923c9c2310f25112e17f87a68887110c2258d79088a3622225c447089635ca44cc54b1551055607a815485370b74337829a804b0b74012483b899a20ea34eccc70a8e33422d8c5b103d1149621085c90f75147649a84a1013d139e278845d0a3a12da21cc4e70e2610e20b2c293098e14940b245e5895a1a7428582970ad21792420c3810a7a210444c49478a7a0e0410485670d69235e018827d11ad1ad6196832907b222121cac53f059e0e5435a478186da20f2319c00715a115560d58162876b1e043198d0483930e3c04f81c908f223d21d5c3450a6e155423c889685af0ed41d5888512020b5c196494582ca183426c854e928714e43e7494186f6027a18fc56f05a60c7471c83d9063d1a9e3538215059a259a49fc55b03be054249ec5670d6e0ebc104493b8a6e234249bc21304a524d620083ff1267114420d809e9263151410a82cd03e524b631d89288da71b4c01c462781e60f7c1cc43f58b82189c1fa4921875e0d8a48ec5c511a1245e71c83830a560d8a410c32b0fcb14b41fe479587060d921d8c3bf076118b622387e50c59013e1ee804e8be708642f9476989161da2198c48d1c4238d4198460781de3b52294c0130a52001c00f8795160114a648780070c0e24744968529003e211c10a8b3101ae2482294c91d125a245c20285290e3e12f438c86c51042243c00388470622))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00780050eba2b04088c5c50a6e0d14088841f082a00ac0aa83e10c9518b6002862d155a18b4002882115562264009800511a62a9a316c00510a6152c316863111a623ea493c1ab1d5601ca318c005105d133e31884cf07b5234e32588d3112d18b60028013104218b45a049078a922d72316cb4d112e00745ae84030c5a2b6a482ce210e3923ee0028013040d23e62a48dec91db14dc72b48d38806234a46cc403112d233e2db802a917730440088d24917314dc1a6831c80a31d3c01b8050819b033418e488b8ade1e9201ac015006922260028aa88ddb000459f425d8e9e00a4028825d0dd920862a5882090fb13242d348219042152403f8d3490c31c2c542800316ed21760008b9083b314dc0ec889690a715245b243ed87da0322420c93500e920ee009875c904f151c6e0464389f6190a410c54b10410b5e2a48d9c83b30b5c0ec482180fe0014005801310422a344bc8b3e9043004c40c856f0f4a193a40cc00500162a323d2c38305a60d9429b80cd065118164a386048c9f15246f4451b8a92380215dc8a900ca205432782bb0a35193e454806510ea193c493475180261e92389c5710be10bde3a8871305ed1f961c881348e271f9438942f785ee32f2402c44511691e4e3c98cea8fcb151c0028aec8f4b001457547a18b8203fa3c9c54719cd0b5616a83588ea3007c3a8477982b21ae635c87428ee70e4425f46d18ce21b443aa8072852b0a5440247518ea22b9c3a8800519650eb629b83ac8c933acc37787df084e1922312c3690c9500ae312802b075619223a8c7510a920bde0028af482230bdc08847518a9232f2389c547196d0a562e382950e2607d222ac6e908aa05d2099c5610265026611080f1085e026238bc215120e2412154c2150de9018e0a3855700c60aa2386c7170e1a33ba396c867112a00941884717803e22ea386c54719f51bd642682cd00990c861eb8320846708cc1188cae8d53151c611467f9ba636ac24a8e108c53233c06a429d86060c2414e46178a8e2b8a1d6c48b068a0ca444b836908060d5c7358106817711d405d4325832204d2027c04f0d9506d60da811c85fb0eb44bb40af8a82107c17e80af06490eee13d81e8864f16a421080af064d0b1629e856510ba1a341628592875f0ebc1dd458f8b26163c162c2c50de916a621087e5065910d628a85170869161e10083e48a77124c47d451f8d960334378451d8ad60d8c1b283ad0cf1055620d893302aa1474354833a8a1f1084410450989a623b2266c4cd09a60fea16fc059002a0b7c085449b8b9211b21e5c3e30e590b0620a8678839b07341e582c11d4d10c62188d990f423362218c49b086209f46e7449b99c209e467c42bd857a065a1b3c52f06cd119e21083fa85e30e0c47e82f0886309ec13b8da883af075c287440d815e0c721f9c09f0a6e0e721e4c41b11f20e721dbc38b0df90e7620d8598863f147c291843505ef0d0419542838a820c7a11cc37f1281072e13e803d1cfa032a04dc0770506072c18685088127170429d407f803a18a4049807f076e397c00f809b086208e41f9800d000e0e744188a8905ee2a1a1cec013000e2be417b8afc847301fc1db8e5f0d96133404d83150a320e74418801f0026001c0decaf9019f152458440938136024c00680071501024e03f809b1062004c0038ace80ff15ac00f809b012610c40038ad300fe2c3204dc43107d6026c1db856b019e06f41698716837b08e404983b71642033c66b801917c23234077843101360fac2b58e5b0ea21cbc2d48d9d037a111c01187788473033c21883eb01360edc2b58019003e1b2c72f88530ea21cbc27a833b0b0e16b420682d30792119c4c28987106208e424d8005004632d40778778893720c422380051a5108e65758b4b01de08e42238b48847319fc44486171115033e1db856b1cb60d8c24d870d047218a41ce83e10b51024e06780930d9a08e61db856b01ae007c16982390006236211ccb11040f15245a44115978a000c5534093876e15ac0678e5b003e0b4c08a815308620fac04d80190e5e1d4425a833b09ea16b42d285bd0aa20f243d281c106020b7473982390126001c41340938ee6001c0498447040e1524573409395ea2acc13e80ef01251dce0098007121e2b3c4c0897c84731dcc4c38793179a33ac6628aeb088e08e43f0c0230efd1e4e13e82070126111c0778bec8ee737d42a48d6e819f0edc72d843107d6026c1db856b019e1c5e3a885878e1a161a385c0090016000455c40cf88620fac1db856b094a126c1b1870d0c52033c1ce833b0a46116234fc54917d9081e24782068b0f10c41f5809b076e15ac19d83611cb60d8c26686290739081e13e8587040e1c6432d86c50fc216b2218c3b70862396a320c1270626206215ac1f7056a07ca218c4310c82218404d84310c820edc2b585390a621a7c2d485cb0e161d4419d8551105a243a385c4310ad60edc3148363062a13342d483e10d9a0e7234fc56b013610c43208629076e0d8c26683150b520f841ce869f096a1b3606b890e8d3f16a41db843109e20cec2a885b3121d0fce1db856b06c61334320831501360fcc25a45a981360edc2b585a90b4a21041754679893a2582218c4310c830edc2b58363076e190419d8e5b093a033a320c09b076e15ac228844d1cb620ec1f088fe8933) (q (ReplayFast.packedGroup 6 0x151c6a141bd837a07da057c3810a7602ba286c5c908ea1064107808a896b0e043468567096a1c8419642bb9a8e09f465e42098d9603944728238815f02bc104421984320aea103c5970a1a081c265800502aa18be1d68b708b2f1524286c50d003e14d60028b1a8a1b0014286416d82da0932286c2070996007c00e8ad1001e2aec0f18345112e044c20188230fad081e00982070a19132e26580450a6a1ef2265c045099614d629a8005008a214a29ac005008a007c58b44e380022e72268c7d50d05132e00f8d0a88a315247094439846a132a207c013001a2e1a022c01900890f46248827d0b2d0dd60b7803085d705d417588f083fb261c0fe8988808b01fc02242e78c5e1132022c04505ce2fdc173804508710b9e20782e70cfe00740228cae85cf13441738539008a0dd4154890f11f10dd604684d108a20b9c00f8539008a138c12485351cc215b43db85c1072e0c3c33f8e111ba62ef47078e0d046218ec1ba83d08cff152426845358a9219fa271c4d1008a23e2268c045003e3594256c007162911464a182e68873007c2a48bda85cf103c17343c1895623021dbc54907810d1e2a4807f068300145ae42e7808a01fc173881b1a4d0b9e022807f056b004c0028b40822311f42ab40cf8a9234fa022c40f008a044406782291215094e1a083b6808b103c022423780062fea0dec1f3056a08ac18082a0808b06f433680451062252a022c1bd022204541a8866d0a4e00744b0801f008a25a44a285c90d660684352898101be0d1c02a82a504a612b42418731073e134427186df02d20c0c3474045928a19b42e486b312c2243c72b823708720b9c4c0894b0dbe03bc0d0826f1c8a1b0c48d80450a92258a0dec111037a08a629c82a8837b007c08880e30b9206f44c5856d1cc21b444bf820f03e6022c20c83b10a6a1144114809f0b76169229ac3b10a6a01524c5c01f0c16262c00988d29317007c3a9801d037a182c2ca86cd12820684352896581ae0bda0dec1bd0c15234e2a4872a87bb0f7436943f587ea2af40028c0c87eb003c469411187ea25941a8811090c32de40008aba8e1721843858005001e29fa4c4c2011a1d261e60581ff18552616682800b172d25964b2894307e925961fa81bd0a19258e0118b488b2b25942ca41bd837a05544b141bd8026001c29481bc9303243c5758003180d25de4878b2f000630f24b4c90f1696000c6264961921e2b5c0018bfe9297243c5908003186125164878b1100063082336c83b0cd925066958005169524f64578b1100022e5a1fac01d07e91a7e34f8013000e2bf2366cb21000a344a34fcd1f000a2cba1fac40f0d9a007c49e869f000e0fd249ecaa1000e2f5a3a9c93d0ea62a7a49ec005000e2f4249ac935153e003c54d4935800a000c5e0464d8c9a2a7c0008b728d9b1b3449a840f0a92327c0038ae2926b1b34207801f0c6718cc640472395a200045c046cd881e1c8c36685491b82223e0038b3a8e471b34207801f161e001c6ac46cd911e1b342078771000e1c8a3b8c54916e11b364478231099624d420787710a922d243668af48ee3000c00385490ee233aa49ac88f081e24ce2a488ff91fe2d240068a9691ff00040038bb091f72c740008ba4911f103c44748c5918a2a5c0048ac8918b00040018b7e911f223c462801f1add23160038529163922be00388ae917f35b40068ba2911f223c45f8b490a522c6a45fc007003e35b2447c2350996223c46288bf0a52243c06b8ae6918b22bc45fc01f162122be0068529150d223e0038003111e22bc00f8c20915f007c454c0d71989223e0038001003e2e5a3eccb0900063062395c7d91a511a9624881ca819f143406786a48e4715246fa46a592c6081e0028206819f14340038013019d132e077827b0995143622f801f0bd23412265c4910f0d117e00f800700262be20aec5451239049615485c9042a1a540f982db04960c1c0ae897f024a132c15080d708bd132e10a87230302218a226c1290d4a04aa1e8c3d112950f5e10d897c84a713341294347889a11441a3425387260f7c1eb833a846f172411b888f04a512b62e48055054a0cec26584a10d42027c1a0872a879f15143e742978dc21b2413c815903d205a445742538a1a12b414b8253079d153600e8c808a6b153419d42bb8a6a0aea324c1130c91147e28f8328858b0e0416245b1861216c2302c269117d136629e8604822b243c08a41cd89b20732178c4ab05e100ce26d8032836b12ac0da453b86fe14ea1a4c8c506911ce62b988c08df314d4454462f857e18ba131c1d104c51346268873882ab045c0aa45098ae225120e4c38b0391103e207884b0055103e1a285370b76103c22886f8881f1d2c32583bf0a12225a1a3c3b1013e0d1c2dd840e8c4b18943df47238ada05942984497892e135c42d46038c06169a207c60311fd01f6223807d081e0fbc03d872291a7000c57e4899800a2d3241cc549165905560aa854b000a152400c8b548ebb152c3f9475380262a9a326c005001629f20aac005001e002c0aa82f70a9220e454b462d9c02247462b45e5803a32b22bcc5c51275142e2a58de884b715e406a4237895a17942858237052e1d4c1e7825b0456193412943f58a922aca10cc06510ea14d440a821907e905562a5862d02aa004c00285c51276081a0aac8210c5a) (ReplayFast.packedGroup 6 0xd24104883b10ea019421e848300362b5c365809684131a3c1048a7e8693080c13b801309661d4418ec54106920e0c71c831d06c210bc2158251908209421a4c00500162442101c277000a003c0058013065e080c35d82f51c4e1b84234867706922d14371848301911aee5a38a95158e082c1c182d3084223741b242038d7609dc002800b0026080c36d8751931a25042f685948db709dc33bc005001623bc2b58676840715ac10146bb8ade00140058013040609dc002800b00261aec1a48b47168a1b8c71384830dc211a44b585958036165235dc56f04ee23bc33bca9316d20e0c71383650dc2120c46a420385ea19dc5a340ff800a205a062c56b01fd009e0288005004e072a04ec5730f49009e002801300a21db402880050036185c028802705ee0274077820b000a0314347854716d90276028875105ee00140098027003602742ca8b410ec62d0a04ec01b013a080c44f411b800a002c3b78a80813b00143b586170ada00140d9889f02ce05a41378e270db61b643af86bb04ba046c09e813b045a02745b2476f932a1d8c4cb476b96c62b843b18b5a8ea315cc002800b004e1dac3a887a515051dae002801300a21dac3b6c54716911dae002800b003601443b5842f0a8238e4488476b8ede1db43b5476f8ae61e94540476d8ae603bc062c1b302ce09bc71386e108d203123b5c5730cef1e9454a420b8a5614bc4684203885e150419f832c804f006c028800f000a24d441d8ab5156e15b413081b302ce09bc013884b158e389c36d875f04ba2662013c935001e001455a80ef107601441978991088a1dbc5658067004e080c22d88688397151c55941c38746082a028c1c3003e2c040fd805082e31b2433b40518386014400f8d371a421dac68a827916022f4c65b8057003631cc07780070002217c6928b8b02e234bc425842101c634cc3b9835d1a6218ec734887309060964233417181de09e450e848f0f461dbc0e5896b0f0e100c0cf86af08ae11a43b986dd0d8e1d9469883bb0eda18840b884e88ed7070c00f8b010ed607ee00081fb10bd1dae0e18051003e34dc4058d2d1a422f4c65b827b0922006c63980ef01961a1c234839f0eca1dac310480b8386007c58080510e26063446147c395f6001c689447780022eaa0e1c01f03861f0a1eec56b0f49070e00f8889000a007c0e183dd134a206400d8ad901ae0bdc21c8b54883f1084727852d065910364ae803887bb014400f886a82db09e40b641c3803e070c44c43c98ad61e82104c541083e38e20e1c1c31356007c31a854107060c742b588ea8387014400f89ab0386082423b886b0c6a23bc0da83dd19e906d61c184ab107e06d41e4840d0cbd11de00f80511356070c104863508ee21ac4d183dd01ae22e429b87891c72037c43243dd99b20b2467942098386007c31a88ef1016267c4ce41c39356007c0288635031b15cc1c18955031a0d9408e88dd04120f74160418d8ae60e0c0c6836501a2070a0c6c573070625541b284f3031921ae0028b5690bb00045ab465580162eea028c0510caa007c690465580a2007c3e1405185f6195400f80511a5e194c3894051803e195402889a110ba32dc4a1871307d62c0443588c29287195400f80511342250c696485d9a5a09dc2468d350bee217232ac01f11120bec4d58051003e269c32a82f7001e00144d64655933e202c4518654934f0bec4d580511342007c4d3863511320fac435800516a2010c5aa486b83460e441a684bf01ae21aa4d3c051003e268444c89ab05ee18d44cf880b072212fc20189a6935b035c56049a784ee12343938eb903fe03bc4d349ab803e20624d0c01f13421c4c4458b8b00022c024d4c01300162eba4d0c01f134218d24d3c01b194d26862b789a0933f0bd44d1492187021d3a405c00516a11f0e0028b3080a3014400f8b31000a34822bcc013133d01462bc880b003e0144389c5291a49014600f80511a5e17143894051803e0144696801b18e606cc01487c3196e09bc24685f71a69014600f8bd3038e01446978cb716022484241801b18e603bc36a8d348af3007c2bc89a5801e0014560499f801e310a2bcc01f0af226760028b228af3007c4ce8579133d268e0028b52933f222400d8571133e26863d28818933f22640028819169e2b6406b82f7091a03bc36a8b54933b007c31a499b80362b622bcc579008a18d24ccc00f000a2b221f9c63f07e501a60348758932f002c0028a8e931b004c4c6499580160014548499380062d3a4c8c00f000a2b124c7c16f0b0926360028b428d9708d45a4468389461b2a2bbc3910d0506962bb81a50061262e19886e09313151c5d649878a8e36724bfc547187125ee2a38c90896b14f425a4111822215624b1c23906c5164e29f81890b2502c605880d4928734d40218d3092431bc41c188c380022e2a42fcc1100062c0242ec01b18e5214e3b387328da31b4458548238da61bc240dc37d124108de11b8ace8f0b25ec605438b8716230a104c4210a7609b446e849d12aa0822284c5090b7e217a12ec2350f090146028825c8f7b151c5ea433790b60cdc02a455f888a157c17b473190ba2c22368c003183511de4a384768d970ebc72e46a5885218fc1a5867904d91a3e2a085c111a11a0e21784be8cff10a431f834b0a76027c33c845308cd165e21084be8acf))) (q (q (ReplayFast.packedGroup 6 0x33a11bc2f1012e0d1429b801d0c96225c3c4836908061a841cf83550e0a1c6c1f787d9088e08da178c2c5055e208416cc897085a192c1a2864905ab00ac2dd8398858b192c44b840306d202b44b242af833e0abc41242bb8d723912157c8d3055e15241d68d4685630e34216832c855f067c2a48d3500fe34fa130c7fd0df5097627a88f084470dec1bf81fb910a23d404f41ef8a3e18fc1bd82390cf20ee472f41eb8b6e0b120d3c571124d067e0138050812f009c046c04500a2209468340518a961d02013c08d00a202340138097033e172449d804510bd067e0468027012e17242a3893b0fb1063663b804518e5023604b808d0a5234a2046c547012e007c3894051812e01445ea801f0a8e2f4a028c097003e01442b38d2e80a3023402880971612000c60c80d70e61014604b801f011a34d401380511a7e0e8c476801b063901460468097197a007c69a8027031a351c0288d1b057617b40f5408d803e02342a3809703f62c02046c01f012e023400d81a6811b009c29b8e57003e025c046858b08b607bc17b86e7097203bc4438261033d07be01385371cae007c04b8051033f151c0cf41a78a8e31ca0cfccb71a2a027469b411b8b92046a04bc19f0662067c01381a7012d072e00986cc834f17242a3893b1331067e01380970b92011400780050c6a011449d8ac0829708fc11d813712be01ca04bc013012d027613e814a812f001404b809d0ed905260a48072813b025c002842b000a072c0cf8027000a23b42a38b5d16e20e8c16c84450139067e002800b065e009c0c68051102e151c4cc8b71152e027406b844515ea09f43f4418d8ad6184204bc01f0c6a00140078819169e2b0404b8b55004e14dc72b8b5716462aa406b82f704fa266c0a5c4470fd1025e01381b30ada22741828167050e07bc0a4814a80a3009c0d9856d02ce0a1c44f8305098e063425a819905f2069c3a38614804f0144013880300a2009c3de8051004e025c0cf41eb803631e20cfc5470e5504ee13b80c8812f067c0f5834d02760e4404980968277006c013834d00a2088c09d802703d60abc0cf805105ee1ec412e83a3056210842a38c791a8e0a9c077849106690ac63688607046d04ee01381eb055e0d340cf8051036615b418281670276088e06b85470fb104ee0288027083a212c00d856d03660cbc17b829f06020b6c170822302760bcc2d388550aa202f421482b10da208dc21c87d885632c0c6a08c751a76304c69e80ab0c7608043fb42af833e0144197856b055e0e0c37b82d306ca0b0446e42af8036067c157856b11fa0ac408e83b905e20dfc08782ff01d50abe0cf80510ad60cbc38584210a760394210826d11ba239424e896283d7194c0cfc027069a0fd40cf8d45160a000c1ee8c15055e346413c801b004e2c140018c151a7231dc06b80510746009c0f542af80a2009c69c83a3036615b400d816718ee035c13781eb85ee1b9c3da419f8036009c1fa841f069a12fc0288361000612cc1d1855918f627ec63782d9091609e43e9835905aa067c38287091c4a1a2c0f581e902b20abc2744559888a1d8c45a82f701ae1b42259c02700a2350463a8c131a2e09e425944bf80a2009c00d83610006151c25f83a3063b351c18e8c78897f15b40d9816704de006c6a08c75182612ce2f68964883f0f741a643f587ea006c028834d1116009c2a387d91a7e31e406b83a30abd097669f8c750cae09721fac051004e159a1b0cb0b16062014567434d80a2009c2a38730869311f42ac4331800a004c3b64027800a002c01380511222035c2a38998858f0e4404b42758b961b3a09ac5b70ac204d42c882c704e90c7622282d8856b172c44e414b829601ca141c4830d5a263a104c34d1201046e41f808e813b006c5714097908612fa013c051004e1a7c1fa8975000a2a9457480970a821a3c2178b351c72046c5994097804e00145748aa50d3e25d41fa80511672027458f80971666046c59a84210ee62cdc0b78653167a1244101c27d0ef1025e1978383012e080c59a8421083e237448b420391de2cdc3d2856f167a09f42478778813b2ba455283f50d3e014404e8b330746080c105892301de06cc0b3826f0d0e120c2488e4f0b8a2cf2101cb33154a2cd408dc763124503fe1c08596812f05bc4778b36804f0144013800505ee025c32689350ea62a8c07f8aab02362ac42bb868f155e2ab43ce83310d91046e13b82f51c4e2abc37087730662108455640ff8ea61934002800f001623bc55782f515620824141831c812f004c0138051012e03fc13b82030236212c41d82b500ca0e8c241868701de165208dc0050026046c4c682b500361d8c56b411b8236001400783490aee2b0c4c887630036185a1a4c00506c20e8c1a4854104ee05bc3ce8e790d920da4710832d0e3a10bc4c84361800a2492101c00500261db41018277000a003c00583610a7a12cc71386e11c4219dc1c884bf08422b0c0e187cf159519de002800b0e16265c48e81c3153112ce54a8ac708421dca1b0c0050a8e2db417a8b6a840709dc00280130236080c1b0898d056a2d1c4c58e2686c30e4425f840306c210ae2a38b6486c3151c5ae881f16d9080e10188c706932d843b1801b15bd046e00d811a840715d417a879d118e2d8c36483a31209025e002800f0016004c07f82770406) (ReplayFast.packedGroup 6 0x19520c9c091009204b40bbc123055e07ec29e85610d9e16dc13a857702ee13fc374866f05f21bec2ee81930b2105de2db856102ee05d437982f904c1024602483370122077c09681ff80161a8a0efc0a1119d024605082c68093077c08b8049012105b60ff816c83bf077c19b820f8a9618c2104c00516a907c60f9887103e9077e0ef856b03b1077e3258369112e100c1a28113066e04b40ef820901ae07c42654209912e10b41a2811305aa192a0f8c2f7015a001446341df912e10b421383450226192c00c81df06020c34183820f038200ac1f081fb0732035c1d882a10e9607d429784f883bf0d1429b802b07a624fa0c7c18f013209d20c7c19f02660abc2a282150256063c0c480e9051207c4171845482470e241a581228133044c41685530131055e11186fd01f60d2c4424091812204ba09ec52f037e19ac2d3412f8a92152c702409180fe024207cc21501f102562a48db6812304b41a28113119e077c1a281130c96151410a8237005616240954077855e14f40ba86e9078622b4104809480a7005404b404980920cdc2ba822d00a604f42ba822d00a602442ba822d0032152c1218157002a15d4097829f003208b42a2863b0676323c11886e512f215ac2ae83bd0bb619041bd8223029a01dc25284f700b2015c21884df12710cee00a801904f20cec11887330dba1d844b3874286772b64000897917050a7e00c8b3112f211da121c54b00322d5c4bc83d682af2d4c0008979176d04be2a28215089a0e0c1ea852f01f324c40fa4091825a15d42a4854b046e2fc202dc2790f15014e0298157069a00642a2854b169e1edc02d4053867615d42a281570f960ddc0cf8091053e014c1a681a90a960d8425c87f10a9604bc31d8b530f6e03e2097c12d122604bc4ad824305b61a221b0c19f0a8a1f2c0ad434d82ae014c1c6429f803a0e82048c19f067615140ab87cb069a014c2a58cab17e637f46e782310f6e1a240ad8bbb04de0a7c16d84b90fe233e41b98091129211ec05e4053833e15143e58897084e10b4029434d803a0d8219dc15702d715143e58215025605ec15989cd0f8a1814039828703e20b8c0fa852f02cd055e1d2833b02ae0d341e6854b1bee37fc6d18dc7194a18ec13c82970462388439983330db21b740b5873508261d84349861f06aa15fc24483a8869b15d42a28215025605a422680d7079a152c6d18cf10fe2235a0abc3a50676055c1ee854b069a36946cc8da1191e18ec2458231074e10c4300861e874f035c1d38b22869b0cec1d2815707ba152c1f187f108620fd46e28df9069a328a1fac3f5066231ac1a68cf487eb372c67087430ba21d921f1c3e3169a000406b8bb287c7122c1f1829707df388471a83570b6a041a1f1cb310002035c5d543dd8676055c2a58dfd1b52373c1988cf916ae035c1ebc0011775055e2a28575042a04ac0b4844d01ae055c2a4854b129e1fc446b8cf6879b152c70143a780022e9a1d2c33b074300541c6c5490e790d8600a854b17e50d3611888530e850cee2ba812d046d0cde1778317825a15240288d3485df006404b428d825e1cca024c03b012e15d4096822d046e0a340968575009208de03f8236851b0ad42a2819f0e2e0082024c049129d08de1168545112e192c015842d07c20e6411781df042a00dc095422f81121f120adc1ab0ada240c0b3817b051a01ca09ec19f0a8a1f2c0d5856d08820e6c11184b1077216b2098c5450f6d014e2b681ab0762240c25885ac809308dc0a98575025a04c4116813d02b6014c2a48048845b10bc089882d01ee08840ebc553039a0c5a0adc13102a615d4096813d02af15242a58e08827b01fc0ef4131846e06840a98545007615d410a85270b6604ac09e81690a92055c36186bd026208b40f981f10a5e09bc0eb82f30f4a0a247088e0f1c161c3424782ba8093152c0248df711d22d3c02dc001176901260d0827902b61b1c71284950a8a07a402d81f9045e04ac0b480491bf22d4c47480f980022eda024c1a102b61b1c15686c10e6a1b0c48d863b057618742c28581090e123c72983cd0eea1ddc23084c1074e03e402440538a9606846e28dcb0c7623a42b58bab02e6014c36087350b0a0da41ea423785de152c1a881530aea04b40ef851b0a960bbc096857502a60d440ef8335034201e424583370a9209e414b8a5b14b20aec7108e35046d0cde2a582ef025a15d40a9835103be1fca19ac5491c110cc62a2867485df152c0d08545042a04ac4e68169027a15240ab86c30d921af4098822d03e2388410a82f305120bbc7098e010c4a33f2177c5d119fe0eb467b41df833e15141a288970c9600740898427085a09242e5802b07a614c41f0855b0b3e0e6444681df0762166c070833b00e613f417780d700ad018e29c8062863f011418f431d808a0cda182c40f130901f611a807c848b033c12242f9804e2422179c19f10f10bc64bc83dc840f045c103403387c600ca158c0cf1a15067e0a783d680e301c401340cf802e009a04bc097019e009c45b40cf804e033c3c280cf004e067c68382b1019e009c30580cf004e067c6838af900020b145c342b180fe3422157c53d0561033e0cf80cf104908de24587d306ae041c35883a507421314231831b09d5033e46980cf046e15243ec4237868a044a067c19f104a234c15782371042)) (q (ReplayFast.packedGroup 6 0xfa407e8e170f1e035c67f4161800e2d7209ac16103d204d40038b34826b08b40f48243051e05841268135051a035c14f42a386da0b4214fc00715e10a3633984911c420d5c003836d16c109360b08243051e37442a58df700322fd424a85e482c30a3c121822d03d209341468161000e2ce20b0c007123e0584339831b1c4222aa146c135080a0a342458781000e2cda09ac19101fa04d2126c1e9049a001c5ad424d83d209340038b32849b07a42028243051e08b43e4824c851f07a414780fd000e2d9a147c22d01fa098c121822d03d20a3c07e881101fa0a7c6ee878f01ae339214fc82901fa035c0038af6851f03f40038b5e848707a44c1824303d208b407e828f04c6122c14f800716550a7e3c0800716510a3e0f480071649093606b870c848708b40f480fd1b6236b46da824304c636ca121c78f01ae337211bc21f055507a611680fd04c607a42a4828f048608b4024824d042a04ac6f78df11be605a4245877904fa08da126c1e90a960a3c121822d009209346dd8de3003200745f58495193509362a58049005a045c245824d03f206746de8dbf1b72006402480fd17ca0a7c15d424d8916012407e812b02d209346de8dbf0ef20a7e06b8498849b122c2a582790666056411886c7053e379c00e8c9c83d3152402480fd1be90676245827903d2093437086dd1c421b143b088ab06b21e4430f83c7033a3a92131c19104c60fa214fc2790ba9011e13e8491008d0a3e02488f8851b09e424581070baa1c7c36384bd051a1e42131c56104c316dc15140fd8a721f3c07e41a78cce069a07ec0fd04c609842a4888e84eb1f7c23e86fa84c703f402485491b82098629c86a681fb03f402485491bde09760038b6481fb03f429c817483bf007464f40fd83be03f41168261000e152429c84ed01ae0972130c007107109765b6882915e907662f38b6c81fb03f400c81d88487012416b41d983b208b40248549193e36745f68231034217f411bc0d719d508b6024893283bf03f403f81df041f001c48341df809206a20ecc01d01f906de0c381268353152403f8dec834f133c31c41758f96067c0bb81a682c31ecc09040fd8a96012432785490137001c5aa4025833e14e416e82f304c6009409340498092026c0aa83368137152c02480f9013603f42b7854903b2373207ec09b0092152c07c85491b9a05ac07e82d88137026c024816b01fa05842b781d881fb067c44b8427003a192c01583e1110a10b409e80e107b625642b483b10cca1d2c2d680fd05ba18320b0c09b009205ac16c409b809215140cf81a90ae213843e5817702ea01cc04d828f036e06ac0b041b7851e15c433381b70b4e040c2dd83c50a2a06c6279846a835301242a581b102ae14540d4888b03bd08262a581df825a1524351800116a906c62a2854b009201e4096894f0a9208143168b550662000467b80d70d4506a628b8682830715bc4734123855e048c0fd8665078623c20bac7cb033e05dc0d48ead00e505ae2df8545085e044c41682210d2d04f61c88324825f06241af40f98b8e03e2081c1ab0b59026e2a287cb0ae2067c220838106fe0e6c0ba817b0962128c47b846a80930124210816b0a8a00fc07988d107be026c08180d701d2086c10f833f024e03cc1f989590aa204f2081c04902d600fc04d85450416138421080f307be0da41548045025a0fcc03b845308ce120c250854b0862040c1ab87090d1615244a78e4517e1040e024816b007e026c1c18045040903a601f8545067e04aa04dc049084205ac079803f07be03a40c181b10a8a1a3c022812d0c7e026c081822d055e152c2a4812f040a1a8c4a78cf707a23822081c42101e600fc1ef85450552036c0fd8103094218a406a83fb05ba10fc02c41b1884203cc01f8045002a0e5c07481b1023e19120c1c049084205ac079803f07be03a40c1822281d3108429d88fd01ca03a433f8e72832714ec105820882d705ac0dc804882d70124210816b01ae064c3b98045062e0bdc34780450a92152c4a7812f1c0e0bd46e641b18a1e16a41ef81de82d701240b58193085218fc1a5820f055e027c1168103094200543148301036108b621080e501d20054739420f809210a41a58421054e05ac107822389b60e62107c20b0a76005447e81b101d208261c1832705a503a618380e883bf16a433d8466837314dc29241b18d1e10843a488e50179064e024816b002a10a41a58421054e18fc10580450372063c266846703f6214427a85ac831f13e422e418388520d2c15781fb08420a9c10580450b6e1e9c23381b104b905ae0248045041e025a03bc04500410126024807702d6060c116416b809201dc0b582b482ef05ec48641758a6e088c28f407780ee0cdc2a5800500fe20ba03bc54b00ee10bc44b8631066d02460ba84ff0dd1020e09181fa80ef01dc19b8549000a2d9203bc3370a9615241a0854900ee0b641044077858a0822024c077031e012203bc077010610bc44b894e81070124048827480ef01dc02484d911dd01de048804902460abc0fd8193025a1b3c2db817700ee0f0c09e80830336196c28184f508a218a417b88c9092225cc3098e0a8327064c00c80910092048c15781fb066e158436785b700ee0f0c2d2819b0cb6172c2bb81df040b152c3ff41df83be122c10285490a9609e46e641df8a96) (ReplayFast.packedGroup 6 0x4591402d80ba01fc016883105a905de2b9882a80bb026c3f7802d00ba15cc415805d00fe02da047c5390b96023a037c0350a7207ba014c74f0ef612bc14c80290b46142202ec02d10620174037800d00062a3a037c05d0a92152c04d823105ae37ea02ec01100ba20c4016405d8a9201746f9854b0a9208c404d82eb1c0d01760168397030a10242a48231005a026c1048437061e07d429c817717622d2400c806f17da01746f883730f0508261188208830b08c404d85490a960612118c23104a604c4016425d808a07d2129c045056508c62a5804503c10766297852d09c100b6016807f01361fbc008802d00fe026c3f7854b0a9200b405b88e91bd1072671c8415036a14ec1c183af0cbe0b0403586d2805b152404d802d187200b42a480031659068e35f8191072210340d1402d805a152404d81c9121e312a0e4c0110a92000c5a441a187d21afc0a7802f857e0892016c549013600b462d800316b900b6171854905aa00b404d812d04ba0b6412982f3005e310444b864b003a10d443f8c0303921a841d582310fce16845e48ac904920684011877c805f152404d8337112e192c00e887f06d21a842b4839f06aa1c140018e2515c600bc0ec4337805a1524192c00316750bce01682d90136225c325887f0d420eac2ce85cb0be10a7e008829e85c7006416c42d785d637b216ac2d50136242c022809b05d50ace00881f48517152c2a4802d1b99098e100840b07c9082604d82f283ef11dc59841e18006002454641dd80e616e42c941ab921e06ac5a0407b8b8e01ea016c89b005906ae48780031889069e29c814d12be16f41a4407b851615a40d3402d8a4e00b403d415f8356057a016c07f005a15cc29c84e1041101ee03d802d0136041c2a4825d05b20bac5d880011691061670082eb1bdd057e42788590e0205ec34241078302213c083852b02ca1d540b1821b0b620aca083c84f0302138419c81850a5e057c3ac81dd00e60a1c43682e303ed00b6016807f020e067604d87ee820f0044016810711d207d2083c2d500fe00b205cc32910ca0cb205bc12d00121a8a016c527016e00b404d85490022316a05bc2d7005b00b403dc09b121d00b60f08107016e00b404d88bd033a026c4b4825d013610dc00184090a720254131801d01722d142fa863b03f201ec1bc88348637026c3dc42d7820e00b40d441e1805a07820cec5491be5041e05b802d033a081404d81070022152c62a8c5909161e0462981cd8a7e098a083c09b020e152c14f419d805a0672083c54b188502de04d825d016e00442aa40b7805a097405b40958a7208340a78128805b149c0e6854b0a8a097404d80951b42041c0168345112e1e2435083ab0b3a15243e641078136073404a825d0a960bac6d0409586360b5c12e81cd0a8a026c1a288970c961e2420183690d420e7c04a848b020e39ac1a9431b839a152c591809b000630ca16bc1cd04ba1f6a0e6c52703990b1e38c87050b9d07360e6854b003a0b5a0e6c09b05b20c6c16381cd18ba000c5af41cd84ba026c2a28133068a225c32587891102073435083ab0b420edc3dc81a10a92241c6578e0d1c1e02ac31d87ea858f0b64163809b075a1dc4001854918c50c6e04d825d05e70b64175c545063e0d1444b864b0f12134c24086ef07310b662a582d78136097e2a48c570a92097a16ac54b01360b46168800300022df2168ca8d00122b02163c54904ba026c163800318bd0b1e12e8b64858b264c62842bb8a8a113415f835b06de0cb215ac3b300b10a06108828085670834039419d8136152c0ce41e18136242a02cc1af03c201620afc1650526213c19c88cb10da057c171807285570d3c2ab429f80062cfa147c85b0e6e0c72146c04510ed0a2621d805480d3061c034807284bb026c2a4854b04ba011412fc00316a909760228c56849b0a240fb419d833a2df40088bae833b00340048c42810300240ce848b01020fc2121c53b0e7e1132116c3bd05d5028e2a180a30846088441685c106e2398c045420f815202d428e84cd013d03f622981010151026e07e80450092026c0fac5490a15026e2a5854901fa011404d4135808a32a2051c423044221d4051808a81fb03f409a815b8a72074207ec539026a1edc0fa815b026a1f2c0b081df044203f42e58e6083eb07d400e854b026a012459f883100022eba0adc15b026907d600e820e83e7085410d82b303a214b40fa81f304fe218c12f801d03bd074610a821b05661f2c0b0871703bd057e0bd812703a2057a10dc5390f89083e09a812d0a721edc0f4c00d0d45077e40e886282c3086c302812882b71f2c0cf815a826b04d40b0807f0a9615240248de882c304d403f8832826b04d429381610a92375c02480fd026a05842a48def03be03c411681910a86384c705828d01ae33f20efc7db02c304d4116854903d203f4078819102d201240b08ddf1bb637046e9836d008e035c671416181fa03c40c8854902d201240b081df041e09e43fa828e841f001c5b841df8a961524078816901fa01246fa8de904f20ccc11881de82c305846f641e980922cb40038d9c826b14e411681e9048604d4107854904b9083e07e821507d204ac0b4820f049a15242a58e191c0e385400c836d17f222ac71185d2849b08541f48549049a122c3c0828f800e2daa126c549042a)))) (q (q (q (ReplayFast.packedGroup 6 0xfa40ce8d4d184607e42038727198e04143b48d7a85e704f415842c184360ac2017c02f05631824683402f83b206040d08d630a8a3a9c19c88d1005d06860038b12821f0ac40228d0681b30b0406c82f306a503662b1810f01b20b04453825281b30b0445381a105e603645ca80d705c7307c0018b0e81b30b040d088a701b20bcc0068d5884b700345ca410f85c6033a075c01b002e096c087851501d50d4e06c835301ae25121a9c35303420364006895286a718dc0d0c1a106a6007c06c893c83fb2c440068a8683430d4c00f87a9033a081c02280d901ae229c26887d50342132c0fe801d01d9068606b81a083fb34440fe87d686a70414179c0cf0ac60b8a123c147112a006c1234291967e000c6214105820a341c1488b9901ae0d4a148c0d9050b00346b141058bd603661488285114e03640678067020a233c6ad4105820a0a4406c80cf1242067414282070c110416082829180ce055406c82850a92233c69a42858a96041406c80cf025f151c29a410581b2033c04b81230f09036617982af0a7a067c04184a7050a0364097810501a90a161428291025d0bce16b802d027a084e10982f286a7308c1a9835b8022358a1a9c13d069f2e641a6c00116250d2e0088c2286930c544a24341985a0114354433b8a8e30b219bc4ef0aad0bee02288e0850f003c0028aba84ff07bc6ad42659a96001c586424f8092251c0ce423d800a2c32104c045106d02be12780ae83d7000458641b39aea010c6bc417d88d21234063c0ef018d056e0d987390ae6206c33c850d00e605f417d4031806220346b540318062333c58c8003000230ac06b8ba0820f099405e40318412041c6a9823d1b1a056c687854503d6361c24685d10ce61b243b28d5f1cae364c13e80310c42187c2be86ab0bfe3642126c241049908f658c815b1a1e04f40008ba084330e1c2c786e2841308640ce4107820e2c6400380011ad604c45d04107820e357c10c819d1a1e36441038208820f041c687815b800a2c62083c15b020e30ac0048ba08437086c08340a7893609fc143857311820f042e486f70ce200d433c8073014e11d411e421b842a086a10cc07f043107ae0228218815f02bc0f543318a8e0cc403f81fe86630bbc683416b8a7205aa0ebc01504ad071631d8970833b2c540ce80051a11067619881c51ae106160c2819c838b00746428b15008a35f46c084ad1aca225c1a284030dfa1a641b4871903ae000c21988cf005630946bf85af038a0cd60448ea683af150c0038001000635945cd8c25027a05ae0b581d68663151c6c0432b9afa0db46c243298e82341a190c6471b110c5e0168b1684d3069c03941898a7e3a0c0c48269024d075e4168221085e0cb40eb811284af095c5ef807f17b6151c5ec832115422f5c46c831700062f0a18bc3450a6e0c5c5ee832906d202b45e580d7154200045ba4321800e2a8218dc5471189036e01f842101b6189a0a5c31b0b92009c4338321028e1a4429c81110656211c422821102950cae239847907a50c86121831b83de0c5a121c527004d0456051884b022906d625588fd0d1a06d41214317808a095a119c5430a7e08ca12bc25717b10bae02287cf1bf909a629f82ea84cb099413481288427000c43041df806a1bdc338838300ea208a0a1c14310ce1c4410a891903bd06ce13f82130099059e067889f036613940b34247848e04a2187c0cf113e06cc2728700820701cc2618102847b113c11e80a885f7216425d82ca85e72aec0048a86845b1b9424e822c85b3051c16c42eb828606241b542e38d22051c2df82d98df613bc13a42d7828e273435988b30df613bc2ef847c85ab033c68042c18a9600b40aa80970032209215fc0910dd50ace0d4800f02aa004c0028b4b00922b2a14fc54f0cb23a9a14cc29709160fba145c0130af5094e2a38d60845f01143fd8c8281db18cc64180ed00fe3212076c22f18fa2b441a28537008a321c1298c8b0ad2395c17d8c7f040e00ac4678c6d0b7616f400187230dfa03cc1988bfd09a63194446819f046e199425380ed08d5094e02283ad190d08be1a28ad10a6e000c002872306562ff41178c6c846712a42e280450802238c237845d0a2a190a02fc01d198231f402f8d4a8463045c067421d92a6358a10ccd910413151c6bb42058a8e36520f7c1ef016e0014009807f0a9205541028b490c5e2d72102c04516c907be05b81a9805a0bba05bc833016d067640a86f908fe01920c2c0d70431047e0ca874d1d4502de0fa809b0092003c3f7409b862e00b616c807f005902061cd817f08820dfc1bd8573043a12c42b9810307720bf435b88f4805b020418d802d0102026c487809b117900b604080b7008a047c04d802d075a15243d7411f8136155205bc19d010306141cb802d0102061408f80b7002206a208fc5430f6e047a0c2c549005a13b419b8081016e007400c8dab1c2208cc3e08bf6816f06141cb80b6830b00b42a181850f6e02de2a480b7005a152404081ef09da0eb40018b7083df020400c801d005a0cdc276804500062c9c5b38aad092a2b720c2c081005a026c485811f808a225c00e864b084a047c22c83210e9502060408204816f000c0088b48810306142a5829f016e00b42a187b70a960a2c016884b129a0cd418a8117052e38d40018081169d061617d802c80bb) (ReplayFast.packedGroup 6 0x212207bc5190a460a32014c1670051026612c872f080101be2a288d080530264037805100510336662800d170901be29c806f0f6e24f2037c06f000215143db80cc81c3000457c40cd8c6e00a2050c327150d0266002806f8fba00a2017cc2101ae2e5a014c029033a054c0378099014207cc01783ad018d00be0378029033a00bc1678295015b081c052c005161d0286037802f08bd026601784cb00dd00be037802f02a6045c0fe402f826200bc04c84e3162d026609882130a8a02640ba80c6813300a40ce83ad00df054c03780991846028411c8541001e341c3db836a81430d2c04cc0991ac601bc0068b990f8e0ce204cc06f0052044c07b83df0132028406b8222814300bc6b9806f0142356c07b8369005206746638067015a141c39280c70e0a09ec16d4099805e35cc0378029014a02645cc800b1a0d01be1a78031005e35cc014806f1ac6033466380d7069503360ce878f020a35d2037c03105620bcc6ba802f1ae600a40ce854503021f1440481f9018e17d42048c2301ae0642017c04500de033442580e117320b0401740e180de01141a640cd808a01bc066835b18450336022806f1ac6203c0378045019a00bc07087c71a0d038603780450bd503360378045058101be03785471ada01bc006860b008a14e43db86a280df151c58d806f01830014028406f8a8e011458d889d03b2000435140379276307a014c30f006e00a42a3806f185a00241b7406f861e00a42a38d6d0052151c01b830f002230b2014c30f0052011403780c11ac501be0148045061e35e4178806f066103061878037005201141a540a780022c6a04ac045069d00de014803704160c3c027c0450d460a142a383811ad900de1878029008a013c01080370de212740bb80d7014e147437b862b0832113c05a85c101161d241228301021a083a027c55d006f00a41878037009d023e315867904aa1002027c0d7038e01142b9816302f2013c07080390e1e0df439c85c90cf2056c3158020809f012c1e5804e805300a4187807f064100a618780288103051419b402981020d8c0098028806b33442a3807f198d00a601481d101020fac01a807f011e0254149869c812b0d4412782950ae611b416587010a5a073c161819901ae0b1a047c3eb052a15cc0608537058e01fc04081ff06c500d603f8035011e2e64040800b06c5023e0408363006a151c0058ba2806b15cc16983830de200d4066816503bd020604081d10052086c03f81e8805300a403f88e081030e6c0bf8081012a057a040c5730a8a13840148b9500022c3a014c07f0ae609b429c84e1069e0fac0f1826d070e0dc41cd817b02fe15cc2a284e1005218dc0048001157605840ab83b9020500a60408029011d0e1e2a38381800e2c6a1b8c15304da045c0fe821c84db09b41b1c035012d09b61b1800b04d90d8e00981d084db045c067837104d90c9e06b8aba84db01fc08b80cf0c1108e60f98d62840b2e7406b8c26818f08146bd80c711f5082e29d826d0416108447e849d01ca239411c832706c5040e2b68102836b20fc0da41c9832607220b5c09902d5072e0e587c2861b0c340d3407b85fe01ea1bfc9a510bd0dee2bc88ba82cf15b40b3402981b200a21bcc4dd019d0b3e167866086ef00b40ce42cf8076025a130c5610a8a098475342c79c720e0c3908744818f031c4098d6e818f0b3c617801904ae035c6698b1d008a362c002809700fe06743e882c7003a031c64542cf80062c720fec1f300320b3c00381fc859f20c404b41f380fe15346a582cf0c1607cc4a242cf833a01146b38d590032095c1678cc5091a03bc36a8d6c86e710242c342fd85fa396a1b8c54706df0bc45d1426b84f609aa163c6af08ae0b1a1b5c00917310d861868307032e0d0a15fc54b033905460a882f906060afa02dc63b02e61a0402d435f992e011464a4353860a035c1da433380fe0672170c54d04f6123c2fb8d6c859f251410cc0d71279079e022821c83a335b42a3807f1ac505f60168d6300fe00b46b181d103f200b4588819d008a359c00e80191902095c4ab800303ce308437080d702fa33120e8c02d1012352c095816916220074640895700060ccc61082771151064666381591aea03c46b882cb004a21620acc397198e0564248848f1ae235cc051821882b33534663827d0a7e05646ad88d50ce5056615482151ae604ac247816911ad03c60e88d7701e209bc13d819081e307446bb80a31ae60b3c36480f102d2088429c849102b235343e28b9906e61efc05685130e0a0b6e22b83ec859f388471a87990b9e358a0e8c49103a21d0c3b28e211c6a0d5c1b4836d1ac600fc2e78d7283a314e413e827b1a9a07446ad426b81e204ac01881f90e861d9c1dd42198b6e1584451853304d608645cc426b815e0a120eec301061a070415f40419086010437787df04d613520c8c8151ab504161798d63069602960ce80d7198e12340528191102a04120c8c19d01ae331c24680a5059e35341798d6300621e3438c871f0d8a12f43048d070a7e0fa428882151ab502960ce82f31ac615840528353006220f430483691a0e14fc0c88343046e0772052c2f301ae331c6b182e105b60b74052839f0e3a1c1438d878d1aee17cc0824353820a1f8c158410585e6358c6ad81050673004c683410585e6358c29083950fda)) (q (ReplayFast.packedGroup 6 0x152c12980958462014e04a88a300a6033c099805c812b006c029c0cb00920bec013809500a6009c02480ff033a165c1b488a3018e075c069c049021a22c42a38e21052e355204ac4210ee6012404a40cb808a032c0698c2305e60782069c15f004e00b402940cb8a96228c3c28133042502be11581f080db074c0368892810f005401340418036009e0208547004e14a4067810d010e2d2459685450f9e04d45b840878006009c29480cf010e043429c8147062202bc1e780cb1872035c08a40cb8bc61a6c63180d711b502be01380cf028e14e40868d9d0bc61f3c6fa409986c221bc4e68313057a22941818270810f01042a3802703c6033c02e88fe810304342a38d9d026a37d2030c0cf0a7e051c04982750b6e020202ec10d028e0c444e682d704e60af2020c0450082043404c806100ba009c04381b50a522eba043c041008a0264030805d004e14a41688087175d0266030805d004e03540f1810d008a148400b81c7015e032c06980d7014610c402b835d013214a45f48de51bd6339c4968de681330264084872f01d1034e0228061004e017400b80af01dd032e249814109ae0fea060c0e705860c2a057c10d036a0e0c0c9853b0dfa09441f383d90da6197a030c045015e0434013805d00822e9c0308d9b1646005c5f18da101aa0f3c6d38da90872336400180d7186502be013804100ba018402280af175e0f3c09a8bba815f009c02e8017018202bc0d181e3021a01143e78147026a1a6c5ab843101b6000c62c40af808a009c030801717d2030405780cb19ce035c07740cb80ba035402282770ce611a43e780cb092237aa060c53900b902be022802700ba01846f08545026a0baa030c529004d010602087cf00ba003402285450dd90176067802680830114086805d004e0394022885c804f07bc0138061018202bc02080d3008a07fa069c097038e08b2020c04101c22e1a020c0fd0082002c5cf82c90062212c18240af815e010403040af8182035403080270a8e02bc069811d018d034e02286a31b1e05cc00085ef082102be2a380af117d03060138045021e03040108107128903060228021021e009c0e380c7021a03046808c0b12f2034c1e48d051a1a098c01840c1800a0302087c02700c203040c9800712a5041e2a281c881831f74030c045004e02541f58061021e003c61181930bd501860138095008a01846118193018103a6280836680c3011400888e91ac5009e01381ef012a009c02281ef00c2341c08380e9027a358c0088c2302b222446bd4107804e01140f780d7020d03a6013804503de03a4083cc230207000c58940e9804e07bc0228cc71aea0184683819d01e235ec0ae80c18342358a030c1ef00c2009c02281170516003c0058d6318462e6442582f301ae00c46ba82f5198d018608180278a96151c0138b1a805f0a8c2488ae6804f009c01780c1005a0106086879e805f0afc060802f0a8a000c01687cf018e0a5c2f185471c42018431f81070082334461680db81ae036a030c547005a031c3df8369007e30b2017c0010006001c0168031127a25140178cc504ee14e43e780c7039a12446b4877902d209aa020c7cf008a04f413080410636018404540e5826a033a043c53b084203a40c9808701c9047611987ce81fb071c06340d581fa14a407e813101aa047429c81350f9e328209ac1470a72178a06ac11d01aa151c2a281470d3609e43e78cb082630354086897a81fb03f4117411d81aa033c2a587fa81fb152c06ac04507d60474076802d031a03f406a411d819e14e4022810d191e04d42a480ed019e051c2f187cf195503f6016815481ab003c0ab4085838e12ac086863d0262047433e84db04aa027c1fd85c301aa0a74082808501f904c606b84ab021a14bc2b282e707fd045619f803e8157009c00d80aa8207043402281628177151c6c74063830a212c293866c804f009c05d8063015602ea077c90f052102ee013884b01760114145837b1a4a035c4d440bb9096033c2a5835280cb043410440638b82212c022806510920ff425080630c1e1172032c1470a86212c022841705561784191402780ca005c01380ab805a212c051894480cb01942e08099004e150c08187cf04860454051804501de04342188057109626042e080bb10960114055813081df212c4b040ab90960114077879b0156004459f4131921e310a081c065004e00b402281030146308a081c045005a212c1ad4065804e0194086884b0146252a032c0271096019408a8103014606aa081c5431096028c3e789810746212c13b89690c0e2582032c0271096019412180a312ed0196013802d0146149c4258d590022307a013c84b05ee040c04b80270262058403281ef076a004c0c28d5880cb152c13b80271096095c0ce83a3076a18cc03280ef09061a1a0b0c103004e025c425801302c1058e4a68d4c8263040c098415f808a09fa0aac045051504c6013884b008a0a2c0f78d628207005c0818013109604c430541039096057c425860b02aa17044258045000a003c55f842302050586086804512a2352a0afc1ef1a09056e02283eb0bd6043a0abcc01009232620a9c14b17c90516022814b17cd04c62a58549005a011469a410d8052152c0168045104a00a42a580450026043402489a4821b097401441058e760b32081c3fd09ce) (ReplayFast.packedGroup 6 0x1146b18d7906da010c02380c6805f009c005811700760d4a010c0390042009c02a4021809a002c0b7803b0ad61e8401881c7018e18ec017802101ae00d41ba827d0d821de439a8282805f003c0054027809a00ec29b87cf018e212c018800b004e00bc2a380330076014c6c7403385923582017c03b0a6e1f3c063884b0062002c02980451aea0b246ad40278096002a010c03b0681002e0058097005a008401d802f1289008600580970a8a009c2e487bb082a106c37a820d0422212c086889b004200cc186807304820bb442b88f31106114c04f88ad00c500ce01d800b00ed008601d800b012e009c02285450dea0834108884b00421724186824d00e5009e0058097005a00ec2a2802f00660bec01380370c7e1f3c06382130bc60e2c1f9814f029a114c2508101017e02c40544037805e002c04b8545006e0e7406040378016025c016803b042600be0058097005a00ec01780370d4a067201bc03b0016025c016802f02ba031c01f83690a8a0aa4051803104ae00cc029804505f6034c6ba80f100b6331c06b8b98805f00bc06b804e805f08a4016803b014600c4028819d006e00cc02085390f9e031c0328007005d014601d802d008a08a4028802711c101461148051107e0212028c03b005a071c0638229006e014c019810d008a015c02e81f9043e1074035805900d2014406181730d4501662b58365070a0162035c03b005a00cc1148065014600c401b863b0ad6120c3bc874302d200d43ad8539082614c413585d707f235842fc896e80cb09e413e8cc280bb15ac02786f701c6023c02c867907ee02d404540598c7a0bf2027c03b005a013a01bc02d007100ce022803b021a00b441b400b83de014c01d800b00662e7c02e803b00a601940058d0d0a6e003c6148525002a009c6ae400b809a019401d800b008a0ca2005c05900ca00cc01d800b00d6031c2e28015006d01ae01d884b0062011416488e0801700ec2e4800b1276003c5bc4065810e0192034c03b0199014601d80511ab1019601d80590a8a01943dd85c905f5019601980590076108410940638b7616aa02ec00d1ad101660198055807624f2028c03b04b500ce02e80150b9200ec0198051005a01bc1a0802d007601542a380031635015601d80450205014601d81ef008a0ca40f78033009700ec0dc8286806707bc019803b02b600ec0288013008100ce01d802d00662512020c03b03cd00e601d8053008a02ec6ba4033808200cc03185c90076014c0868065119a0f0c034885b00aa13ec02c8039023e04942c682a88073035c2e4803b021a00e4044804b03e216b42b4808c80d3035c2e4803b021a13c424f82a5011a02240f8406581c6035c020803300c600ec0298045063a12dc03d89370dbe132403281d508ba11c42868073035e1d5c3014065863a00ec019806300a6038c06b84b700f61b7c264810b00821724086841901ea0ecc03582b505be00e4044811f016625f2020c03300c6172401d8053027e0e4c28c80f7076601ac1f0831d01ae0b7c25b81bf0ad21b7c26485a4806700ec02986e50aba0ef437b8979093a12ac33c8041002a01742e4850d03e200cc16f81bf035e23cc36f405d802a009c022875d00760bea020c03b002a009c02e815f0082094a02ec015038e0f2437284ab093a0ef42b5803b021a172404681f100ba084403481bf0b5a089c22482ec80bb04342e4808d007606f4057824a809b00ec03240378076009c681800f006d010602280b6807700ec02e804d008201140fb404d80ba00ec0678147002e14e43e780ab061a014c086804507d6006c1898093004e0d7c20e804d112a373c6e58dc9028a1fe406b81050c760b9467084311251017601d80cf015614e43e78147002e0c34029805d00360c441898093083a013444a87f901ae045408282e50a52009c029810d1926337c24c81531b8636f44968dbe80bb00ec06785390f9e02f402e8081104d017601d80cf0036017205ec03b0082262418a8547001a3702049c1ad0376033c029810d024e0c4c45287f9009b006c026406d86860892026c03b004e01b42a3804c80db009c02280619662000c61f404d864a310201dc053008a172400d80bd047e08ec01d811b00c6033c1408017027204dc03984970126018402681ed01d6061c0db886f0a5603dc1448393094200e43ab806c809b006c01d80cf017a172409c823b0126018424b823f050201cc09b811b00c6013437a8379139a14ac0ed887d051101860228695042a0aa4045852b01a210640c780548077033c01d8017029500ee01d82430196006c05e823f0476013406d887b051e132406a806100e5036e15c814281ab032c02680bd047e043418481ad05420de42b486d6819702f411f823b0422085c13440af85fe0c0412080ae817b0bb4426872d019d024e23a80bc811b0c0418382a10cc5018615b837880a72284030808d012600b402288a300a6358c36785c1039a22ba049c08d00c2057c013801501260184451810d0a6616dc0ee81510221023606a80410196014c046802d070e00b44a940d5808a02dc0308252818b0b6406740ab8b82031405540cb8a96045c067854700a602560098d6c80a70254029884b1146043402280cb01aa036c01880c71a9a0bcc0b68b9881b7045c022804906fd035604a80530a9604ba065c09502be))) (q (q (ReplayFast.packedGroup 6 0x1403f84ed033a0a6406340058026004455d800518150046008800b000e00946b980211af207940ce82f106d50096010807f033a081c005807f033a006404b829900062c5a010c02900062c32008c067018d001e0088003000e152c009833a800f033c29c81470626001c4338527034e005403940078022151c009800700063102003c00b0026151c0678147000e27340fc802110de05a40618539003600442a58029026a000c6318c0905ae09cc033865118c20af4123826701be066c2d780b906d21eb2003c0110a8e004c001800718950086008854b0052151c009800318710046400854b0052151c00980cf028e14e40108867159200445a482d70a4e21bc4e68313061a0af44ac8015847e0052010c54b0052151c596800b019e051c29c812903f20c440b48529002624ac2a3813501862dc45a48af5118a019c06f85cd0171005606780251129004e0098015019e04b401488470622088418680c505790056009852901ae009c01080150f25009e00980cf062205a442381f9004204b40148015004e030c01589871b3500ae2948012804f004c2948013019e211c10a8021002a209c6dc402583760522010c01f00270084012802d00260bba012c00b0056008400a8079004a353c01781eb004e2e4c6a480d700bd009601a80250066008403c800b000e028400e87028027004c0194025804a002c01a82150066008400a80790a721a9c09580c702d201fc0ce8037173a08141f48ccb0656011a01bc2150a7204ac0b486a7018e149c0188405091606943c08219170a0fa46664035801a00ce00a81ef006608646624033802a07bc6b681ef006e095c00a8021006600d46ac81f30a9a0274063889b0c1500de00c8020806b00540f7893d03de005430581ef002a00840198035018e0cbc29c817c806b035c1708cc48067002c403402b804200cc014802b0a9200540028b4880670084009802a805f01fc010402b835200a2012c0150c15008600a802103ea0872010c833000e237a00ac021019e00540c482af010606ec04840158042033c00a81470036033c2a280490052273410a80988043009403f8020804b005401083450c96225c089842d00560f84467839880430124010834d0a8e029a010c6a3002b002c01280cf01ae012417882f7033a00bc1b480210032005401b84430a0d0086005802f06d200cc3f28025019e0124178819d01ae0bdc01480970042031c3e8823d00161efc384868b0e0a0ab413e83750c4236146c785ff0a0d008603c804901ae00940678537006a0bc417b80330fca00bc1b48097004206740148e570ad219942d6839f077e0d5401b8705091a115c41b813b01490086178819d0a2a14dc014819b0cde00e40638e570ad2199414d81b1004100e601487bf0e121a2c01e823c8043002c014866f03360bc40ce85a50b7a070417482dd0072031c25c87bf0a0a1c2421e868b0a0e00f401040398a2a14dc0148e5708d6120c27883570e961c2441b868b0e521eac6ae402f80661f9406b82f1004a0bdc0678049033a14dc01a8029054e192c20180370242123438c86c51c760d641cf802f0ad219942d6819b0cba095c04b883707461eac6ba402f80160094067804905e2067406b82f70c9600dc153840302421c6471d86c50d5e123401987e50052031c01784b900720054221845b011224bc064811904fa0b5201cc02904ae025c41b81c306ea35d2019c537004a033c024802902d200bc03380330722062c09186230b6e070417c8301022100ce29b803502d200bc33285691cae019c012804901ae1454014844b0a9e0c6430684f30b4a16f41618194805f00bc3b983910aee210a017c00b0092009406780c70a6e035c01482f105ee06743e88033065a0da4023802e8067002c01280cf009200a403c8403085e00c4019802104063612019c029034a00be11e82d4804b002c06b80490052151411b819f027a256401a8515004a211c0a3801f0622006c11082150a9e00bc088845b037619ac44a8e8505ca00cc25c85cb0a0a16742f840338cd63a3c279860c805f022471c402580920094063816b027a151401a8515053e00c406b802900f200cc01b869d11d206740178027042a174413e81711d4d00ce06b803b112d00960248545006a067c11b8959027a035c07c8183033a00cc3348025080600e401dc64b067e0cd201cc029006e1a7409088370f66238201bc00b06410096024802901f205ac28a829f01f603cc1b48569004a0e7c27983550c1a1bfc137829b0e6a169c2d7855110de05a473c85831aa1009644b856901f60da40798049005216b42d2819b004a1544306886f090605a41ab8619106d00d61c581fb110a1662019c19f0a8a08dc4ac838b0ad2199c0df85ad078607ec1c786b4805f002c0148057033a12e43e8802f006633046a8827b038900ce0058279053225c431d8d84805f002c3e884b900523524014805700ca25c431d8d5c804f009c06781470b6630e42a38032804f009c132802d0395009e0138021005e01240ce88ed018e35541d6833c805f008460e8c350a9630cc1d682b2804f033c0138545186a395c0178c3a8067007c619402f801630dc1d6897f1865009e48a80ce8043002c61b80491a9d002e0f78039004200ec00580270a8e0252010c04d001605bc01d8021022e00bc17b819d004e) (ReplayFast.packedGroup 4 0x6e72b80c6802f004c611401180520044024825e802300444198028802307d40144009800a007c00580050012001c009801b00060b145aa807d15b10026002801f00160024002812d0052033c003801318a230cc62780ef00220a6462c40118016001c0098005002e2f1c62880cf03c603bc560854500ce315c00d8c0108b608d4223802300e2091c09c877e8013001403f8007002603bc03f80cf000e004c47482d0800b001400480130fde003c004809b00090026002802d05de00141038347035100160028013128900160058007002600140188011184635cc1008409003a06740108483004a331c38380c70ade00243ca8b98804b002c0108483003a067400380111ae600140188013184600a46a6868d1aea0dcc063896d06d500860058007002235cc00280310026308c20482010f2e1c5438f8413097a176424285fb1af10076005800503c6001c01480111a9a004c0188c23040235cc2048769018e1c9c66380d903660aec005854501be037405c85cd00da3a9a008c0130022006414380968023001401880110402001c0058897003a100c0768003162e1f5c58d4011801615140098005063e078c0038c27157630b400c830d04ae0d1444b801d00ea1e24076824908ca11bc22387e0800b002c01480070026004460e8c271846)) (q (ReplayFast.packedGroup 3 0xc5c0098003184d0016008802d0026001444d82e28013002400f8015002e00b430d800e802f0054009802d0691005600b80968023001c00f8000801f004c610400d8bd2001c0008333001a001c0568000801b002c007800d000e000400880150339005e00380190001005629b83ad0035004603f8008801b004c6134009800e000600080cf03de0ac2000c00900022a34009800316f90006006802d069a000400881470b660a42008c5270a8a00240088021028e0c44189830d032d0006000801c801300b40048b13005a000c00b4009801214e40a3831310ce00540db40218a4e0b62004c0090026018200ec0091661) (ReplayFast.packedGroup 1 0xf78011001a001c00082ef000e000403f8009000e002c000802d00220ddc00280c7075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27362 : (runProg 6 (evenMask 217) (s27362,get4 s27362 0) p27362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h78 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u14 := (R u78 Z671 78)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have good : Claims4 f s27362 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4995,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,⟨(R (R Z2135 u73 73) u97 97),Z7179,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u51 Z3017 51),(R Z7780 u123 123),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u2 Z479 2),Z5275,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1498,(R Z6715 u68 68),Z1498,Z1498⟩,⟨(R u112 Z2287 112),Z7322,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3318⟩,⟨⟨Z763,Z5508,Z763,Z763⟩,⟨(R u96 Z1644 96),(R Z6797 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z7489,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3663⟩,⟨⟨Z1127,Z5805,Z1127,Z1127⟩,⟨Z1956,Z6919,Z1956,Z1956⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7610 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4848⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z5020,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1353,Z6368,Z1353,Z1353⟩,⟨Z2171,Z7217,Z2171,Z2171⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u67 Z546 67),Z5342,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1516,(R Z6735 u68 68),Z1516,Z1516⟩,⟨Z2334,Z7361,Z2334,Z2334⟩,Z3395⟩,⟨⟨Z924,Z5597,Z924,Z924⟩,⟨Z1750,(R Z6819 u68 68),Z1750,Z1750⟩,⟨(R u112 Z2479 112),Z7513,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3708⟩,⟨⟨Z1160,Z5857,Z1160,Z1160⟩,⟨Z1981,Z6968,Z1981,Z1981⟩,⟨(R u119 Z2823 119),Z7652,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4929⟩⟩,⟨⟨⟨Z310,Z5049,Z310,Z310⟩,⟨Z1398,Z6484,Z1398,Z1398⟩,⟨Z2200,(R Z7246 u123 123),Z2200,Z2200⟩,Z3168⟩,⟨⟨Z618,Z5368,Z618,Z618⟩,⟨(R u96 Z1558 96),(R Z6755 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z7411,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3517⟩,⟨⟨(R Z1014 u52 52),Z5667,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1845,(R Z6840 u68 68),Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z7545,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩,⟨⟨Z1195,(R Z6012 u68 68),Z1195,Z1195⟩,⟨(R u119 Z2022 119),Z7039,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2927 113),(R Z7695 u123 123),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4945⟩⟩,⟨⟨⟨Z360,Z5212,Z360,Z360⟩,⟨(R u96 Z1446 96),Z6612,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R Z7285 u123 123),Z2242,Z2242⟩,(R Z3235 u55 55)⟩,⟨⟨(R u78 Z714 78),Z5430,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u96 Z1602 96),(R Z6776 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z7435,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3560⟩,⟨⟨(R Z1090 u81 81),Z5707,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6864 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7586 u123 123),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3869⟩,⟨⟨(R u96 Z1247 96),Z6124,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7108,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z7733,Z2988,Z2988⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5000,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1330,Z6284,Z1330,Z1330⟩,⟨Z2146,(R Z7200 u123 123),Z2146,Z2146⟩,⟨Z3075,(R Z7796 u123 123),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z504 78),Z5301,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1504,(R Z6720 u68 68),Z1504,Z1504⟩,⟨Z2309,(R Z7330 u123 123),Z2309,Z2309⟩,Z3326⟩,⟨⟨(R Z772 u80 80),Z5544,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1649 96),(R (R Z6804 u68 68) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z7493,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3670⟩,⟨⟨Z1134,Z5813,Z1134,Z1134⟩,⟨Z1962,Z6949,Z1962,Z1962⟩,⟨Z2776,(R Z7616 u123 123),Z2776,Z2776⟩,Z4888⟩⟩,⟨⟨⟨Z158,Z5030,Z158,Z158⟩,⟨Z1358,(R Z6396 u123 123),Z1358,Z1358⟩,⟨Z2178,Z7222,Z2178,Z2178⟩,Z3143⟩,⟨⟨(R Z561 u73 73),Z5347,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1520 32),(R Z6739 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R Z7368 u123 123),Z2338,Z2338⟩,Z3434⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5623,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6824 u68 68),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 (R Z2487 u80 80) 112),(R Z7529 u123 123),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3759⟩,⟨⟨Z1177,Z5865,Z1177,Z1177⟩,⟨(R Z2002 u55 55),(R Z6980 u123 123),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7659,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4933⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5193,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1410 u123 123),(R Z6528 u123 123),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2208,Z7254,Z2208,Z2208⟩,Z3182⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u14 14),Z5380,(R (R (R Z643 u5 5) u9 9) u14 14),(R (R (R Z643 u5 5) u9 9) u14 14)⟩,⟨Z1572,(R (R Z6762 u68 68) u123 123),Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z7415,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3524⟩,⟨⟨(R u116 Z1022 116),Z5675,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1852 116),(R (R Z6846 u68 68) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7567,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3842⟩,⟨⟨(R u32 Z1216 32),Z6052,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R Z7051 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2939 113),Z7700,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4949⟩⟩,⟨⟨⟨Z382,Z5241,Z382,Z382⟩,⟨(R u96 Z1456 96),Z6636,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z7297,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3253⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z5479,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u96 Z1606 96),(R Z6782 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z7446,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨Z1095,Z5714,Z1095,Z1095⟩,⟨Z1924,(R Z6875 u68 68),Z1924,Z1924⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7592,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3874⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6164 u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z7128,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2994,(R Z7739 u123 123),Z2994,Z2994⟩,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5006,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1338,Z6304,Z1338,Z1338⟩,⟨Z2161,Z7206,Z2161,Z2161⟩,⟨(R Z3101 u123 123),(R Z7817 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z519,Z5312,Z519,Z519⟩,⟨Z1508,(R Z6724 u68 68),Z1508,Z1508⟩,⟨Z2315,(R Z7341 u123 123),Z2315,Z2315⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5558,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6808 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),(R Z7499 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3680⟩,⟨⟨Z1140,Z5834,Z1140,Z1140⟩,⟨Z1969,(R Z6957 u123 123),Z1969,Z1969⟩,⟨Z2782,(R Z7630 u123 123),Z2782,Z2782⟩,Z4921⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5035,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1374,Z6420,Z1374,Z1374⟩,⟨Z2183,Z7228,Z2183,Z2183⟩,Z3153⟩,⟨⟨Z590,Z5357,Z590,Z590⟩,⟨(R u32 Z1532 32),(R Z6745 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z7397 u123 123),Z2342,Z2342⟩,Z3446⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5649,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u51 Z1782 51),(R Z6830 u68 68),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7534,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3763⟩,⟨⟨Z1186,Z5872,Z1186,Z1186⟩,⟨(R u119 Z2009 119),(R Z6999 u123 123),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2864 u55 55),Z7672,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4937⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5197,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1414 32),Z6560,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z7258,Z2226,Z2226⟩,Z3205⟩,⟨⟨(R u78 Z654 78),Z5397,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u32 Z1578 32),(R Z6766 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7421 u123 123),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3530⟩,⟨⟨(R Z1036 u68 68),Z5692,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1871,(R Z6851 u68 68),Z1871,Z1871⟩,⟨(R u116 Z2673 116),Z7573,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3859⟩,⟨⟨(R u96 Z1232 96),Z6072,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z7085,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z7705,Z2959,Z2959⟩,Z4956⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),Z5262,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1471,Z6680,Z1471,Z1471⟩,⟨(R u112 Z2273 112),Z7310,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z738,Z5495,Z738,Z738⟩,⟨(R u32 Z1627 32),(R Z6786 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z7454,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨Z1104,Z5745,Z1104,Z1104⟩,⟨Z1932,(R (R Z6883 u68 68) u123 123),Z1932,Z1932⟩,⟨(R u113 Z2725 113),Z7597,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6196,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7143 u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2998,(R Z7761 u123 123),Z2998,Z2998⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5016,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1343,Z6356,Z1343,Z1343⟩,⟨Z2166,(R Z7213 u123 123),Z2166,Z2166⟩,⟨Z3115,(R Z7852 u123 123),Z3115,Z3115⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5330,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1512,(R Z6730 u68 68),Z1512,Z1512⟩,⟨Z2329,Z7353,Z2329,Z2329⟩,Z3384⟩,⟨⟨(R u2 Z900 2),Z5588,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u2 Z1725 2),(R Z6815 u68 68),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2474 112),Z7505,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3701⟩,⟨⟨Z1147,Z5842,Z1147,Z1147⟩,⟨Z1974,Z6962,Z1974,Z1974⟩,⟨Z2786,Z7634,Z2786,Z2786⟩,Z4925⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5042,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1380,Z6452,Z1380,Z1380⟩,⟨Z2187,(R Z7236 u123 123),Z2187,Z2187⟩,Z3157⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5363,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z6750 u68 68),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨Z2346,Z7403,Z2346,Z2346⟩,Z3465⟩,⟨⟨(R u67 Z979 67),Z5661,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1809 67),(R Z6836 u68 68),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7539,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3823⟩,⟨⟨(R u119 Z1190 119),(R Z5964 u68 68),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2017 119),(R Z7007 u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2870 119),Z7688,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4941⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5201,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1432 32),(R Z6593 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2238 u123 123),Z7264,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3210⟩,⟨⟨(R u78 Z703 78),Z5416,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1582 32),(R Z6770 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z7425,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3553⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5697,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6858 u68 68),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7578,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3863⟩,⟨⟨(R u96 Z1241 96),Z6100,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7717,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4967⟩⟩,⟨⟨⟨Z459,Z5270,Z459,Z459⟩,⟨Z1484,Z6708,Z1484,Z1484⟩,⟨(R u112 Z2280 112),(R Z7318 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z747,Z5504,Z747,Z747⟩,⟨(R u32 Z1633 32),(R Z6793 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),Z7460,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨Z1121,Z5776,Z1121,Z1121⟩,⟨Z1950,Z6904,Z1950,Z1950⟩,⟨Z2749,(R Z7603 u123 123),Z2749,Z2749⟩,Z4778⟩,⟨⟨Z1307,Z6236,Z1307,Z1307⟩,⟨Z2121,(R Z7170 u123 123),Z2121,Z2121⟩,⟨(R u51 Z3007 51),Z7773,(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4996,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1327,Z6264,Z1327,Z1327⟩,⟨Z2136,(R Z7186 u123 123),Z2136,Z2136⟩,⟨Z3018,Z7781,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z497 78),Z5283,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1499,(R Z6716 u68 68),Z1499,Z1499⟩,⟨Z2295,Z7323,Z2295,Z2295⟩,Z3320⟩,⟨⟨Z765,Z5511,Z765,Z765⟩,⟨(R u96 Z1645 96),(R Z6798 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z7490,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3665⟩,⟨⟨Z1128,Z5806,Z1128,Z1128⟩,⟨Z1957,Z6923,Z1957,Z1957⟩,⟨(R (R Z2757 u50 50) u53 53),Z7611,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4869⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5021,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1355,Z6372,Z1355,Z1355⟩,⟨Z2172,Z7218,Z2172,Z2172⟩,Z3132⟩,⟨⟨(R u67 Z547 67),Z5344,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1517,(R Z6736 u68 68),Z1517,Z1517⟩,⟨Z2335,Z7362,Z2335,Z2335⟩,Z3424⟩,⟨⟨Z927,Z5610,Z927,Z927⟩,⟨Z1752,(R Z6820 u68 68),Z1752,Z1752⟩,⟨(R u112 Z2481 112),(R Z7520 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨Z1162,Z5859,Z1162,Z1162⟩,⟨Z1990,(R Z6969 u123 123),Z1990,Z1990⟩,⟨(R u119 Z2833 119),Z7653,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4930⟩⟩,⟨⟨⟨Z320,Z5053,Z320,Z320⟩,⟨Z1407,(R Z6488 u123 123),Z1407,Z1407⟩,⟨Z2203,Z7248,Z2203,Z2203⟩,Z3177⟩,⟨⟨Z634,Z5375,Z634,Z634⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z6756 u68 68),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u48 Z2351 48),Z7412,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3519⟩,⟨⟨Z1016,Z5669,Z1016,Z1016⟩,⟨Z1846,(R Z6841 u68 68),Z1846,Z1846⟩,⟨(R u113 Z2557 113),(R Z7550 u123 123),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨(R u32 Z1209 32),(R Z6020 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2023 119),Z7040,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2928 113),Z7696,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4946⟩⟩,⟨⟨⟨Z374,Z5216,Z374,Z374⟩,⟨(R u96 Z1450 96),Z6620,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z7292 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u78 Z715 78),Z5448,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u96 Z1603 96),(R (R Z6777 u68 68) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R Z7442 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3561⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5710,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6866 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),Z7588,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3870⟩,⟨⟨Z1254,Z6136,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z7109,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2990,Z7734,Z2990,Z2990⟩,Z4972⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5001,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1333,(R Z6288 u123 123),Z1333,Z1333⟩,⟨Z2156,Z7202,Z2156,Z2156⟩,⟨(R Z3077 u52 52),(R Z7801 u123 123),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5302,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1505,(R Z6721 u68 68),Z1505,Z1505⟩,⟨Z2312,Z7331,Z2312,Z2312⟩,Z3328⟩,⟨⟨(R Z773 u80 80),Z5545,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1651 96),(R Z6805 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z7494,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3672⟩,⟨⟨Z1137,Z5814,Z1137,Z1137⟩,⟨Z1963,Z6950,Z1963,Z1963⟩,⟨Z2778,Z7617,Z2778,Z2778⟩,Z4900⟩⟩,⟨⟨⟨Z159,Z5031,Z159,Z159⟩,⟨Z1359,Z6400,Z1359,Z1359⟩,⟨Z2179,Z7224,Z2179,Z2179⟩,Z3147⟩,⟨⟨Z567,Z5353,Z567,Z567⟩,⟨(R u32 Z1521 32),(R Z6740 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z7369,Z2339,Z2339⟩,Z3437⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5624,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6826 u68 68),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),Z7530,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3760⟩,⟨⟨(R u119 Z1178 119),Z5867,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2004,Z6983,Z2004,Z2004⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7665 u123 123),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4934⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5194,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R Z1411 u123 123),Z6536,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2209,(R Z7255 u123 123),Z2209,Z2209⟩,Z3184⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5389,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6763 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z7416,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3525⟩,⟨⟨(R u116 Z1024 116),Z5678,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1856 116),(R Z6847 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7568,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3848⟩,⟨⟨(R u32 Z1218 32),Z6056,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z7069,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u123 123),Z7702,(R Z2942 u123 123),(R Z2942 u123 123)⟩,Z4950⟩⟩,⟨⟨⟨Z383,Z5247,Z383,Z383⟩,⟨(R u96 Z1457 96),Z6644,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z7298,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u119 Z3257 119)⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z5480,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1607 96),(R Z6783 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R Z7451 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨Z1099,Z5724,Z1099,Z1099⟩,⟨Z1927,(R (R Z6876 u68 68) u123 123),Z1927,Z1927⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7594,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3875⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6180,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z7130,Z2083,Z2083⟩,⟨Z2995,Z7740,Z2995,Z2995⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5013,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1339,Z6320,Z1339,Z1339⟩,⟨Z2162,Z7207,Z2162,Z2162⟩,⟨Z3105,(R Z7832 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z522,Z5317,Z522,Z522⟩,⟨Z1509,(R Z6726 u68 68),Z1509,Z1509⟩,⟨Z2326,Z7343,Z2326,Z2326⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5579,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6809 u68 68),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u48 Z2471 48),Z7502,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3684⟩,⟨⟨Z1142,Z5836,Z1142,Z1142⟩,⟨Z1971,Z6959,Z1971,Z1971⟩,⟨Z2783,Z7631,Z2783,Z2783⟩,Z4922⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5036,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1375,Z6432,Z1375,Z1375⟩,⟨Z2184,Z7229,Z2184,Z2184⟩,Z3154⟩,⟨⟨Z591,Z5358,Z591,Z591⟩,⟨(R u32 Z1534 32),(R (R Z6746 u68 68) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,Z7398,Z2343,Z2343⟩,Z3447⟩,⟨⟨Z967,Z5651,Z967,Z967⟩,⟨Z1796,(R Z6831 u68 68),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7536,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3764⟩,⟨⟨(R u119 Z1187 119),Z5934,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2013 119),Z7001,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7681,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4938⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5198,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1420 32),Z6576,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z7260,Z2228,Z2228⟩,Z3206⟩,⟨⟨Z660,Z5403,Z660,Z660⟩,⟨(R u32 Z1579 32),(R Z6767 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z7422,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3531⟩,⟨⟨Z1042,Z5693,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6853 u68 68),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z7575,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3860⟩,⟨⟨(R u96 Z1235 96),Z6084,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z7086,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z7710 u123 123),Z2962,Z2962⟩,Z4958⟩⟩,⟨⟨⟨(R Z403 u80 80),Z5266,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1477,(R Z6684 u123 123),Z1477,Z1477⟩,⟨(R u112 Z2274 112),Z7311,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z741,Z5496,Z741,Z741⟩,⟨(R u32 Z1628 32),(R Z6790 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z7456,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨Z1105,Z5749,Z1105,Z1105⟩,⟨Z1934,Z6887,Z1934,Z1934⟩,⟨(R u113 Z2726 113),Z7598,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6216,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7144,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),(R Z7766 u123 123),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5017,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1347,Z6364,Z1347,Z1347⟩,⟨Z2167,Z7214,Z2167,Z2167⟩,Z3121⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5332,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1513,(R Z6731 u68 68),Z1513,Z1513⟩,⟨Z2330,Z7355,Z2330,Z2330⟩,Z3385⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5589,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u2 Z1730 2),(R (R Z6816 u68 68) u123 123),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2475 112),(R Z7510 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨Z1148,Z5846,Z1148,Z1148⟩,⟨Z1975,Z6963,Z1975,Z1975⟩,⟨(R u119 Z2815 119),Z7643,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z4926⟩⟩,⟨⟨⟨Z300,Z5044,Z300,Z300⟩,⟨Z1388,Z6460,Z1388,Z1388⟩,⟨Z2188,Z7237,Z2188,Z2188⟩,Z3163⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5365,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u96 Z1549 96),(R Z6751 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z7404,Z2347,Z2347⟩,Z3488⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5662,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6837 u68 68) u123 123),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2553 113),Z7541,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3826⟩,⟨⟨(R u119 Z1192 119),(R Z5980 u68 68),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2018,Z7008,Z2018,Z2018⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7690,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4942⟩⟩,⟨⟨⟨Z353,Z5202,Z353,Z353⟩,⟨(R u96 Z1440 96),(R Z6595 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2239 u123 123),(R Z7270 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3211⟩,⟨⟨(R u78 Z704 78),Z5417,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1599 96),(R Z6771 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7427,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3555⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5700,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1899,(R Z6860 u68 68),Z1899,Z1899⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7579,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3865⟩,⟨⟨(R u96 Z1242 96),Z6104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z7099,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7725 u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4968⟩⟩,⟨⟨⟨(R u2 Z473 2),Z5271,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1485,(R Z6712 u123 123),Z1485,Z1485⟩,⟨(R u112 Z2281 112),Z7319,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z748,Z5505,Z748,Z748⟩,⟨(R u32 Z1635 32),(R Z6794 u68 68),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2433 112),(R Z7466 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨Z1122,Z5785,Z1122,Z1122⟩,⟨Z1951,Z6907,Z1951,Z1951⟩,⟨Z2750,Z7604,Z2750,Z2750⟩,Z4807⟩,⟨⟨Z1311,Z6237,Z1311,Z1311⟩,⟨(R (R Z2131 u73 73) u97 97),Z7174,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u51 Z3008 51),(R Z7774 u123 123),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4997,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1328,Z6268,Z1328,Z1328⟩,⟨Z2144,Z7188,Z2144,Z2144⟩,⟨(R u51 Z3019 51),(R Z7789 u123 123),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u78 Z498 78),Z5284,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1502,(R Z6717 u68 68),Z1502,Z1502⟩,⟨Z2306,Z7324,Z2306,Z2306⟩,Z3322⟩,⟨⟨Z766,Z5542,Z766,Z766⟩,⟨(R u96 Z1647 96),(R Z6799 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,Z7491,Z2453,Z2453⟩,Z3666⟩,⟨⟨Z1131,Z5810,Z1131,Z1131⟩,⟨Z1959,Z6933,Z1959,Z1959⟩,⟨(R (R Z2759 u50 50) u53 53),Z7613,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4874⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5028,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1356,Z6384,Z1356,Z1356⟩,⟨Z2176,Z7219,Z2176,Z2176⟩,Z3138⟩,⟨⟨Z548,Z5345,Z548,Z548⟩,⟨Z1518,(R Z6737 u68 68),Z1518,Z1518⟩,⟨Z2336,Z7363,Z2336,Z2336⟩,Z3425⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5611,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),(R Z6821 u68 68),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2482 112),Z7522,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3756⟩,⟨⟨(R Z1170 u55 55),Z5861,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1992,Z6970,Z1992,Z1992⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7657,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z4931⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5055,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1408 u123 123),Z6516,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2204,Z7249,Z2204,Z2204⟩,Z3180⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z5376,(R (R (R Z639 u5 5) u9 9) u14 14),(R (R (R Z639 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1560 96),(R Z6757 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z7413,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3521⟩,⟨⟨Z1017,Z5671,Z1017,Z1017⟩,⟨(R u116 Z1847 116),(R Z6843 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2558 113),Z7551,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩,⟨⟨(R u32 Z1210 32),Z6036,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z7043,Z2025,Z2025⟩,⟨(R u113 Z2936 113),Z7697,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4947⟩⟩,⟨⟨⟨Z377,Z5225,Z377,Z377⟩,⟨(R u96 Z1451 96),(R Z6624 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z7294,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z5453,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1604 96),(R Z6779 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z7443,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5711,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6867 u68 68) u123 123),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),Z7589,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3871⟩,⟨⟨Z1255,Z6152,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z7118,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,Z7736,Z2991,Z2991⟩,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5002,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1335,Z6292,Z1335,Z1335⟩,⟨Z2158,Z7204,Z2158,Z2158⟩,⟨(R Z3078 u52 52),(R Z7810 u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z512,Z5309,Z512,Z512⟩,⟨Z1506,(R Z6722 u68 68),Z1506,Z1506⟩,⟨Z2313,Z7333,Z2313,Z2313⟩,Z3331⟩,⟨⟨(R Z774 u80 80),Z5546,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1652 96),(R Z6806 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7496,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3675⟩,⟨⟨Z1138,Z5815,Z1138,Z1138⟩,⟨Z1967,Z6952,Z1967,Z1967⟩,⟨Z2780,Z7624,Z2780,Z2780⟩,Z4902⟩⟩,⟨⟨⟨Z247,Z5033,Z247,Z247⟩,⟨Z1360,Z6404,Z1360,Z1360⟩,⟨Z2180,(R Z7225 u123 123),Z2180,Z2180⟩,Z3150⟩,⟨⟨Z574,Z5355,Z574,Z574⟩,⟨(R u32 Z1523 32),(R Z6741 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z7370,Z2340,Z2340⟩,Z3443⟩,⟨⟨Z936,Z5637,Z936,Z936⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6827 u68 68) u123 123),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2508 113),Z7531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩,⟨⟨(R u119 Z1181 119),Z5870,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2006 119),(R Z6990 u123 123),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7666,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4935⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5195,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1412 u123 123),Z6540,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2217,Z7256,Z2217,Z2217⟩,Z3193⟩,⟨⟨(R u78 Z647 78),Z5390,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u32 Z1576 32),(R Z6764 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z7418,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3527⟩,⟨⟨(R u116 Z1028 116),Z5679,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1858 116),(R Z6848 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2666 116),Z7569,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3854⟩,⟨⟨(R u32 Z1221 32),Z6064,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z7072,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z7703 u123 123),Z2946,Z2946⟩,Z4951⟩⟩,⟨⟨⟨Z395,Z5257,Z395,Z395⟩,⟨(R u96 Z1458 96),(R Z6648 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z7307,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3260 u123 123)⟩,⟨⟨Z724,Z5488,Z724,Z724⟩,⟨(R u96 Z1608 96),(R Z6784 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z7452,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨Z1101,Z5737,Z1101,Z1101⟩,⟨Z1930,(R (R Z6881 u68 68) u123 123),Z1930,Z1930⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7595 u123 123),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3876⟩,⟨⟨Z1281,Z6184,Z1281,Z1281⟩,⟨Z2084,(R Z7135 u123 123),Z2084,Z2084⟩,⟨Z2996,(R Z7746 u123 123),Z2996,Z2996⟩,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5014,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1341,Z6340,Z1341,Z1341⟩,⟨Z2164,Z7208,Z2164,Z2164⟩,⟨Z3108,(R Z7846 u123 123),Z3108,Z3108⟩⟩,⟨⟨Z531,Z5319,Z531,Z531⟩,⟨Z1510,(R Z6728 u68 68),Z1510,Z1510⟩,⟨Z2327,Z7344,Z2327,Z2327⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5582,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,(R Z6810 u68 68),Z1712,Z1712⟩,⟨(R u112 Z2472 112),Z7503,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3697⟩,⟨⟨Z1143,Z5837,Z1143,Z1143⟩,⟨Z1972,Z6960,Z1972,Z1972⟩,⟨Z2784,(R Z7632 u123 123),Z2784,Z2784⟩,Z4923⟩⟩,⟨⟨⟨Z289,Z5040,Z289,Z289⟩,⟨Z1376,Z6440,Z1376,Z1376⟩,⟨Z2185,Z7230,Z2185,Z2185⟩,Z3155⟩,⟨⟨Z595,Z5360,Z595,Z595⟩,⟨(R u96 Z1546 96),(R Z6748 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z7401,Z2344,Z2344⟩,Z3449⟩,⟨⟨(R u67 Z968 67),Z5653,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u67 Z1798 67),(R Z6832 u68 68),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7537 u123 123),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3810⟩,⟨⟨Z1188,(R Z5946 u123 123),Z1188,Z1188⟩,⟨Z2014,Z7002,Z2014,Z2014⟩,⟨(R Z2866 u52 52),Z7686,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4939⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5199,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1426 32),Z6584,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u123 123),Z7262,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3207⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5405,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R Z6768 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z7423,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3533⟩,⟨⟨Z1044,Z5694,Z1044,Z1044⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6854 u68 68) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7576 u123 123),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3861⟩,⟨⟨(R u96 Z1236 96),Z6092,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z7093 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z7711,Z2965,Z2965⟩,Z4960⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z5268,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1479,Z6688,Z1479,Z1479⟩,⟨(R u112 Z2275 112),Z7312,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z742,Z5497,Z742,Z742⟩,⟨(R u32 Z1629 32),(R (R Z6791 u68 68) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z7458,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨Z1114,Z5751,Z1114,Z1114⟩,⟨Z1943,Z6888,Z1943,Z1943⟩,⟨Z2734,Z7600,Z2734,Z2734⟩,Z3884⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6224,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2110,Z7145,Z2110,Z2110⟩,⟨Z3005,(R Z7768 u123 123),Z3005,Z3005⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5018,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1348,Z6365,Z1348,Z1348⟩,⟨Z2168,Z7215,Z2168,Z2168⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5334,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1514,(R Z6732 u68 68),Z1514,Z1514⟩,⟨Z2332,Z7359,Z2332,Z2332⟩,Z3393⟩,⟨⟨Z920,Z5594,Z920,Z920⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6817 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7511,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3704⟩,⟨⟨Z1149,Z5849,Z1149,Z1149⟩,⟨Z1976,Z6964,Z1976,Z1976⟩,⟨(R u119 Z2816 119),(R Z7650 u123 123),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z4927⟩⟩,⟨⟨⟨Z308,Z5045,Z308,Z308⟩,⟨Z1389,Z6464,Z1389,Z1389⟩,⟨Z2189,Z7238,Z2189,Z2189⟩,Z3166⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5366,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u96 Z1556 96),(R Z6753 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z7409 u123 123),Z2348,Z2348⟩,Z3500⟩,⟨⟨Z989,Z5665,Z989,Z989⟩,⟨Z1818,(R Z6838 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z7543,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3827⟩,⟨⟨(R u119 Z1193 119),(R Z5996 u68 68),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2019 119),(R Z7014 u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7692,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4943⟩⟩,⟨⟨⟨Z354,Z5203,Z354,Z354⟩,⟨(R u96 Z1444 96),(R Z6596 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u123 123),Z7271,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3224⟩,⟨⟨(R u78 Z705 78),Z5427,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 Z1600 96),(R Z6772 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7433,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3557⟩,⟨⟨Z1070,Z5704,Z1070,Z1070⟩,⟨Z1900,(R (R Z6861 u68 68) u123 123),Z1900,Z1900⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7583,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3866⟩,⟨⟨(R u96 Z1244 96),Z6108,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z7100,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,Z7726,Z2973,Z2973⟩,Z4969⟩⟩,⟨⟨⟨(R u2 Z474 2),Z5272,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1486,(R Z6713 u68 68),Z1486,Z1486⟩,⟨(R u112 Z2285 112),Z7320,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z749,Z5506,Z749,Z749⟩,⟨(R u32 Z1642 32),(R Z6795 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z7472 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨Z1124,Z5787,Z1124,Z1124⟩,⟨Z1954,Z6908,Z1954,Z1954⟩,⟨Z2754,Z7605,Z2754,Z2754⟩,Z4814⟩,⟨⟨Z1315,Z6244,Z1315,Z1315⟩,⟨(R (R Z2133 u73 73) u97 97),Z7175,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3009,Z7775,Z3009,Z3009⟩,Z4993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4999,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1329,Z6276,Z1329,Z1329⟩,⟨Z2145,Z7192,Z2145,Z2145⟩,⟨Z3052,(R Z7794 u123 123),Z3052,Z3052⟩⟩,⟨⟨Z501,Z5298,Z501,Z501⟩,⟨Z1503,(R Z6718 u68 68),Z1503,Z1503⟩,⟨Z2307,Z7325,Z2307,Z2307⟩,Z3324⟩,⟨⟨(R Z771 u80 80),Z5543,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1648 96),(R Z6801 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7492,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3668⟩,⟨⟨Z1133,Z5812,Z1133,Z1133⟩,⟨Z1960,Z6946,Z1960,Z1960⟩,⟨Z2774,Z7615,Z2774,Z2774⟩,Z4875⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5029,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1357,Z6392,Z1357,Z1357⟩,⟨Z2177,Z7220,Z2177,Z2177⟩,Z3141⟩,⟨⟨Z557,Z5346,Z557,Z557⟩,⟨Z1519,(R Z6738 u68 68),Z1519,Z1519⟩,⟨Z2337,Z7367,Z2337,Z2337⟩,Z3433⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5612,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6822 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),Z7523,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3758⟩,⟨⟨Z1175,Z5862,Z1175,Z1175⟩,⟨(R Z1998 u55 55),Z6973,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7658 u123 123),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5056,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1409 u123 123),Z6524,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2205,Z7250,Z2205,Z2205⟩,Z3181⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u14 14),Z5379,(R (R (R Z640 u5 5) u9 9) u14 14),(R (R (R Z640 u5 5) u9 9) u14 14)⟩,⟨(R u96 (R u78 Z1561 78) 96),(R Z6761 u68 68),(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,⟨(R u48 Z2360 48),Z7414,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3522⟩,⟨⟨(R u116 Z1019 116),Z5674,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1850 116),(R Z6845 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7566 u123 123),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3832⟩,⟨⟨(R u32 Z1215 32),Z6048,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z7044,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2937 113),Z7698,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4948⟩⟩,⟨⟨⟨Z379,Z5237,Z379,Z379⟩,⟨(R u96 Z1452 96),Z6628,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z7295,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5475,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 Z1605 96),(R Z6780 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z7444,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5712,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6868 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),Z7590,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3872⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6160,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z7119,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2993,Z7738,Z2993,Z2993⟩,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5004,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1336,Z6300,Z1336,Z1336⟩,⟨Z2159,Z7205,Z2159,Z2159⟩,⟨(R u116 Z3092 116),(R Z7815 u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z518,Z5311,Z518,Z518⟩,⟨Z1507,(R Z6723 u68 68),Z1507,Z1507⟩,⟨Z2314,Z7334,Z2314,Z2314⟩,Z3333⟩,⟨⟨(R Z775 u80 80),Z5548,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 Z1654 96),(R Z6807 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z7498,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3677⟩,⟨⟨Z1139,Z5816,Z1139,Z1139⟩,⟨Z1968,Z6956,Z1968,Z1968⟩,⟨Z2781,(R Z7625 u123 123),Z2781,Z2781⟩,Z4903⟩⟩,⟨⟨⟨Z263,Z5034,Z263,Z263⟩,⟨Z1371,Z6416,Z1371,Z1371⟩,⟨Z2182,Z7226,Z2182,Z2182⟩,Z3152⟩,⟨⟨Z588,Z5356,Z588,Z588⟩,⟨(R u32 Z1530 32),(R Z6743 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,(R Z7375 u123 123),Z2341,Z2341⟩,Z3445⟩,⟨⟨(R u51 Z954 51),Z5638,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1765,(R Z6829 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z7532,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨(R u119 Z1184 119),Z5871,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2007,Z6992,Z2007,Z2007⟩,⟨Z2840,(R Z7671 u123 123),Z2840,Z2840⟩,Z4936⟩⟩,⟨⟨⟨Z336,Z5196,Z336,Z336⟩,⟨Z1413,Z6552,Z1413,Z1413⟩,⟨Z2219,Z7257,Z2219,Z2219⟩,Z3201⟩,⟨⟨(R u78 Z648 78),Z5394,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u32 Z1577 32),(R Z6765 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7420,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3528⟩,⟨⟨(R u116 Z1030 116),Z5687,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1866 u68 68),(R Z6849 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2670 116),Z7571,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3858⟩,⟨⟨(R u96 Z1229 96),Z6068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z7082,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z7704,Z2958,Z2958⟩,Z4952⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),Z5258,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1466,Z6652,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z7308,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264⟩,⟨⟨Z735,Z5494,Z735,Z735⟩,⟨Z1624,(R Z6785 u68 68),Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z7453,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨Z1102,Z5741,Z1102,Z1102⟩,⟨Z1931,(R Z6882 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2724 113),Z7596,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3877⟩,⟨⟨Z1293,Z6192,Z1293,Z1293⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7142,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R Z7752 u123 123),Z2997,Z2997⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5015,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1342,(R Z6344 u123 123),Z1342,Z1342⟩,⟨Z2165,Z7212,Z2165,Z2165⟩,⟨Z3109,(R Z7848 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5328,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1511,(R (R Z6729 u68 68) u123 123),Z1511,Z1511⟩,⟨Z2328,Z7346,Z2328,Z2328⟩,Z3341⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨Z1723,(R Z6811 u68 68),Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z7504,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3699⟩,⟨⟨Z1145,Z5841,Z1145,Z1145⟩,⟨Z1973,Z6961,Z1973,Z1973⟩,⟨Z2785,Z7633,Z2785,Z2785⟩,Z4924⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5041,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1379,(R Z6444 u123 123),Z1379,Z1379⟩,⟨Z2186,Z7231,Z2186,Z2186⟩,Z3156⟩,⟨⟨Z607,Z5362,Z607,Z607⟩,⟨(R u96 Z1547 96),(R Z6749 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z7402,Z2345,Z2345⟩,Z3460⟩,⟨⟨(R u67 Z970 67),Z5658,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1800 67),(R Z6834 u68 68),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7538,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3813⟩,⟨⟨(R u119 Z1189 119),(R Z5960 u68 68),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2015 119),Z7006,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7687 u123 123),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z4940⟩⟩,⟨⟨⟨Z346,Z5200,Z346,Z346⟩,⟨(R u32 Z1431 32),Z6592,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R Z7263 u123 123),Z2237,Z2237⟩,Z3208⟩,⟨⟨(R u78 Z702 78),Z5414,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1581 32),(R Z6769 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7424,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3536⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5696,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6855 u68 68),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7577,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3862⟩,⟨⟨(R u96 Z1238 96),(R Z6096 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7097,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7716 u123 123),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4966⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z5269,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1483,(R Z6704 u123 123),Z1483,Z1483⟩,⟨(R u112 Z2279 112),Z7313,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z746,Z5498,Z746,Z746⟩,⟨(R u32 Z1632 32),(R Z6792 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),(R Z7459 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨Z1116,Z5771,Z1116,Z1116⟩,⟨Z1946,Z6903,Z1946,Z1946⟩,⟨Z2748,Z7602,Z2748,Z2748⟩,Z3885⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6228 u123 123),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2115,(R Z7150 u123 123),Z2115,Z2115⟩,⟨Z3006,Z7769,Z3006,Z3006⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5019,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1350,Z6367,Z1350,Z1350⟩,⟨Z2170,Z7216,Z2170,Z2170⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z545,Z5340,Z545,Z545⟩,⟨Z1515,(R Z6734 u68 68),Z1515,Z1515⟩,⟨Z2333,(R Z7360 u123 123),Z2333,Z2333⟩,Z3394⟩,⟨⟨Z922,Z5596,Z922,Z922⟩,⟨Z1749,(R Z6818 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z7512,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3706⟩,⟨⟨Z1151,Z5851,Z1151,Z1151⟩,⟨Z1977,Z6966,Z1977,Z1977⟩,⟨(R u119 Z2817 119),Z7651,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4928⟩⟩,⟨⟨⟨Z309,Z5046,Z309,Z309⟩,⟨Z1397,Z6476,Z1397,Z1397⟩,⟨Z2191,Z7239,Z2191,Z2191⟩,Z3167⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5367,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u96 (R u78 Z1557 78) 96),(R Z6754 u68 68),(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,⟨(R u48 Z2349 48),Z7410,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3510⟩,⟨⟨Z992,Z5666,Z992,Z992⟩,⟨(R Z1844 u52 52),(R Z6839 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2555 113),(R Z7544 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3828⟩,⟨⟨(R u119 Z1194 119),(R Z6000 u68 68),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2020 119),(R Z7020 u123 123),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2924 113),Z7694,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4944⟩⟩,⟨⟨⟨Z359,Z5205,Z359,Z359⟩,⟨(R u96 Z1445 96),Z6600,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u123 123),(R Z7276 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3234⟩,⟨⟨(R u78 Z706 78),Z5429,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u96 Z1601 96),(R Z6774 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z7434,Z2401,Z2401⟩,Z3559⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5706,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),(R Z6862 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2680 116),Z7585,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3868⟩,⟨⟨(R u96 Z1245 96),Z6120,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z7105 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2976,(R Z7732 u123 123),Z2976,Z2976⟩,Z4970⟩⟩,⟨⟨⟨Z475,Z5274,Z475,Z475⟩,⟨Z1497,(R Z6714 u68 68),Z1497,Z1497⟩,⟨(R u112 Z2286 112),Z7321,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z761,Z5507,Z761,Z761⟩,⟨(R u96 Z1643 96),(R Z6796 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z7488 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3661⟩,⟨⟨Z1126,Z5801,Z1126,Z1126⟩,⟨Z1955,(R Z6915 u123 123),Z1955,Z1955⟩,⟨(R (R Z2755 u50 50) u53 53),Z7607,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4843⟩,⟨⟨Z1316,Z6248,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),Z7178,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u51 Z3016 51),Z7779,(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27362 ok27362)
