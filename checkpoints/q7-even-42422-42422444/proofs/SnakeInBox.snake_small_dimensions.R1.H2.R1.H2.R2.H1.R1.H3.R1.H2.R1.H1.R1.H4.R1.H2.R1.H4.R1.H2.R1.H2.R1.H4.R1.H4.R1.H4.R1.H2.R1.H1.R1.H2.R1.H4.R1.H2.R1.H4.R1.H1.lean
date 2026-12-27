import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s32495 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3309875) (lf 106505) (lf 106505)) (node (lf 6936768500368374268044) (lf 9371702679952213475356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128657491853515) (lf 1098955283550339084) (lf 128657491853515) (lf 128657491853515)) (node (lf 136354744303784) (lf 7305658327697637818380) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 7527109338470707314718) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361361107) (lf 1157562553523453978) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974481) (lf 8707628896098669903892) (lf 1974481) (lf 1974481))) (node (node (lf 102815008792731) (lf 7600959357463881646096) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 9150512894450206359592) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1157562559563251828) (lf 16711885001) (lf 16711885001)) (node (lf 68727731871803) (lf 9002758795676143108132) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447624741) (lf 9371729699350954491928) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819292335) (lf 9371927876426256826426) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 91264028819464) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 1125993373518823466) (lf 3416479) (lf 3416479)))) (node (node (node (lf 108862792450190) (lf 3490121) (lf 108862792450190) (lf 108862792450190)) (node (lf 105015105904807) (lf 9371765730346996776988) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886871693) (lf 1098966829294845966) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 7748542315054057996300) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 3342715) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 7600977379558972555294) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 765703206922960934) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 9224281845351552991252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85835946946058649289785356) (lf 6862891440528599253016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001528610987) (lf 8855274920576303972398) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 693632409685573640) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501134042) (lf 1125990074983940132) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 100067236446375) (lf 7600896311467144855576) (lf 100067236446375) (lf 100067236446375)) (node (lf 96718788214909369626001440) (lf 88520216551438) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 891810587452260360) (lf 778329) (lf 778329)) (node (lf 3162391) (lf 1125997771565334578) (lf 3162391) (lf 3162391)))) (node (node (node (lf 95118293082253) (lf 3195219) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 8043744272225569259548) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 909815645347594260) (lf 14027448519) (lf 14027448519)) (node (lf 139104127590605) (lf 801718803561332750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252047979033116695) (lf 8043465042451602014224) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12282388631) (lf 7600842277067709333544) (lf 12282388631) (lf 12282388631)) (node (lf 52232641470487) (lf 1157536166317735978) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618513076) (lf 7748542320551616135190) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044242358287) (lf 8043492068447412797464) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107771) (lf 7896107282434980642868) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 945837291111350280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 7453250308979743342630) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 163831125213227) (lf 9150512885654113337368) (lf 163831125213227) (lf 163831125213227)) (node (lf 9445588753034933305504) (lf 10805084168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1126008766681628680) (lf 2105565) (lf 2105565)) (node (lf 3375389) (lf 1062960569982206020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10671497359) (lf 3440993) (lf 10671497359) (lf 10671497359)) (node (lf 133602945179827) (lf 9150341752166807830558) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 738678859909857306) (lf 14027448525) (lf 14027448525)) (node (lf 17114685647) (lf 6272631656766815633428) (lf 17114685647) (lf 17114685647))) (node (node (lf 101715094462613) (lf 6862963493724590800912) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 9150404808059149271080) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 108862456250436) (lf 5973401673) (lf 5973401673)) (node (lf 136355683942582) (lf 7305676349792728727578) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 122606218076303) (lf 9297915701458217795608) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091037) (lf 9372026953419035902006) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 909811792090447880) (lf 14832853205) (lf 14832853205)) (node (lf 2089151) (lf 7748524314949199642662) (lf 2089151) (lf 2089151))) (node (node (lf 90673421238059478307602444) (lf 7600770212876601507868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399367) (lf 1157515273583230988) (lf 14027399367) (lf 14027399367)) (node (lf 15906676901) (lf 9224038646573628030988) (lf 15906676901) (lf 15906676901)) (lf 3195179)))) (node (node (node (node (lf 172045) (lf 3359031) (lf 172045) (lf 172045)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1157562552583929868) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 765688907030675468) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517816152213) (lf 8043618172535514284062) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055538430163) (lf 801730902282879012) (lf 133055538430163) (lf 133055538430163)) (node (lf 16443662547) (lf 7305712375291212873748) (lf 16443662547) (lf 16443662547))) (node (node (lf 102265185861787) (lf 9371864802941729341456) (lf 102265185861787) (lf 102265185861787)) (node (lf 94905178124558541550665770) (lf 9298140890235679752232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 693631310173929480) (lf 1794139) (lf 1794139)) (node (lf 13946306041455445753914) (lf 7453250307880231714852) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 98967590600869) (lf 7896017195049270280216) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325167) (lf 9371900864724097204300) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1062940778772611080) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 9224263843047671382058) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899151881) (lf 3260747) (lf 4899151881) (lf 4899151881)) (node (lf 11745452175) (lf 7822257242551085383708) (lf 11745452175) (lf 11745452175)) (node (lf 990906280989769868) (lf 738678859507204116) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1639371844329504812) (lf 7748308128972945932302) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116558702772373) (lf 3441021) (lf 116558702772373) (lf 116558702772373)) (node (lf 34638307680279) (lf 8043708244528061857822) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470319253) (lf 91270270189606) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320629) (lf 7305649325995941199894) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127663781805736230924) (lf 8043483061248158040088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 7527172397661583638574) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 78069889089544) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 9002902910864219226148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97318121824421) (lf 7822320290746845429784) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564833) (lf 137449759055994) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1098976173398310920) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 8707773027779420438578) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112160656195725) (lf 3342675) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879686313) (lf 9371927859933582409756) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 1157554856539291668) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368016167116) (lf 1125977980356034574) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429659287) (lf 6862891436130552741904) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1157559256062263338) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040562678857908) (lf 6125057707475405668378) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 9371657641756916432920) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094009373) (lf 7379535399074901999670) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 738672804676943880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 801731997700866086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1053944579064430763) (lf 9298113859841822457880) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1459212463857270853) (lf 115459526115336) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 1126015363751493640) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 1098993765584617540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 113811198713999) (lf 3539297) (lf 113811198713999) (lf 113811198713999)) (node (lf 133053122248883) (lf 8043555122140730982430) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 765700457674129434) (lf 14027432137) (lf 14027432137)) (node (lf 139654084772046) (lf 7453223277486374420500) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 972865490711134356) (lf 7527055287578597376016) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 141303082745924) (lf 5973385241) (lf 5973385241)) (node (lf 1693423836756607064) (lf 9224173762259030786074) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 8191210140627843104910) (lf 7600833261072361553944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 747687700647411720) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 7748542329347709157414) (lf 1056889) (lf 1056889))) (node (node (lf 103915460059301) (lf 8855148809891132719132) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 801717708143345676) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081637) (lf 693631312992616460) (lf 16712081637) (lf 16712081637)) (lf 3326251)))) (node (node (node (node (lf 565269) (lf 3408193) (lf 565269) (lf 565269)) (node (lf 34637770711055) (lf 7527055294175667142684) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 1157516373229092878) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925323) (lf 801717704049704972) (lf 1925323) (lf 1925323))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9371783745845017919518) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 909817295487451172) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990835) (lf 1062930883168206868) (lf 1990835) (lf 1990835))) (node (node (lf 119859250970779) (lf 9298122862643030704144) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001394393267) (lf 8043618180232095678508) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195803) (lf 801717702841434120) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140459) (lf 801730898189238308) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 516153) (lf 9371927886321861476428) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 93463052107784) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 9224317886243199926314) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 7010555477762724118670) (lf 9150422815860589019164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 1157516373631746068) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 7305649321597894688782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9150566932148176764958) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217428) (lf 1157554857747251238) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104933028053) (lf 7305676347593705472022) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386186381) (lf 6641539518842936737816) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 8043681231726390607918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356811) (lf 675621309442588680) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084829) (lf 9002920925262728740900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416524455) (lf 9150485864056349065240) (lf 12416524455) (lf 12416524455)) (node (lf 1548449) (lf 88520618311688) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 115454224400392) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 9224317890641246437426) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 6715371534432717832222) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 765700457405693974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 7748542316153569624078) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429905047) (lf 6346391609265000529936) (lf 14429905047) (lf 14429905047)) (node (lf 3825639449) (lf 8043591156435308150824) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 141299190104114) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114800343) (lf 7748371185964799000602) (lf 17114800343) (lf 17114800343))) (node (node (lf 52231030431767) (lf 6862945483724127797272) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107373) (lf 9150485880549023481910) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 891795194289242120) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 9224173768856100552742) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 9372062965723380514840) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 137449758998536) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 639588117464072204) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 9002920943954426413126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 113811198828687) (lf 3375473) (lf 113811198828687) (lf 113811198828687)) (node (lf 29140480991253) (lf 6862999530218191224862) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 891801247240732698) (lf 14027399313) (lf 14027399313)) (node (lf 139653681889454) (lf 747678906567671828) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 32437673631771) (lf 9371765723749927010320) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064487963) (lf 7600959370658021179432) (lf 33539064487963) (lf 33539064487963)) (node (lf 103972048106303450790821912) (lf 1157536168196784198) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2040053) (lf 1125984577425801242) (lf 2040053) (lf 2040053))) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 8043708259921224646714) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 891802890870751240) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 801734196724121642) (lf 2105593) (lf 2105593))) (node (node (lf 130303739125901) (lf 6641584557038233780252) (lf 130303739125901) (lf 130303739125901)) (node (lf 181425459019851) (lf 891801246301208588) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711983273) (lf 7305649320498383061004) (lf 16711983273) (lf 16711983273)) (lf 3457325)))) (node (node (node (node (lf 1630351) (lf 3522881) (lf 1630351) (lf 1630351)) (node (lf 97318524510351) (lf 7822230220953321111580) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 891801246435426318) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 1098955282677530636) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556974613) (lf 3219847) (lf 3556974613) (lf 3556974613)) (node (lf 6936804533563976614036) (lf 7896107270340352737310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1157554857613033508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 7748524305053594992660) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 9372080975723843518480) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911276715) (lf 7379508373079091216430) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072629275) (lf 945832893064773640) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578791643) (lf 909817289648930852) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 100617059377319) (lf 9150404799263056248856) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056829) (lf 9372062994310682837068) (lf 1056829) (lf 1056829)) (node (lf 17114587343) (lf 1062942977795899400) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 909824986230325298) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42333143965709) (lf 3408207) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 8043699236229295472668) (lf 7583703085) (lf 7583703085)) (node (lf 100948774286038799349235726) (lf 1157522970701611028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 7453232281387094294542) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 7527046293573482151976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716052) (lf 93469293445162) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664461525) (lf 1062931982679834646) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615939732) (lf 7526983234382605828120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548349) (lf 7379517383576880857140) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 801722100888010760) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 9224434976534976888868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 2105529) (lf 91270269943816) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 909835981346619400) (lf 2105567) (lf 2105567)) (node (lf 3195163) (lf 1062958370958917700) (lf 3195163) (lf 3195163)))) (node (node (node (lf 43433863667727) (lf 3391835) (lf 43433863667727) (lf 43433863667727)) (node (lf 168228903354419) (lf 7600815249972386922526) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 1062938032812687382) (lf 5436448785) (lf 5436448785)) (node (lf 16175161519) (lf 9002956941965119864846) (lf 16175161519) (lf 16175161519))) (node (node (lf 84626873552489231146975240) (lf 8043492064049366286352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 7600878305864728363048) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 1157536166854606898) (lf 14967038151) (lf 14967038151)) (node (lf 17114751159) (lf 7305658335394219212826) (lf 17114751159) (lf 17114751159))) (node (node (lf 87421577519247) (lf 7822176175558769311768) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058205) (lf 8043708257722201391158) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 765696601867108360) (lf 6241820701) (lf 6241820701)) (node (lf 1720445434923302974) (lf 1062940778772856870) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 59926403964941) (lf 6641539521041959993372) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661570236615) (lf 725162012774154252) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941733) (lf 666609715228344332) (lf 1941733) (lf 1941733)) (node (lf 3457321) (lf 9003074066341757288518) (lf 3457321) (lf 3457321)))) (node (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 6863008537417445982238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 185823237144659) (lf 1157554856941944858) (lf 185823237144659) (lf 185823237144659)) (node (lf 1657395039200477232) (lf 765693305077186580) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1270046982769180699) (lf 8043618164838932889616) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624193450035) (lf 9150485872852442087464) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 1099008062255956076) (lf 14564384921) (lf 14564384921)) (node (lf 16712114361) (lf 7305658340891777351716) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319069) (lf 7895990173451506008088) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 9298122885732774887482) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1098968476816801800) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 909820588183814186) (lf 3252619) (lf 3252619))) (node (node (lf 103915460010125) (lf 7600815248872875294748) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 945832896219463692) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 9224110704167666089996) (lf 16174882985) (lf 16174882985)) (lf 3162419))))) (node (node (node (node (node (lf 172041) (lf 3326259) (lf 172041) (lf 172041)) (node (lf 8707709976289488486564) (lf 6862963500321660567580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128657491869899) (lf 1157559254048997388) (lf 128657491869899) (lf 128657491869899)) (node (lf 136355549610152) (lf 7748380185467472363532) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973740181) (lf 7600896314765679738910) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970954121427) (lf 747687708901818404) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1974449) (lf 9002776801278559600660) (lf 1974449) (lf 1974449))) (node (node (lf 120407194837147) (lf 7600977371862391160848) (lf 120407194837147) (lf 120407194837147)) (node (lf 67623924949035) (lf 7896161319033439420456) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 639588113840177160) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 9224119724561060380708) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413531813) (lf 6715425574329711493144) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 9150539933640156676168) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 891803990382395400) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 7453376411968333201450) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1677860873) (lf 3162443) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 7379535384781250838556) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 1157559254183215118) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 9224281840953506480140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796951) (lf 8043699237328807100446) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530389) (lf 1157518573862993958) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407239156768820) (lf 9224317874148572020756) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 85837127537679366701088780) (lf 7379400274593406222360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001528610971) (lf 9150422825756193669166) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439131) (lf 738668406630367240) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034555501134010) (lf 7453376408669798318116) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1384489) (lf 7896044216647034552344) (lf 1384489) (lf 1384489)) (node (lf 1564861) (lf 88521021857818) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 909824986230177800) (lf 778321) (lf 778321)) (node (lf 3211543) (lf 7453376416366379712562) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 8855419025868775440412) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 1157536164841340948) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127590573) (lf 891790796243107854) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 9297843639466133225488) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 7895990182247599030312) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 1062942981353209898) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618382004) (lf 8707809041183276679190) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696870935) (lf 8855148807692109463576) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 1062930883167813640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 7748398214159633039398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 163831125229611) (lf 9298086838244058185752) (lf 163831125229611) (lf 163831125229611)) (node (lf 46734412161093) (lf 8657600520) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 1098989367538040840) (lf 1810593) (lf 1810593)) (node (lf 3391773) (lf 1098989367538040900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11745239183) (lf 3473761) (lf 11745239183) (lf 11745239183)) (node (lf 133603213615283) (lf 6862963501421172195358) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 1157515274522755098) (lf 14027448521) (lf 14027448521)) (node (lf 17114685615) (lf 6567779561946705330196) (lf 17114685615) (lf 17114685615))) (node (node (lf 119307280507029) (lf 7600833256674315042832) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622761) (lf 9371765736944066543656) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 111059332055108) (lf 8120901719) (lf 8120901719)) (node (lf 139654621479094) (lf 9224137733462011756570) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 7010483411371519295630) (lf 9371702677753190219800) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 945840589646282760) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 8707755006783841157158) (lf 2105473) (lf 2105473))) (node (node (lf 97318390292645) (lf 7822131141761518780444) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 747686058225090572) (lf 14564270279) (lf 14564270279)) (node (lf 16443547813) (lf 675616914483101708) (lf 16443547813) (lf 16443547813)) (lf 3244331)))) (node (node (node (node (lf 303117) (lf 3359035) (lf 303117) (lf 303117)) (node (lf 26941189349415) (lf 9371720694350722990108) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 725164211931660302) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 7453250294686092181516) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 8855274911780210950174) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538446547) (lf 90170758561828) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662515) (lf 891794094777991188) (lf 16443662515) (lf 16443662515))) (node (node (lf 119857371906203) (lf 8043708236831480463376) (lf 119857371906203) (lf 119857371906203)) (node (lf 94905178124558541550665754) (lf 9372062974519473537064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 738667307118723080) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702428837122097210) (lf 7748398213060121411620) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125355869667493) (lf 6863008534118911098904) (lf 125355869667493) (lf 125355869667493)) (node (lf 17114325151) (lf 9298122895628379537484) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1098969576328445960) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 9224281857446180896810) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899282953) (lf 3293515) (lf 4899282953) (lf 4899282953)) (node (lf 12819226791) (lf 7896044218846057807900) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 738671711406555156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788193594314162220) (lf 7305604285601620901902) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 116560313385109) (lf 3473789) (lf 116560313385109) (lf 116560313385109)) (node (lf 30239992635415) (lf 8043735266125826129950) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 909818394999078950) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 6272640665065582018582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86322065875085) (lf 6198817661073102192664) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260044443) (lf 7600959373956556062766) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245066955) (lf 891790796242665480) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372076526007534436538) (lf 9224263839749136498724) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168335525) (lf 7896107267041817853976) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105535) (lf 88520081375240) (lf 2105535) (lf 2105535)) (node (lf 1056861) (lf 1125997771565187080) (lf 1056861) (lf 1056861)) (node (lf 3375385) (lf 9002920932959310135346) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112161729937549) (lf 3391829) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879686289) (lf 6346436652957855711262) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 1157559254585868308) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007368016167084) (lf 8707754993589701623822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282224791) (lf 7600761199080276983824) (lf 12282224791) (lf 12282224791)) (node (lf 3825655861) (lf 7600869298665473605672) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 1125993376136511530) (lf 14564384979) (lf 14564384979)) (node (lf 17114800371) (lf 738675005847797786) (lf 17114800371) (lf 17114800371))) (node (node (lf 52231030431771) (lf 6420223625954293252120) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 747680004065902600) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 7305712385186817523750) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128654538801323) (lf 8043744270026546003992) (lf 128654538801323) (lf 128654538801323)) (node (lf 1630279) (lf 141303082745864) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 1099008059235991560) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 1126015363751493700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11745353871) (lf 3424615) (lf 11745353871) (lf 11745353871)) (node (lf 133053390684339) (lf 6862972508620426952734) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 1157518573057687578) (lf 16174948557) (lf 16174948557)) (node (lf 139654084772014) (lf 9224110708565712601108) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 972878685320454294) (lf 6862999522521609830416) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622825) (lf 7896044225443127574568) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 134151224066116) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710125068344) (lf 891797393312874522) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191210140627843072142) (lf 6641611576436974796824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 765702099425329160) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 8707809049979369701414) (lf 1056881) (lf 1056881))) (node (node (lf 95119232770189) (lf 9150296715071022415900) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486237360290627659) (lf 88520081833996) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175112393) (lf 6125057699778824273932) (lf 16175112393) (lf 16175112393)) (lf 3375405)))) (node (node (node (node (lf 565285) (lf 3440961) (lf 565285) (lf 565285)) (node (lf 11142112670088899674150) (lf 7600842270470639566876) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 100344237589254090412032012) (lf 765700456868823054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925291) (lf 891789696731480076) (lf 1925291) (lf 1925291))) (node (node (lf 1946361877) (lf 3162491) (lf 1946361877) (lf 1946361877)) (node (lf 103915996881045) (lf 7527172388865490616350) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 909817293339967524) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1098959680724041748) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 9298140877041540218896) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 8043699245025388494892) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 76970377445384) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067229371) (lf 7305712384087305895972) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3691323431) (lf 7822239225953552613400) (lf 3691323431) (lf 3691323431)) (node (lf 516145) (lf 9298239989218691383372) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 891806189405683720) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 9224434979833511772202) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 9297996768450533867548) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 765700457271476244) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 7748371179367729233934) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9298140884738121613342) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 1098969579348983846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028021) (lf 891795194289618966) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 121506572230797) (lf 6715326495137909162008) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 9150485876150976970798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 738671705165299720) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732019293) (lf 9224281854147646013476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11879653541) (lf 9298059816646293913624) (lf 11879653541) (lf 11879653541)) (node (lf 2105533) (lf 88520752545800) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 129749620391944) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 9224434984231558283314) (lf 3490073) (lf 3490073)))) (node (node (node (lf 25840603766799) (lf 3539287) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 6862945487022662680606) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157518572789252118) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007367613317292) (lf 8707773007988211138574) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419859607) (lf 6862900443329807499280) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639541) (lf 9150395800859894513704) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 891810593559330866) (lf 14967038163) (lf 14967038163)) (node (lf 17114800311) (lf 9224110711864247484442) (lf 17114800311) (lf 17114800311))) (node (node (lf 86441664234464075638292494) (lf 7379454317788934766616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685107357) (lf 9371846809433940754486) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 945838390622994440) (lf 6241869853) (lf 6241869853)) (node (lf 1720445434923532350) (lf 891803990382641190) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 59926672416811) (lf 6198817663272125448220) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181639) (lf 725160913262510092) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 8707809067571555745862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 927837191354318991) (lf 3408241) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987412517) (lf 7379508364282998194206) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 909815645750247450) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 7305658332095684329492) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 7527109330774125920272) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064422427) (lf 7822320299542938452008) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 945864784204152902) (lf 14564384981) (lf 14564384981)) (node (lf 2040025) (lf 9224263834251578359834) (lf 2040025) (lf 2040025))) (node (node (lf 270361) (lf 7527055291976643887128) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 9298086856935755857978) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 909817289648668680) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 7305712387385840779306) (lf 2105585) (lf 2105585))) (node (node (lf 97318390243469) (lf 6715371533333206204444) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 891789700690919436) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369576617) (lf 7453223273088327909388) (lf 15369576617) (lf 15369576617)) (lf 3506477)))) (node (node (node (node (lf 1368215) (lf 3547567) (lf 1368215) (lf 1368215)) (node (lf 11879702699) (lf 8043591149838238384156) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 909815644944941070) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1125976880844406796) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3244411) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 8043681222930297585694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1157559255659610148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 8707754996888236507156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025421) (lf 5829873772398985314328) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 9297978763947629002798) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 1098955282677071880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578660539) (lf 945846087204765732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11745435815) (lf 9297978751853001097240) (lf 11745435815) (lf 11745435815)) (node (lf 466993) (lf 9372081008709192351820) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 1098971775351734280) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 945853783786160178) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9371864809538799108124) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 88520618704916) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 9002758783581515202574) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252030385236410391) (lf 3539327) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015642841239) (lf 7600833269868454576168) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 93467145961514) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1098960780235669526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414157133615939724) (lf 7600770210677578252312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 9371765743541136310324) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 81368424022024) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 6567806593440074252326) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 32438747504683) (lf 7822347312344609701912) (lf 32438747504683) (lf 32438747504683)) (node (lf 1450145) (lf 93469293232136) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 945864778902454280) (lf 1826977) (lf 1826977)) (node (lf 3244315) (lf 1098987168514752580) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1215997190170869775) (lf 3318163) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 168229171789875) (lf 7822176178857304195102) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 1157554856673509398) (lf 7583965257) (lf 7583965257)) (node (lf 17114734799) (lf 675621312529612820) (lf 17114734799) (lf 17114734799))) (node (node (lf 84628054252200188107210772) (lf 9297870661063897497616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 7822239234749645635624) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1062947377252237362) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114521783) (lf 7748380193164053757978) (lf 17114521783) (lf 17114521783))) (node (node (lf 105014032031895) (lf 7895963151853741735960) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091061) (lf 9371900852629469298742) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 801725399422943240) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1098969576328691750) (lf 2089211) (lf 2089211))) (node (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 725164211797442572) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269)) (node (lf 3506473) (lf 9224434995226674561094) (lf 3506473) (lf 3506473)))) (node (node (node (lf 44531361898505) (lf 3506545) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 8043600158137004769310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 185823505580115) (lf 1098966830100152346) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161132188794928) (lf 7305676346494193844244) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064574955225115) (lf 8855274904083629555728) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 34638576050203) (lf 9298059825442386935848) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 1157559260491448428) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 7453232293481722200100) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 8043564126041450856472) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1125990074983677960) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 945849385739649066) (lf 3285391) (lf 3285391))) (node (node (lf 130304812884133) (lf 7895963154052764991516) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398221003) (lf 1157540562351046668) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 6272640659568023879692) (lf 16711753897) (lf 16711753897)) (lf 3195187))))) (node (node (node (node (node (lf 303113) (lf 3391797) (lf 303113) (lf 303113)) (node (lf 8707709976289488486540) (lf 7527046286976412385308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1125988426924900364) (lf 1679437) (lf 1679437)) (node (lf 1117024664285675688) (lf 8707610877302113878028) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996995749) (lf 7822257243650597011486) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 765702107411333156) (lf 119861130461395) (lf 119861130461395)) (node (lf 2007283) (lf 9224137730163476873236) (lf 2007283) (lf 2007283))) (node (node (lf 120409073885339) (lf 8043699229632225706000) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924949019) (lf 8043744278822639026216) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 666609712007053320) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936701104218) (lf 765702101170208804) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 125905692598437) (lf 7379508360984463310872) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9298113886230101524552) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 909818389160312840) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 8707755008982864412714) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2751602697) (lf 3195211) (lf 2751602697) (lf 2751602697)) (node (lf 105015105904783) (lf 7527109337371195686940) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 1125988427059118094) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639378441600868428) (lf 9224317869750525509644) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 801732003941990438) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675405039931916340) (lf 693636810550755350) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736280084) (lf 7600761203478323494936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 9297996778346138517550) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 747675606019325960) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501002938) (lf 7748524313849688014884) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 22542605918217) (lf 8043618169236979400728) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564857) (lf 141303082745889) (lf 1564857) (lf 1564857)) (node (lf 1056863) (lf 945853783786012680) (lf 1056863) (lf 1056863)) (node (lf 3227927) (lf 9224263847445717893170) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9150566931048665137180) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 945844442366623764) (lf 13893198023) (lf 13893198023)) (node (lf 130307497500845) (lf 909805195021025294) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 5829873768000938803216) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282290327) (lf 9297942731852075089960) (lf 12282290327) (lf 12282290327)) (node (lf 12617996333166656897094) (lf 1157554858015686698) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9150688575524852891828) (lf 9002956946363166375958) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52228882915351) (lf 9150296712871999160344) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 1098959680723648520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 8707628905994274553894) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102816082665643) (lf 9371873814539030609944) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167980613) (lf 108862456250376) (lf 5167980613) (lf 5167980613)) (node (lf 1777873) (lf 1126010965704917000) (lf 1777873) (lf 1777873)) (node (lf 3440925) (lf 1126010965704917060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 102266796671155) (lf 7379472335485979164702) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 747686059164614682) (lf 16174948559) (lf 16174948559)) (node (lf 15772278959) (lf 738671707312914452) (lf 15772278959) (lf 15772278959))) (node (node (lf 119309428007061) (lf 9371720687753653223440) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 7379535391378320605224) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 115459526115396) (lf 5973401625) (lf 5973401625)) (node (lf 139654218825910) (lf 801725400631099418) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 8191075032088930599054) (lf 6420241640352802766872) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 9372080996614564446262) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1098962979258581000) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 9002902911963730853926) (lf 1056895) (lf 1056895))) (node (node (lf 97318390292621) (lf 7895918118056491204636) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761216090310) (lf 765700456734605324) (lf 118761216090310) (lf 118761216090310)) (node (lf 581671) (lf 7748308127873434304524) (lf 581671) (lf 581671)) (lf 3260715)))) (node (node (node (node (lf 565261) (lf 3350935) (lf 565261) (lf 565261)) (node (lf 25841409253391) (lf 6715398554930970476572) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 738678859104550926) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 7748398199865981878284) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845490254913678) (lf 3473785) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 134702322573461) (lf 9150422816960100646942) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 141298250580004) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 909808493555908628) (lf 2056435) (lf 2056435))) (node (node (lf 981886983952629915) (lf 8043735258429244735504) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399648939) (lf 7527055302971760164908) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626341195859) (lf 747674506507681800) (lf 67626341195859) (lf 67626341195859)) (node (lf 1702429936633724986) (lf 9002776810074652622884) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 125356406538405) (lf 7379517368183718068248) (lf 125356406538405) (lf 125356406538405)) (node (lf 9371806279240076607646) (lf 8855419052257054507084) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 1125991174495322120) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 8707809052178392956970) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 8043618171436002656284) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472298815628) (lf 1157515274120101908) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1639378441399271468) (lf 6125057700878335901710) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417877) (lf 3506557) (lf 116560313417877) (lf 116560313417877)) (node (lf 34638307581975) (lf 8043744273325080887326) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206549) (lf 1157536166049300518) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576181) (lf 747680006079299606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386186389) (lf 6346391613663047041048) (lf 103914386186389) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 7822320302841473335342) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003676356819) (lf 1098956382188716040) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 7748542328248197529636) (lf 2072701) (lf 2072701))) (node (node (lf 11342766245) (lf 8043681219631762702360) (lf 11342766245) (lf 11342766245)) (node (lf 1548473) (lf 88520215609352) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 108856349327368) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 8707809056576439468082) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112161730035853) (lf 3424597) (lf 112161730035853) (lf 112161730035853)) (node (lf 16174686381) (lf 6420223629252828135454) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 725164212468531222) (lf 14966972615) (lf 14966972615)) (node (lf 8855504637150434525356) (lf 9002902898769591320590) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429708439) (lf 8043483056850111528976) (lf 14429708439) (lf 14429708439)) (node (lf 3825655833) (lf 7822230227550390878248) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 1157562554597195818) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712098007) (lf 7305649328194964455450) (lf 16712098007) (lf 16712098007))) (node (node (lf 34636696838159) (lf 6641584554839210524696) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107741) (lf 9371783759039157452854) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 765694402843820040) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 7453286337776762372134) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128655344107691) (lf 9150548914451132366872) (lf 128655344107691) (lf 128655344107691)) (node (lf 5839118407) (lf 134151224066056) (lf 5839118407) (lf 5839118407)) (node (lf 1712289) (lf 1126029657402867720) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 1099008059235991620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13892837519) (lf 3178861) (lf 13892837519) (lf 13892837519)) (node (lf 133053390700723) (lf 7379481342685233922078) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 801729254693158938) (lf 14027432081) (lf 14027432081)) (node (lf 131957100495022) (lf 6272640663966070390804) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 972878685320454292) (lf 6863008529720864587792) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622809) (lf 8043618178033072422952) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 141303619682372) (lf 5973286937) (lf 5973286937)) (node (lf 1693423836756377656) (lf 909811792090791962) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1318945) (lf 6715398552731947221016) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 9371864826031473524794) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 801730896981164040) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 9224317884044176670758) (lf 2105599) (lf 2105599))) (node (node (lf 130303739125925) (lf 9297870667660967264284) (lf 130303739125925) (lf 130303739125925)) (node (lf 181424653697099) (lf 76974471544844) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175112361) (lf 6272631652368769122316) (lf 16175112361) (lf 16175112361)) (lf 3391789)))) (node (node (node (node (lf 1237135) (lf 3473729) (lf 1237135) (lf 1237135)) (node (lf 11142112670088899674126) (lf 8043564128240474112028) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939109294114947084) (lf 1157518572252381198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 909804095509397516) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460773) (lf 7600959365160463040542) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 945846092506480676) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 1125981278890917908) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944730714125) (lf 9371927853336512643088) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393259) (lf 9298077842039919706156) (lf 138001394393259) (lf 138001394393259)) (node (lf 50033349713947) (lf 891789696731021320) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067163867) (lf 7453286336677250744356) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3691372583) (lf 7896026202248525037592) (lf 3691372583) (lf 3691372583)) (node (lf 499769) (lf 9372026965513663807564) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 909820588183601160) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 9224471008630530801706) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1946296333) (lf 3539277) (lf 1946296333) (lf 1946296333)) (node (lf 7583703087) (lf 9371783744745506291740) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 1157518572655034388) (lf 52232104534031) (lf 52232104534031)) (node (lf 130307900154029) (lf 9002749776382260445198) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639155) (lf 9371927861033094037534) (lf 12416639155) (lf 12416639155)) (node (lf 1098997070630109332) (lf 801734202965245994) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641205941) (lf 909809593067536406) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 103914386137229) (lf 6862900447727854010392) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224218816401005428890) (lf 9371864819434403758126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356763) (lf 747678904554258440) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732019261) (lf 8707809048879858073636) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416524453) (lf 9371846792941266337816) (lf 12416524453) (lf 12416524453)) (node (lf 1515697) (lf 88521021014024) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 134148203773960) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 909835981346619460) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43432789811215) (lf 3178841) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 801729254424723478) (lf 5436465169) (lf 5436465169)) (node (lf 17114734827) (lf 9002920913168100835342) (lf 17114734827) (lf 17114734827))) (node (node (lf 1253401) (lf 7379409277394614468624) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 9371756729744811786280) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 1157533967831318578) (lf 14430134471) (lf 14430134471)) (node (lf 16711868599) (lf 6272640667264605274138) (lf 16711868599) (lf 16711868599))) (node (node (lf 86441664369572614550798358) (lf 7527028270378879615000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091067) (lf 9298077847537477845046) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 738675003700232200) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893577273406) (lf 909818389160558630) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 24741897609229) (lf 6346391615862070296604) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430052551) (lf 666609719321985036) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 6124985642184786214924) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 9002956972751445442630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 945844442769276954) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706640) (lf 7748380189865518874644) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 50031738724379) (lf 7822257235954015617040) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 7896107275837910876200) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 1157540566243360838) (lf 14564384969) (lf 14564384969)) (node (lf 2039993) (lf 6272640672762163413028) (lf 2039993) (lf 2039993))) (node (node (lf 270353) (lf 7600842268271616311320) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 8043735281518988918842) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 945846087204503560) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8707664936990316838954) (lf 3187075) (lf 3187075))) (node (node (lf 130304007577765) (lf 6862945485923151052828) (lf 130304007577765) (lf 130304007577765)) (node (lf 129206509478091) (lf 909815644810723340) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 8707601870102859120652) (lf 16712081609) (lf 16712081609)) (lf 3522861)))) (node (node (node (node (lf 1630359) (lf 3178821) (lf 1630359) (lf 1630359)) (node (lf 11879702695) (lf 6863008536317934354460) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629963) (lf 1157536164438687758) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 9002902897670079692812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 3277179) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 9150485867354883948574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 1125990077601628196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867061) (lf 9002902902068126203924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237069837) (lf 6198808653873847435288) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610995) (lf 7600896323561772761134) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357961242) (lf 1125976880843948040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138005018534075) (lf 1062939679261229092) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12282306727) (lf 9371765728147973521432) (lf 12282306727) (lf 12282306727)) (node (lf 1056825) (lf 10805583880) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 1125993373518610440) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 1062947375842623538) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5167751181) (lf 3539279) (lf 5167751181) (lf 5167751181)) (node (lf 7583703081) (lf 8043708243428550230044) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 141297176838164) (lf 14027448523) (lf 14027448523)) (node (lf 139104396091565) (lf 765690006542303246) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047977422454807) (lf 6198790635077291409424) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292339) (lf 6715398561528040243240) (lf 12819292339) (lf 12819292339)) (node (lf 48934106587159) (lf 1157533967294447658) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 1125982378402545686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615890572) (lf 7822131139562495524888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124077) (lf 8043618184630142189620) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 891794094777597960) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 765703200681836582) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1342104577880981547) (lf 7896134288639582126104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105521) (lf 97867339808776) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1062958370958917640) (lf 1810649) (lf 1810649)) (node (lf 3277083) (lf 1126008766681628740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1216014783430656015) (lf 3375457) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 168229171806259) (lf 7895963155152276619294) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 1098966829831716886) (lf 5436416017) (lf 5436416017)) (node (lf 17114734767) (lf 693635711039127572) (lf 17114734767) (lf 17114734767))) (node (node (lf 84628054252200188107210760) (lf 7527028265980833103888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 7896026211044618059816) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1157559256599134258) (lf 1777753) (lf 1777753)) (node (lf 139654621708502) (lf 8707610884998695272474) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 122606218076311) (lf 8043537104443686584344) (lf 122606218076311) (lf 122606218076311)) (node (lf 12684992669) (lf 9371909859828724056118) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 84666958954504) (lf 6241755165) (lf 6241755165)) (node (lf 17114816735) (lf 1125991174495567910) (lf 17114816735) (lf 17114816735))) (node (node (lf 90671650296583557193433100) (lf 7379409283991684235292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 1157509776025010188) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 7453151215494289850380) (lf 1876133) (lf 1876133)) (node (lf 3522857) (lf 9224471024023693590598) (lf 3522857) (lf 3522857)))) (node (node (node (lf 44533509398537) (lf 3539313) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 9371765731446508404766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505596499) (lf 1157559254988521498) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974509) (lf 7453250299084138692628) (lf 1974509) (lf 1974509))) (node (node (lf 1270064576834273307) (lf 9297996761853464100880) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67624193450027) (lf 9371864816135868874792) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885013) (lf 1126029660020228204) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 7748380198661611896868) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 9150368770466037219352) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 9150566947541339553850) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 765703198936973320) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 1062942977796112426) (lf 3318163) (lf 3318163))) (node (node (lf 130303739076749) (lf 8043537106642709839900) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 1157554856002420748) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549839560) (lf 6567788564747913576460) (lf 136355549839560) (lf 136355549839560)) (lf 3227955))))) (node (node (node (node (node (lf 565257) (lf 3424565) (lf 565257) (lf 565257)) (node (lf 8707709976289488437388) (lf 8043555121041219354652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1125976881314611212) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 9002758782482003574796) (lf 1941739) (lf 1941739))) (node (node (lf 97316511015053) (lf 3408249) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996995733) (lf 7896044219945569435678) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055269994707) (lf 1157518573728776228) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846332147) (lf 801722102096216084) (lf 16846332147) (lf 16846332147))) (node (node (lf 120409073901723) (lf 9298077826646756917264) (lf 120409073901723) (lf 120409073901723)) (node (lf 67623924883483) (lf 9150548923247225389096) (lf 67623924883483) (lf 67623924883483)) (node (lf 9150562459341049888920) (lf 675616911396012040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1702429936701104186) (lf 7305676355290286866468) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 125906229502117) (lf 7600869289869380583448) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9150548940839411433544) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 945847186716147720) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 9002902914162754109482) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899086345) (lf 3244363) (lf 4899086345) (lf 4899086345)) (node (lf 12819226795) (lf 7600896313666168111132) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472298815690) (lf 725164212334313492) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441600868396) (lf 666610814739972110) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 98966516727957) (lf 3416479) (lf 98966516727957) (lf 98966516727957)) (node (lf 34638307680295) (lf 9371864810638310735902) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785941) (lf 1157522971909570598) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407238955171892) (lf 738672806824542230) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280076) (lf 7822122132363240767512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 9371783754641110941742) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 765690004797243400) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034554964132026) (lf 8707755005684329529380) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10920724719606218129416) (lf 7600959361861928157208) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1564849) (lf 134151224172660) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1062947375842476040) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 7748542335944778924082) (lf 3277079) (lf 3277079)))) (node (node (node (lf 94568470151309) (lf 3293523) (lf 94568470151309) (lf 94568470151309)) (node (lf 16174686383) (lf 9298140883638609985564) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 1157540562887917588) (lf 14966972619) (lf 14966972619)) (node (lf 139104127393965) (lf 945833992576860174) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282175639) (lf 6420169578360718196752) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 6715425583125804515368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996333166656897046) (lf 1098971778372239402) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298262528114529304756) (lf 9224317875248083648534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 34636696870927) (lf 9297870665461944008728) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107765) (lf 8043735278220454035508) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 1125981278890524680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 9224137740059081523238) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 129205167038635) (lf 7896161310237346398232) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704884293) (lf 111061479538696) (lf 5704884293) (lf 5704884293)) (node (lf 2105561) (lf 1062964968028782600) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 1062964968028782660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089973376620331187) (lf 7527046288075924013086) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 1157516374034399258) (lf 14027448465) (lf 14027448465)) (node (lf 17114456239) (lf 7305649324896429572116) (lf 17114456239) (lf 17114456239))) (node (node (lf 828750302635278484) (lf 7379481334988652527632) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 7600896320263237877800) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 129753177489476) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 7305712378589747757082) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 7379472332187444281368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 7896107285733515526202) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1125984577425457160) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 9224263840848648126502) (lf 1056893) (lf 1056893))) (node (node (lf 130304007577771) (lf 8043492070646436053020) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 1157518572118163468) (lf 1663051) (lf 1663051)) (node (lf 24025546790) (lf 6125012663782550487052) (lf 24025546790) (lf 24025546790)) (lf 3309867)))) (node (node (node (node (lf 303125) (lf 3375425) (lf 303125) (lf 303125)) (node (lf 34637770743823) (lf 6862972507520915324956) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625469003) (lf 747686058359308302) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056427) (lf 9224137725765430362124) (lf 2056427) (lf 2056427))) (node (node (lf 936845490254913676) (lf 3506553) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101716973625493) (lf 9297996769550045495326) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 891802896977936420) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990867) (lf 945837291111743508) (lf 1990867) (lf 1990867))) (node (node (lf 119859250954395) (lf 9298113855443775946768) (lf 119859250954395) (lf 119859250954395)) (node (lf 103916399648923) (lf 9371765739143089799212) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 765688905285599240) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140467) (lf 9224137738959569895460) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 125356406571173) (lf 7527091320773662916632) (lf 125356406571173) (lf 125356406571173)) (node (lf 516157) (lf 9298140910026889052236) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 801734195516096520) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 9002956957358282653738) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226767) (lf 8855274910680699322396) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 747686058761961492) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 738668408778031118) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087519273109) (lf 3539325) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11437260579666835947542) (lf 8855419026968287068190) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1098999269854716114) (lf 945847192018108454) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134706483601589) (lf 765694404588814358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572230805) (lf 6420178589958019465240) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 7896107279136445759534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 1125977980355592200) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084845) (lf 8707773020082839044132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11879653543) (lf 8855337958876459368472) (lf 11879653543) (lf 11879653543)) (node (lf 1548465) (lf 81366075211784) (lf 1548465) (lf 1548465)) (node (lf 1056849) (lf 111055641018376) (lf 1056849) (lf 1056849)) (node (lf 3424537) (lf 9002956961756329164850) (lf 3424537) (lf 3424537)))) (node (node (node (lf 918828892453732493) (lf 3359063) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653521) (lf 6641584558137745408030) (lf 11879653521) (lf 11879653521)) (node (lf 13893165199) (lf 1157516373765963798) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368015970476) (lf 9224263827654508593166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 9371648630159615164432) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639543) (lf 7896017203845363302440) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 97867339956274) (lf 14564384967) (lf 14564384967)) (node (lf 16712097975) (lf 7453223280784909303834) (lf 16712097975) (lf 16712097975))) (node (node (lf 52228882882575) (lf 6715371531134182948888) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107381) (lf 7822320307239519846454) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 82467935666184) (lf 6241869901) (lf 6241869901)) (node (lf 9445872510601273245884) (lf 8707664934791293583398) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128655344124075) (lf 9371909843336049639448) (lf 128655344124075) (lf 128655344124075)) (node (lf 1468220762757857351) (lf 141303619682312) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 1126034055449444360) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 7748542346939895201862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 8043564129339985739806) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 88521021358106) (lf 16174948553) (lf 16174948553)) (node (lf 139654084542638) (lf 6567788569145960087572) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1269787) (lf 8043600150440423374864) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 7527172394363048755240) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 137449758998596) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070710125068344) (lf 945840589646626842) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 270367) (lf 6862972505321892069400) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 7896134307331279798330) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 90164517175304) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9003074048749571244070) (lf 2105597) (lf 2105597))) (node (node (lf 103915460059277) (lf 9371657643955939688476) (lf 103915460059277) (lf 103915460059277)) (node (lf 181425459003467) (lf 141296639967244) (lf 181425459003467) (lf 181425459003467)) (node (lf 16711983305) (lf 738667309266403340) (lf 16711983305) (lf 16711983305)) (lf 3440941)))) (node (node (node (node (lf 1368207) (lf 3506497) (lf 1368207) (lf 1368207)) (node (lf 97318524510375) (lf 6862999529118679597084) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 88520216051726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 945832893065232396) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190542357) (lf 3195259) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 7822320294045380313118) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1062939680670842916) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7453376399873705295892) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025429) (lf 9298275985030361579536) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 9371864818334892130348) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 909804095508938760) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067032763) (lf 891802890871013412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1324087980348211239) (lf 8043600154838469885976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 499761) (lf 9298276018015710412876) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 945849385739436040) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 891810587452407858) (lf 3408145) (lf 3408145)))) (node (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 8043681221830785957916) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623686) (lf 801729254290505748) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104396091621) (lf 747675608032788494) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639143) (lf 7379472340983537303592) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653364884) (lf 1157522972178006058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641074869) (lf 945838390623371286) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572181645) (lf 7379409281792660979736) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 9298140893534214635566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 765693303332175880) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 9224317882944665042980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828759099802173604) (lf 7600977376260437671960) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1515681) (lf 90170758299656) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 137447141310472) (lf 1827025) (lf 1827025)) (node (lf 3162395) (lf 945864778902454340) (lf 3162395) (lf 3162395)))) (node (node (node (lf 43433863553039) (lf 3359067) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 7527028273677414498334) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 88520752922646) (lf 7583965261) (lf 7583965261)) (node (lf 16175161551) (lf 8707809036785230168078) (lf 16175161551) (lf 16175161551))) (node (node (lf 13745439023113) (lf 7526983229984559317008) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 7379517376979811090472) (lf 8120639529) (lf 8120639529)) (node (lf 14430134423) (lf 909824992068845618) (lf 14430134423) (lf 14430134423)) (node (lf 17114751191) (lf 747682205102555162) (lf 17114751191) (lf 17114751191))) (node (node (lf 86441664369572614550765582) (lf 7600815246673852039192) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 9371864823832450269238) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 747682203089190920) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 945847186716393510) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 59926403964965) (lf 6420178592157042720796) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430101703) (lf 1157506477490077708) (lf 14430101703) (lf 14430101703)) (node (lf 16242262244) (lf 6272559594774731063308) (lf 16242262244) (lf 16242262244)) (node (lf 3424553) (lf 9224317901636362715206) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 8043591150937750011934) (lf 33538661720085) (lf 33538661720085)) (node (lf 50033618231379) (lf 1157540563290570778) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188794928) (lf 9224119715764967358484) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738740763) (lf 7896044212248988041232) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 8043681228427855724584) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 1098987171535028294) (lf 16711885015) (lf 16711885015)) (node (lf 16712114393) (lf 747687702660694052) (lf 16712114393) (lf 16712114393))) (node (node (lf 1319071) (lf 7822203197156533583896) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 8043744288718243676218) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1062939679260966920) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 891806189405896746) (lf 3219847) (lf 3219847))) (node (node (lf 130304007577741) (lf 7379454319987958022172) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314784459) (lf 945844441829752844) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081577) (lf 9002749775282748817420) (lf 16712081577) (lf 16712081577)) (lf 3359023)))) (node (node (node (node (lf 1630375) (lf 3260743) (lf 1630375) (lf 1630375)) (node (lf 11879702671) (lf 8043600157037493141532) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 1157554856136638478) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 9224263826554996965388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 3309947) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 1157562554194542628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 9224263830953043476500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569883) (lf 6420169582758764707864) (lf 51131384569883) (lf 51131384569883)) (node (lf 105015911211163) (lf 8043618181331607306286) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 666610811518697480) (lf 121510733439179) (lf 121510733439179)) (node (lf 138004481663163) (lf 1098968476817063972) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12282355879) (lf 7379535382582227583000) (lf 12282355879) (lf 12282355879)) (node (lf 1056817) (lf 88520082333708) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 97861098684424) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 1098976173398458418) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3162451) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 8043735265026314502172) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 891801246838079508) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 7305676343195658960910) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047979033067543) (lf 6862873421732043227152) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12282388647) (lf 7379481348182792060968) (lf 12282388647) (lf 12282388647)) (node (lf 48934106488855) (lf 909820594022334506) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513108) (lf 8707754997987748134934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 7822320306140008218676) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 909808493555515400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 7305676356389798494246) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 163830319906859) (lf 8043708241229526974488) (lf 163830319906859) (lf 163830319906859)) (node (lf 2105505) (lf 4563673096) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1098987168514752520) (lf 1810641) (lf 1810641)) (node (lf 3293467) (lf 945866977925742660) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1216014783430770703) (lf 3408225) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 102816619602099) (lf 8043537107742221467678) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1125988427595989014) (lf 7583965201) (lf 7583965201)) (node (lf 16174932143) (lf 6125057704176870785044) (lf 16174932143) (lf 16174932143))) (node (node (lf 84628054252200188107194376) (lf 6420241635954756255760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 8043600163634562908200) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1125997774183022642) (lf 5973401685) (lf 5973401685)) (node (lf 139654621708470) (lf 765696603612069914) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 105014032031887) (lf 9150341748868272947224) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091053) (lf 9298140897932261146678) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 891797393312530440) (lf 8389369885) (lf 8389369885)) (node (lf 17114816703) (lf 7453376409769309945894) (lf 17114816703) (lf 17114816703))) (node (node (lf 90673421238059478307651596) (lf 7526983236581629083676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101460473106039078920) (lf 738678858970333196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443613413) (lf 9002677717688710758412) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 9224435001823744327762) (lf 3162411) (lf 3162411)))) (node (node (node (lf 82209907356971112272592904) (lf 3178869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593222676) (lf 7379535385880762466334) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 1125988427864424474) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175177905) (lf 7748398204264028389396) (lf 16175177905) (lf 16175177905))) (node (node (lf 1270064576834289691) (lf 9371783738148436525072) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624193450011) (lf 7822347321140702724136) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 1157562559026380908) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 8707610890496253411364) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 801731996492808200) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1098971775351947306) (lf 3350935) (lf 3350935))) (node (node (lf 130304812884109) (lf 9150341751067296202780) (lf 130304812884109) (lf 130304812884109)) (node (lf 128656686547147) (lf 1098966829160628236) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549839528) (lf 747674508521160716) (lf 136355549839528) (lf 136355549839528)) (lf 3277107))))))
set_option maxRecDepth 524288 in
private def p32495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c0a0807b00ea001c00080051bbe40343ba886d0c56011c65d81eb03e2325a806c7a1017a17942628515086d377e1f484128f6f0014000800302ea01e408f8025004605043d3883d022601ec03a80070f6e017c3c6878f0eea1ddc43687b9104a03fc1f8833f201a225e023901500911ede0028001000605d403c811f004a008c0a087a7107a044c03a8007112e0cfc1a680ff0f6e1ef43ba877b10da20a46ef8047009210141f79015a02a07ac0f88f1ca0471d6c80ec60f0cd1225e0028001000605d403c811f004a008c0a087a7107a0ab415285ab00f6001c80c87d30f16202c41b88b1203a225c07f87b90f7a1ddc3bd87a3105202f42bf85e5086e0fbc2ae8417025220c443c87c6912f0004001817500f2009401187a70fa61e2c458883710160a94156901904aa044c03d807506121e9c156901f0e0a225c44e87770ef61e8c41480bd0afe179421b8049204310141f7501f8eca16143ac501d8f4e0ab4152901d01fe1edc3ba886d1e5e189a80ec7a7055a095418487a7055a0a94797862710da1dd43d08893017a1c142bf901b8eca1d623e9c7c1101e1f4a80cc7670abe0e840948811202f229c3e14f2f8ed619e45f4c3a110ee21e440a483d869207743f687f10f021e1440887c70fa71f4c17945ab823e044c0a0802300f201ec0ba80750006001c00080050b562fa41048057107a0aac05d87a10f461dd43bb886d0ff6209412e82ef05e203d41f8900d008e012480a81eb03e2073c3088f2ea02b3df40fe84211e11403680690138ece1dac313483d82260014003807510794046347848aa01f03fc3de877b10520fc25f6cbed07d94036805855f02521f0c3e387810f0a21cc4188679082618a2805c62d0c4e15742098679105e229c43950099086226e441889a97d3050408f811300ea009401187a705562fa26efc62d17db10140244be9800e001441ec047107a3dc225fc4c3097e146c2d888571166217241ec1eb1e211a8e0f580468b57044c03a81d1008d0bce15282ad0741047e08981410046009403c807b02ea000c0038001000a08343d382a1055620f42d5839905e60d141a6811f037a1f7c3f087e50eea1ddc3bd886d10fe1e3c3d187bd00be02f407f83cd0afe2fb43518be91c22301c6ef8dd3051a37da6efc28b0512377a66dc5e30bad2fa603a8003000e00145f480470092336c78e86450c6a3f3634885d699b707f47488fcd19130a34603c69104d11a8e35186a709c611dc2d884c510ba2fe6459884e97d301d4003800517d2011a5f6cbed0c4e0fa433c843710e222cc41b4be99f3a07f478845ab907a00940118141041a1e9c1508bf905de03d42d58c0117d1211e23d88470d4e1df44404be9804a008c10687a7055a0a94155807900f605d4001800117d20e8440788110f161e0441b87c30252167c2ae8c068b570094011820d0f4e0a842d58c018d2209b22d5c025004608343d382ad054a0aac03c81750006000400285ab180204a43e1878110220e843b3876b191207f466d81bf0c4e3ea63ef8f15912a21b22d5c025004608343d382ad054a044c03c807b02ea01d40018001009e10142d581290f821f0c3c58781106e20441d085a5180d16ae202820d0f4e0ab4152859f0b560e84407878b106e301e10681bf0fc21f9c3bb877d0f1e1e8c415805f017a0fbc1e684369803044c03a8007000a15742af8bed180e30040df8fe707dd301e02484211f3930067d481fd1e292fe641e80250046050410687a7055a0a9403c807b02ea000c00081bd0fc21f943bb886f0f1e1e8c3de805f017a03fc1e6857f0aa604a43e087c30f161e0441b884f102210dc1d085150b5a13125f6c1bf0fbe1dd4436862c907b00940118141041a1e9c15682a5022601e40ba8003000e00040e88349107a04a43e1878110220e845f68075008d2fce14b818e907b05040118025041a1e9c15082ab054a0ab441e80bd06920014000817500f201ec2cf85a70b56154c2ac855d0abe0e844078811102a1e2c3c08785109e1fb443b81e10bca19e4262862508f621b444a883e907b0d240028003000205d403c900704f20744106811300f601d400387a10f461e943ba87770ef221b443f87e1104a21043c8805f0bca070c18380f5107a04a43e187c50f8e1e043c18785102221343f883a103c216b43b387690ed61a8c312849f080a11ec0278be917e6301c5fc8c010d2a1bc426a86e0907b167c2d5855d07420fbc40c84370f1220f2803c805100e1e043c188110f8a0e843e9c5ab02511e9e0cb80bb0fa621bc3d34cd583221dcc3b7876d077a0eac3078cd50d2a1c8c19386690cd601bc1184fed841a070a3bfc77f0fd133d61f88fe70385335630781910ee61dc43b7876d0b8216e434687210e463fb433486dd0dbe1424177854109760a842228cd51fe2179467a4cd58bca3352802c14101fe017c801c7b9200322643c74fff8b9616e429b801d08a13ff634985d69ff7226442048279106209a3e7c7cf0fbd3fce3b9876f1fe53fe612d8ff79fde11ea7fac85b108d211643788449fe707b43254ff188fa09747f7c84710b620027f6c7710eda0ee41d586dd0dbe135c1634c4b8136312a3e7c8950f9d3fae139825a9fd321bc3ff4fe78fce3f9642d882a9fc7102c1f7481d912a20723f1c8830fc51f4644c87d09fc31dcc3b682230cd5) (ReplayFast.packedGroup 6 0x31163f087e50eee1dec3d187bd017603fc15082ef180131062d5811f0226050402880ef0162009c011802500ea000c003804703f207cc62282a101761e8c3bb87b901fe0bbc13582db051230f47388c3b1975225e27f8c428b5716ac620805701ea047c0898896986b0a240534c33986630d41e04897816201d40018007000a011c02481d1080a225c6ebc3ed17db3f9c0e045ab9882082408f81130162000c00380051bae1a5479086951eba174c2d5826117d916ae7ae8e9519de068414481ab014e16ac0564dd7988203d408f81130282008c03a8007000a011c02481d11bae377415080bb0f461ddc3f081c11e093776104826d06a23c6477b8421040609240d04dd7822601d402381d101ea047c0a080ef0162009c011802500a2000c0038005188a0a8405d87a30eee1f840e0889699770ae41e04c4584da09a464b828903060a0452a892b18763112649c6950bad311e0bd8c458a0603aa621c17b01d531062a980f5023e044c0a080b1004601ec0ba80750006001c002804703a232ec0de87e10eee1e3c3d1805f017a02ec15084bb0af210bc2848c43188214542198c450d2a1a5c7b6801f1fad3116245826d04d2311477e801f1e4931161a881f305120a047518c45188e375a621c4030baa18541348e9505123c82620cc430d2209b4620826898873bec649801f097e3c8a620c35103e60a241408ea1188631046ebc31d078132ee0018007000a225a64bc17706fa058a5f6c19d0319225e65c8f3d1f023c1473c8695051209a405680a7056216aa449c47b0f4f0fbc3d0c82710850a9607f870b0f7e084642d889e823f050408f8211054a1e8444b80250046050400380011c220aac44980bb0f4e0bbc3d1820900ae1ddc0e788250c320fc470a48978046001c00080f51c22224e155883781761e8c3bb87fb04b91f4e30b85d68f43001c1f4c0011c110a960028001000602c4089811f004a008c0a082110fa620dc1f4807902ea1a441528057055a1e8242cc6190bad1e8600080070412008c70a8619039e0bbc07f87b90eee1e8c3d042ad87e2403c41282ef0eee09b43d182a101750a96348800300021e9c15082a5055a09b417780ff0f7e1df444f870b107b0d3480c47d39bae2f943e98dec906f08440a0811f022602c40018001000a20f441b484f8c26175a41ec0b100060004002883d1bc237e460287d38d221f4a41ec025004620f241bcdd71c1e2f946f686950fa70a2413480ad014e0ad42d5c4ff01d50fa6108811f0162001c000850907d2145c28c8e090322014400085ab0fa613022d5c84f1c410fa628482110282047c0c880b100a200041f485150b5600040128023032202c441b883d864e1694600820905421e9a41bc84f1c4916ae4278e0c87d300040038e1b1c120fa410485a487d305040c880b1004600940288003000200143d382a10b560fa43e9c44500410fa626083e88b57388c6ee8df30d2a0a2413444c18c32100a1f4ce0f1c160bce30a84028423008c0a0811f0226009c03c817500ea01442d582f30412084402b83e9106e13040018001201e0fc419f882510521ddc3bd87a3113a02f405d82a50fa640643c5870511621d942c08758898309540118175107a0fc225ec4c1097a16c241ec0030002209441487770ef61e8c3de883c906f142428a8519032202c403a8005008e21642f2883690b307ac2d28f37109f1a3c3c68020906f001c7c08f771ef61a543c6c4d50915131634a851a87d3082408980ef0162000c0038005098a1bec02380490bca0fa43c681eb1e2e322c78c86910c2211142eb81cf0cda0c640b185eb15291e363c683f707e63c1473c86710d2207e41448761066609aa3d0c19501750fa602387a11eee0fa43c6cf091cfa1a440fc828904d609a415e8332898b044c00380050bca13140238049109e07ac3c683f7106e073a427cf7907ee0fcc7c0875b0ce120f607f80bb067e0c243e988399166202a3d0c1eb1e2e3c6430c87a087d30fa43dbc6110805131602384c503d61e3430c8f170f431114201478d9e6616963098327039d13167bb8f79088a131228dc60f0bad0fa62228f7885e70bcc1a68399000a0004001817500f2047c012802302821e9c41e811300f601d400383e900be1e343c787750eee21b44128bed0226402c44b43e98f6e14240a085ab023e044c03a8007000a0fa444b84330a2a146401280230f4e0a8403a8007000a011c2d2851b03d607c479384d51e69146e28d8f0703fa3e1228dc4d51ef50fa63db82f3069a0e642a980f50a12009401181410f4e0ab415085ab023e044c03d817500ea001c00283e910da1dd43d08893017a12ec2f2851b0a2a14642d2c0470b4a07ac6008837864e3c822d2cf810d2a213a28dc579086e20dc41c883b0f161e043c2885d10b222dc2d88759097a1c1c28d43e985e60d341cc87b7000a0004001817500f2047c012802302821e9c41e85a507d218b2427c48b1f2218ae3ad86e48b4b0014000800302ea01e401280230f4e20f403d80072015131620186151f010bce3db8553000a0004001817500f2047c012802302821e9c41e82ad054a044c80c87d302521e2c3e187c7106e213c3c08785102220c4179876b0b5a1694011814100ea001c002862b00be1e343c887750ef221b43d280bd0bca189c2628515112d18ae3b585ad0b4a)) (q (ReplayFast.packedGroup 6 0x1e40ba807500a2000c0038001000a12fc1d183a91612328c4958937196e3364618804699b30e8c0778e631cc20a64180893119b224d2618c0ef030624c466c8c31126933661a283a306c60cd41bc87131266251c1659018996f02a405386af09f6388414d804f0ad212bc0d686931eb9328e0778ca301ea32da584c11301ce310c2da84ff0a0605940568a55008e060c71086871e4112fe08980ef016232d466c892b126e388c02380ef097e092458481f91cc60c047304e238152029c35784fb1c42013c2b4868f095d38860c18e0f86ae0a6a66cc11302f6039c66b8046830b06f4089814101de02c4011802500f205d40288003000200140c28cd9074a0eb465a832d1872383449582e305ba029c498893304ae398a706c33f05920b9417482df149e2944705c25706ca3786803827899b306140018007000a39940c28113028202c40138023004a01d4003800519b2011a6eec60919c717642eb4cd981de014467183a3074e3362671ccb519ae029c49583570492336610185d90bae18247904cd782f6310c2e384ff0a0602b452a877d86ae09241e044bf996a1df41a884be830b044c03a8185008d33462f08426998305ec0734cb7875201440b283870b6a16442cd8c4312f6015c4df4cb582ee058a651c3a900a205941be83870b6a166c6218c2f9342015c4b7477d865a1df40b184bf926a311c53f4185837a047c0a080ef0162009c011802500a2000c0fc84bf030a0e941db832d02c630e461781ab1256295428180e89873294c1748934830b12fc0f981f9037a050407780b1004600940288003000e06146518ca701ce3a1c73c892b06020df44a84185897e047c0c24c31835a30be73783011cd92c266198301186e30e41e0478f8f920e843c38816830b06140d680030a3639da3bec17702f624d23bacc2f18620f0225fc4bf07ce07cc0fe81f90226050407780b1004e008c012807500a201243be88970eea060c6688ca68efb0e941db828f02c6029c05682e90ad2295423484268eeb01d40898049080a01440128023004e02c40778141037a07e46ee80f5067e12fc0f981fd03a201e40ba80030002225c14b8183030e1e3c65383630756325c584877507de20ac3be87e719ae06fa64bc56f0e9d2c2665180b1161221b480c82a3192e2942436c961188e2bea3bac33f000600047ba830910160fbc3c588230f821dd4094886d0abe18b2653cca302c60f0449585c71885328e0bb817b1255328665b8cb507811e3e03a81130092101407a81bd023e1e3c650830107de3d447a7882310561dd43be886d0fce18a40df86730412183c3afc75f0cd5328628d8f46992f16440b2478f8b560c046538ca5078116ae6508ca3078112fe0e881bd0282000c00384bf0f1e39e4743830101fe16ac0e0478f80a200940118027016203bc0a08113037a07e46ee81f3192e1e3c6f088971982060c668c38319c5325e03a8113009201440128023004e02c40778141037a07e46ee811f000e107c66c8c970bba32ea64bc007037a01440128023004e02c40778141022607e46ee8c9703e607f444b8297030e382c1808cd1199e3e841e0874f0c2a1d7c3914e0b9f0218542eb4cd99e920c0479e478f80a200940118027016203bc0a0811303f2377408f80071c161e3c1d283b7051e06ac0b18a4f14a2095c7cc478f80a200940118027016203bc0a0811303f2377444b8183023e382c003801f1ef207440a083011f461e3c66bc20903411e3e01181bf0fc21ddc3c787a300be0f3405e4b0996122b7c1519018998333041808cd919ae0f02660ccbf19820f02705cf4106023d326eecc971bba0e941db828f02c6029c1748a52992f0cb464b83a5112e060c671ca55188e24aa25fc1bd022601d402484bf19c5378614782df014d338e28481fd03f2050407780b1004e008c0128003000e3a546718ddf083e185461e872919b61d3a6efc00700063a32671c1f900a20cb464b83a507520dec0738c451256015c0c2893b1d1a0fd42eb44bf822603d40fc81bd023e050407780b1004e008c0128051000e12fc19a8f5d1bba06ac1d283b702c6294a25fc0750226012407a850903fa07e40de80ef0162009c0118025097e107c20d86150806338c6ee87290e560edc1dc828f0e9e166405684ab0b9d338e19683a507560dfc44b8721052e1d3a25fc55301ea074408f8141004601ec0ba80071ef2338c7aa81c10fc21ddc3d180bd0aee12fc00f8fb49bbb225c0c18951188e2b9265dc28f0356063244bc0a7112e02b2622ca6d188e24ba0dec11f022601d40de804703ca07bc0f586910006001c0028c451e423bdc0cf85a4988b09b41348319064e39ac64e8c9f1bbd06f634881bc988311f47fd87a28ef70ba444b45ab8f7a0ab643787e4837b16ac08f81130282008c0288c4518820ab407780b10046009403a8005037a0a8405d87a30eee1ee43f0882501fe0bbc1358ddd05b607441ab81bf1dea321464382b902c632ec1e041bd81de009403a826d04d20bbc64b80ff0f7a1dec3f288291bba0d3c1778003000a074465d81bd1e1e39846428c87063a377e14183c0855b015c1564ddda042013a65dc24104922932622cc410b56047c089814101de02c4011802500ea01440038005008e01240e88f051e32322c77b8c45037e015c6ee82b9033a058c52f83f314b1) (ReplayFast.packedGroup 6 0x401e1e980208fdf1dbc3b88773128e25144a1855706961a6c273861f093e0784426888b0fdd3f9e1ac82490306323279bc0050002001c001817500f601e40128023004e03bc0a0811f14ca058c49b892b123624c479b8fe720160ce41ae8361125a251c7fd9007127215c4806893d0d4239940c785e31d25403673284b90bc6063a805c17902720f042b88573049224e44a3892d068e3fea7f3c141004600140008007000605d403c8025004e03bc08f8a6502c624dc495891b1fce0d7409a8def0be6063a803c4dd0a0213ec4a2893d05a61a7c2ab84be9ff7156c31187f383c2105c3f9883390ce20ca7f3c17500f2008c0a0811f000a00040038003004a009c0778a6502c624c479b891b02f224dc49580b1078209241288243125a250c62283430ed6015c49d8fd71e8204ec2a5856d0ae215cc49e8939128e1a8431181e10e821fc443c88aa9e8305e409b8f409faf1dac1a18001000a15d42c68599128225241ba8f8501761e8c3bb87b901f206ec38181dd0eae3d343f54f8585963dd61d0901b1edb203c7a6c8b311613d0623185cf09f602aa79bc003000a1d8c3b6876f0ee225244a38945068e1a74169827f100a1e0440883a106d60dc407c80bb1e6b1ee444cc8990f453cce3b1876d0ede1dc44a48947128a0dd4787c34705a639de34e8c3082c700140008007000605d403c80250046009c0778141023e2994058805102ee058c0b28383070e0e2c2cb859b1c4633644a5805712ad388e4b88057134d383679b85151e6533662fd86e28dd30cec165825707421ba413c4cd79302015c4e24a9f92da015c4c84a9392d6015c4c34925923e015c4924a65816201440bd80e7188613742da85bd0b8e13fc281850502ca295454b8a9d13ba1da404f8a730d3e0b4c0c284bf0aaa155c5498a9f06c20f0409d8363008a29941a18c3184fe0e84374c805114e204225fc769093e212c15cc781041f221c37541858492090c5328c45068609fc40288070f021e0c40887ef0742083c0ee411f828203bc0588023004a01e40ba80510006000400281850df6047c16483a5075a32d415c892b05c60b744988933068a329c61c8331066609540dc8279100e401c3c1836d0fde24bc0ee81c512590ae61d683a505920b9417482df1c1a294c5288a4f06620ccc1a28255037209e440390070f060db43f78a4d03ba0714525411f830a047c0a080b1004e008c012807b02ea01d400180070002001425f86e912560ae40038001000a388a615c47b110703fc42187bb91061eea15cc023016212fc0a08027000a0004003800300ea05d403d8025030a1ba449b892b00f230c41b183a3074e335c73b8cd9036e30ac14f82990bf61a6415c894512660b3c79a883d127a1af44a34cd980ea05d40a080b1097e1ba466c4e77800a0004001817500f2008c012892b004e24dc1d583a306c61bec49883450bf62514169883d200e09fc4a386990d3e1d2c2b5893c99af0e9c73b8cd71e1e06da79ac4e70ab2127c425884d0f021e0c44387c50dde0e540944f0f822602a427d804908d23a8e00f83e49cef044c0534c31804612fc012892b022601d40038005186233640898e7706ae011a73bc113191a09240234e25860e3c12646cc8d19160f0266cc92b19af044c6ea4c33860a3dc2618c023004a24ac03a8003000e001466b86a3008e09240fc80a70df603bc6198333060e24d2374c6fb022602c40bd80e7188613742de85c709fe140c2828c31015a295454b8a9d074633642ac87691baa389434c849f10961e0444386e89c4b1d2c78f869b153d37560c18046830b047c0a080ef0162008c012807902ea01440018007000200140c28e25074a32d40898e7712560b8c0538dd30356375273bc3b5075a0b9417482df1c1a294c73b81891bdd39de75082011cee37aa750c18d0bc208146ff8e77838a0682731c5f9128538960028001000e000c0ba807b004a008c013811f030a02c425f8e63028233647124e6b8642073a66cc3a9022602c40738c4309ba13fc281850509f202b452a8a99152e2a742ac87691cd629941a48cd89cd7060c6f74e63828230c4712c92b1c4737bc0d68dfe9c17029c6ec4bdf84920d5c0c18be117be0f02618c1130162310c61884dd09fe140c28284f914ca2a6454b8a9d069215643b48cd982521f0c3e287810f06217c42684bd0931329e1a28e0a993f327464f83c0961305ec62185c7078106f6094827f0f8a222c4034185837a044c0a080ef0162009c011802500f201d40288003000e00040028185008e01240f58b09074a32d4653892b05c6335e0538e64996f1a342eb4ca782ea0ba47068a5314aa07142818469149a015c52c8c9787a60f92584c11300ea011c0f581ef03e2079402480ef02ea014425f8ca706c60ea41d58b09125624dc0db85f30bf606744a28933059e20f464b89469613044c02381ef03e2039c6218b090b7a13fc2818505015a295471085db0d7e1f4c3a64ca78226329c0db8c31126e17cc2fd819d033625144998c45059e0db441e89470ede325e2b78c970e9a328e34387d2986305ec66b80e6897f03bc02881771946058a0c2c1bd028203bc0588023004a01e40ba805100060004002818505920e941d68cb5065a30e419f8e0d12560b8c16e89311c1624ca0c2c185037a047c089814101de02c40138023004a))) (q (q (ReplayFast.packedGroup 6 0x16e42d9857502ea27ec4a6891d12c625744ad834502421d942a987c10f86058c3c5878112b2215c42f84bd0a3a1bec38186fd12a225841aa89ff8d621d2a4fdc05102ee05ac2c885b9196a01d43f7810e93e71d9442649f183320b1a426c98d130a18844cf47ef82ee1ddc124835107811dde0238e0a8eb305dc09f80b1004a01e403d817500a2000c00380050eee0b241d282e505d20b7c1768cb502d615d42da85910b2e167407487ef0eb20404050884d13e2188456f8add02c62b6a4f8caeb15da058c574484d95a22b340b18ace8eb300943f78759021d1fbe3b2876916151d66177811f0046009403c807b02ea000c00087590fde048450089f113e620de1b88f848fdf000c00287c30f8a1e043c18811100e0e843f78279055220da3f7cad506e22b1a3acc38f0fde28044fd89ff09c61d6445a86ed105f1e0c44447ef868a2b445698acf0aa6138c3dcc1230f4716c43e188a710bd1dde0bb80b1188616d428284f902d60e0c1c586e28e272e0c59f8b4f0ed21ba20b1c54d02c512663c7812088ef229c3f642b98a96159c2b68941127a058e2bb8476823f05d403c80250046009c0a0811f02c6014405880ef074a32d415c892b05d62514002800305c624c416e89330ed2188407c87b90eee1e8c05e84e3097630e449b891b07720eb4164849904261a6434f869d127a251c2b684fb0e961c4c38b848b095d18861b286e88933009401180270282047c0b18051016203bc1d28cb5057224ac1718931126e0d0c19d892d18720e661da83a500a20e344978057127606c4803438d838a066c11842b9876e0eb416480ef0162000c003800505ca0ba417689d314aa293c530850301d2028452d869f09ce084c1a18a4b0826295c2aa84be84271da413f81bb857220120b1c11f028203bc0138023004a01e403d81750006001c000800514ca058c48d892b126e05e43f783a3071a06ec09c856d0ae215cc49e8939128e39940c1892d06960e620ddc38d0fde0e9c1d18141004600140008007000605d403d8079004a009c077811f14ca058c48d8179126e24ac052893d093224b40dd893907320d2c10989470ae604ea1ccc6211cc5084e03a81bb000a00040038023004e000c0ba8079004a03bc0a0811f14ca058c49587ef074e0e3424c804a8377050401180050002001c001817500f601e4012802701de047c5328163123624ac3f783a7071a126449680a5127a0d8c49b80b100a20e64417893b07a6401c0c8819b188a21340dd81dd0fd61e2c3fb8212909b000c003893501f20dfc3dc89490eee1d943d180bd0b0221341fac46908a20fd479bc5f90cd520be1b1893702ea015c6228381126617e42fd8943128a0b3c7974399800a0004003800302ea01ec03c80250046009c0778141023e29940b1891b071a1fbc0bc857112560e9c24c892d014a24f41d5893701620e6419e893501f20de41bf837b0f722524622877700ae1e8c49d80bd09761604417884d8b1a25042a68476905f11a42e7849d8a021b8a24cc141126e02c40288183036e17cc00f819b1e2e311402b893b08c60f942da84f508a224fc30884c30bae1a3c78d441382f215c4022813a871b1fbc1d18141004600140008007000605d403d8079004a009c077811f14ca058c48d817912620e3409c854b0ace15b42b885731282104c49e438d800a0004003800302ea01ec03c80250046009c0778141023e29940b1893701621fbc4988ffb188a015c49d83ab0746246c0bc892b071a24b41a185f912863f5c7a0813b0ada15c449e862112710e363f783a30282008c0028001000e000c0ba807b00f2009401380ef023e29940b1891b02f23cdc49e838d0276152c2b385710ae62504209c939128e20bc3b386a120321c0439e88a911561e0c3c2884d1062127428a8412871b05040118163000a0004003800302ea01ec03c8025004e03bc08f8a651e6e24f449b80b10fde3fec62280571276118c1d5891b02f204dc02289390aaa20bc80c82ef204225241c68765054202ec3d187770f7203ec2bd8477127e13d42c985ce88ef137c23b85b10932409642f884b914e212a810c46307560d8c1c285991266173c37485010ed2251280cc363126a03e41bc837f0f7224cc4a4877705961d943d183a1017a205c26f858110cb1e1c43285b09ff70dec7fd8934905f15543f7836302c600140008007000605d403d8079004a008c01380ef0282047c53280b107320cec49a80f906fe0dec3dc8949188a1ddc02b87a3017a137c2c085b110ba217c3c58781116220bc3aa8413202b14648074f378fde0eac0a08023000a0004003800302ea01e4012802701de047c5328163123605e449b892b016201442b684fb1e6e0bbc7fd8c4500ae24ec23190070b9e06742cc838c9ff70d8c1c08389126625247f3c7650dd13cde0028001000e000c0ba8079004a008c01380ef0282047c5328163126e1fbc495893501f20de41bf87b90eee1e8c05e84bb19b11fbe0a08023000a0004003800302ea01ec03c8025004e03bc08f8a6502c6246c0bc892b1e6e0d643f781390ae215cc7f38939128e24b43f9c34b1ff51fbe0a08023000a0004003800302ea01e4012802701de047c532816312363cdc1ac8179126e24ac0588051014a24f47f3892d0fde0f041218c4500ae402c49d46218aaa18843f9500b835e) (ReplayFast.packedGroup 6 0x11a40ba892515260d1409087c50f06201c3c78255065e14f4213478f8f1e09e24cfc38906f60e044f949759276014c4ba496d90220e824a8c38906f60e041fa89f2916322c408f8007000200146f480751baa3b2a458c11f000604c405380071cb9215e05c899090170d8c0ba892515260d1409087c30f0220441d0878f85a628023bec34902421f043c588b10cce406c4da446583f2063a0eec93300a625b2098c12f023e02c40138007000200140bd80e71886141427c81dd0262119408483790dc51d661bd81088e37121424386930a89119676580b100ea1c6a098c0b1188613fc2e3817b01ce04bc08f8075000e000409880ad0efa011c2328007000200140d98dee88cb05ec0738c4309fe02b43ac8b088263310c27f85c702f6039c03a813083bb02c403a846503ba0dfc0848ecb02f6039c38dc8971baa37a20eecc4309fe171c0bd80e703ba02b43be866702f6039c62184ff015a13e4282810b02121c6c1a7866110161b8412f878e90171a443c7c1cb065d11960588c430a0613fc0bd80e700ea14741218389161211940568759869e042228ec51d00ae0154536451d952a014c59544658162077662184ff0b8e05ec0738131815a1df40238de8825f047c05880270046009403c807b02ea01440018007000200140bb8759025e0b241d28cb502d615d42c885970b361674098810103ba258c4ae89510eca0dac381846505b6253419d84bd8eaa12767b683a088cb258c3b2894f0c42253417386e283bb0ed41d2817500a20b8c16e82eb13e627440ee819b0462184c2fc866883bb05d45498a9f0c4230ba098c0b100a205dc1d2816b0b3a165c2c885b30aea0ee41d68175026224744b1895d12b61d942a98163024625643e087c30f161e0442b885f0b6212f4271851d12be1bec37e89ff12c104c6058805102ee0e940b5859d0b36164465a82c900ea0b8c16e82eb13a204c417183b5074a043c1c68776826305d466b892515262a7c1a283710f1e3782097c7590162009c011802500a204c41c18387025e254c4a5805712ae0f4c0d08020825f0774098838b070e0e0c1be83ab06c61d640bb80b1004e008c03c807b02ea014400180070002001424e859b02ca040c40589b5133e26344f989ad0eca1c0c2bd812f08ca173c26e89af13620b3c600875511621e2c407888507421bac19e86991c42259a4d7c4fd09ee26a40b189aa88cb15ec3b28465135e1d5c438c8b10f1621c433c412f826604bc6ec480b88c60f4c22886111e6d1276098838b070e0e0c3ac80270046388c24e859719b11276011875902620e1c1c1838b004e388c058880b09ea1272405c5fb06171b8c36f868f07aa136a128c18300950776098838b070e0e0c1be83ab06c61d640bb811f004e008c012807902ea000c00081dd12a624744b18951129e252c3b2833f00ae04844ab87c10f86166c231878b0f02202c40883a1059e0a8c4af830b0a021c0c37f85cf12ba15944b041dd82620e2c1c3838306fa0eac1d183630eb205dc08f80b1004e008c03c817500a2000c00081dd07ea2b4c2cd825102c92b4e1c5838707060df41b18ad287eb248c4da899f131a1d9419f81210f821f0c3c58781101620441d082cf054626c418586fb0e061bfc4d689b30d6615943a5425184a213ec03a8003000e000405483d307ea3762128c4630b9e01d4001800700020944087856101512b4e0ba8a9f1c46335c61789250eca0cfc09087c30f0220441d082cf140317ec4e0805712f90776098838b070e0e0c1be83ab0eb2009c011807902ea01440018001000a07744f9859b140127ce4f989b4940302c40bb816515a628021fac3f500912b4e27d80af08c601d400180070002043c12383d308a1091e1f982469403118c03a8003000e000450085ce959b1144308866a9403029c128c10f0ac6091e0248dd883bb05d454f8c2f124a2a4c1658ca682631d640bb80b1004e008c012807900f605d40288003000e00040028cb502d616e42c885970b3616740ee810102620d641e0825112c625744ad895712a21d94381816300ae25644a580a5048e407474a425186b20f0412882430cdd04c60ba8131129a258c4ab89510eca015c310894b129e067c3f782c6826304c43b289d10bf626d24fdc7ef13e104c60ba813104862a4c6178621153e1fbc0ce82c68fdf1a441354131878204c40968dd883bb02c4028817702d616742cb85910b7216cc2ba8759023e008c012807b02ea000c00380010fde077448e896312ba256c3b2855302c6048c4ac87c10f861e2c3c0885710be16c425e84e30a3a257c37d87030dfa1adc4a88961069e1d2a0eec0050002000c03c8023004e02c408f87590fde07740288cb502ee28040b5478f82ea335c4928a9f02420dc4151878e83bb01440bb816b0b3a166c2cb85b90aea05d41a783c10492090c7118cd7124a17ec4fd834902421f043e3878b0f0a22c43f881dd03722b3454f825f065e1a3436e4acd86e2406a4fdc96500ae25a23f7c0b100a205dc0b5859d0b2e16442ba8759023e008c012807b02ea000c003800113f627443f7894d123a257c4ae895b068a2b324e8c7650ed22742568c30304b92b362a9812109c61e8a52bc78910d11fbe0008007000601d43ac8051016232d40bb816b0b721fbc500c591021d27ee058805102ee05ac2ce85970b22)) (q (ReplayFast.packedGroup 6 0x5e405c899913261da416988b10d3e058c1e084bf132e15543c7898e8ef302c44de819910ad1c6e0588778893b090c05887910e36118c2fd8713033205e424e8995139a1da431089a306a60dec49183c0893b02e44cc88b1093a248e3b686e2893b05e41e0838906f626744c5849d132e24762b389ae91630b4c3b4833906c20e844cd88110d3a1e043d2c80504fd1c6e12181790332264416587a50bf627043b4862113420d4c1e0876f0e36270a3d2c38906f627147f389a08f2302c44c387130ef3262405c898303330e040cc47138b260f4426d868f0be619942eb457580a602c40ba80510eb225ac2ba84dd09ea140427d897912fa25dc3b482d30d3e058c25f897b0aaa24944b9457588c6014c0a7814d02ea17ec4be876905a6152c4bc80b903ba1c4c2ba876f12fe1c6e1a38e768aeb05e42ba85ce8e27159c2b6897b02c625da2bac2d30ed216342cc897b130212744b788b104921c4c4b2449d85a61da448e4499800a0004003800300f601e40128023004e04bc0908131016205d40288931093208241218ffb033224cc24e85fb128912760908179025e008c03c8175000600143b482d30c42127449a805f06a61e441e087790ede1e944a380bd068e1a7427182128333090c0cc89f10462184c2f98fcc893b0b4c3b481790c4224d41a983c10eda1dbc4a4894706e20d1c24e901e893324c4058817500a21d64622849909ba13d428084fb127e251449e876905a61a7c0b184bf128215544928938857324fc2fd89450ed20ae4231817906d9104e2098938893305e44988f330bf625143b484630a9624fc24c85750572173a2bac2d30ed215d42c68599128225241ba871b116224d448ec33b0e0612f2458c17906a60de41e0471b86ea0b4c3b48249125a1c4e1a18f748a97118c1e883e4893324c40bc8f330bf625143b482d308c624fc2718499127a1a7c25f81630a9626bc4a0449988c605e42b6836d8b9e09e62cc86e2826305e4058817501ce310c623809f014213742da85bd0b8a141427c813100a6053413c82430e261ba41b6849905960b4c5a846e9870227ea24cc36d09321ba43b48b8701722d42389c35306f62c22374c6e90e260cec5a8869f186112665a480b916cd0db659c80b9168109e60ba851d165a2cbc58c8b330d3e0b4c3b484bf02c615545988b2907e606140958428830b1c6c2a041318162310c27c850502f2039c050809f188e044c54c8a9714ca29cc54e869f025a0b4c3b4818502c62c2454d8363020a29fc19d8c30824304bc08f80270046009403c81750006000409882c9024209e44a98a5513ee0b94176814d159222c457c427985920b8c17482eb130a24dc49189511361048609882c9025e047c0588023004a01e40ba8003000200141b6812112562474029814d00aa252c4ab824709320d144a682db05ce253c05c866712b613d42c9830a848f1d94333896282430b240ba850305ca0b7c1768121029a01541238278923f17740c64777875a0e94196833305531a54134427995962c0445889f88243274c5278a6114a20d143b481210f861f143c087831022201c1d082a904f10db609882c9025e047c01180790006001c000800505c60b7417482eb0eee0db46ec807500a2247c3518e64923f0ed41d28231035639921b6c17503ba247c029836d123624c44588944923f24bc48f896b12fa25460a688b1868a1da424c47b980ae0154497477782620ba417180a687eb06d47654131825e047c05880270046009403d81750006000409883f512a629544fb8c43029e137427f850515e62be42ac87690f710fd6098812f023e02c4011802500ea000c0038001188e24ac02980551296255c1fa87771bb1202e1bd83c08eef001c00180b1188e24ac4ab8e5d08c601243bb83a907560dec1c0810d129e16342b180b90b9e13d44ad4777808e09043bb81088efb090410243f58162311c4ff424788c6325a098c12f023e009c011807902ea01d402880030002001409888b1048e24dc4918053029a053c02a8971134e0fd44058bd717aa374c5e9877d074625423bec2430efa26b41e0896703d20d44118819910990fd649180a7101626b41d183ab07120dec1c083f4935b1df45ef89669017090c0238109071b0dec1c64247916204bc03a8003000e0004123880b135a37641d1804703060a6418d8108935b202c4588131025e02c40138023135926be2c685ce935b02a4084837b135e1d663ac89749017202c12380750006001c0008005135a092402381b31ba526b64d680471bb126b60c183571359202e12388b1026204bc013802300ea001c002880b140229b40844a938b16173a536c2430002001c1a789f2940302c43ac897513ff26bc05449f397d62fbc1e049b58ad210a24d7c46309f6325a405c0470492060c1ab8c8c8f1f163423183ab0752158c1f985cf07c611423bbc003000e26ba3acc05700aa3112123c131116204bc08f802300f2000c00380010eee1d64053807500a2042c084837f0f1e118c1e9858d048e11423c7c80b0eca335a3bbc131116204bc08f802300ea000c0038001000a1e3c12180a702121ddc4d7c351187a30ec1e0478f814e01d408581090eee0d4412489ad0f1e2f5c5e983c0935b30b461483c08f1f014403a8049124a0d4435181fd0f1d249623483d30b1a0fcc228478f8ac6) (ReplayFast.packedGroup 6 0x28ca08fc46907c9039e3d1812880f716e43b68acc80f30eac2dc8168804b009c011802500f201ec0ba80510006001c0008005023e04bc09080e705920ee409881851256254c02980551296255c123819d12b2062426e84f50a02256c4af80b902c6253c4ae82db129a1a7c25f8555124a25520cec463077205e4058856d09f6173c2c982b8830b04c4058817500a20b740c2819d00aa07744c6830b134d077605881dd042609e417582dd0cce1b8a13cc4f50e25084e17582dd05c60ed41648987132227044dd876909ce1a7c310821313420d0c1c6896883bb0bac16e83b902f202c42b684fb04f20774231871306d907760ee89bc84f313ec2b682eb05ba0ee40bc84bb01722644231836c833b014417582dd05c60ed41648175126e24c449989450ed2188461c819d127a139c34f821306860e34496419d85d6251402880b1033a138c49f81dd87aa0b2a0cec56d05d62514171893100a20ee41da83ad074a0b2405883f50732066c496823106860cac10986990d3a1d2c4a3418585ba04c43dc81dd12ea061402980b912e225e427a854a830b04c43dc897505ba077417582e307720eb41648175126e24c44a287690c4230e40c2893d09ce1a7c1098343125a067427a893f02c612fc4a08555020a104a0cec4630a960ce449f8163128106163dc897508c60b7417583b902f215b427d85cf0a9609e2098c3b9076a0eb41d282c902f202c40ba805105ca0ba416f82ed026206740a78055093a2b2456b8af901721da457a862109f22b9407480a115e6139c34f82130686061455b449d85da0b7c17482e507720b240bc80b10a0603a4050849d08c60ce4282854b159e2c1c5818b050ed2139c34f854d093d141605c8adf158e2b6c570854d09ce1a7c25f449d876a0eb41d282c916022b2c56c8aff0ed2139c34f862104262b9c1a181851575067617682df05d20b941da83ad074a0b240bc80b114aa293c5288a610a061da40748621014230e452d84e70d3e084c1a18a4b030b07141188777032204ac7508200826304c452a8053157d04c60988179016205d428180e9014206140298abd0172152c561418588c60ce45308a5b14be152c3b4816314b904c6098805300aa2b02098ca4d00ae2962073c121025e047c05880270046009403c807b02ea014400180070002001409880e71256254c029814d029e01544a58957030a06743b1876f0ee221b44af849d0ace25620cec0b1048e06740c484f50573256c05c894f033e401a0cec35908c605e42b684fb014a173c2c9895b0172253c1c083c1048239940ccc5dd03150616058894d030a1d8c3b7877110da3c3c4af4185929a254c23181790162091c0c28959031213742de84f50a02256c4af80b902c60b4c34f894f12ba12fc1c085570aaa25844aa836107e60f042138665043a19042eb8691058d06264ac84630672152c4ae816312b506164a984fb12a6118c0bc856d0b9e164c4ad80b9129e0e040c283c1048206242b68ecb201a04ac6f741858ada0d740c4900d025a3b2a073c179016205d40738c43188e027c05084dd0b6a16f42e3850509f229545648af315f22bd402980550d3e1da416980b902c62afc57884bf15ae2bdc2ab855507022bec577836107e60f040c282410cce08740958189058e37dc34586dc826304840bc812f0162009c011802500f201ec0ba80510006001c00080050262066449b8053029a053c02a8971134e090c0ce835905720f041c0898d061702e44d583d70597066c01042b98ec61dbc3b889b3136230f40528567135106761218179130a267c0ce83c10ec61dbc3b889b31e1e26c20cec35306c226cc3b386e9109906660028001000e000c03d8079004a008c013812f024204c40bc80b105960d6415c81990b8e13d4280819d04860f041c483810dc5067602980b100a206743ac419980aa053c0a680b102ea014438d830b0ec61dbc3b8849d03321c4c4e089c31376159e2738574833302c40cc8771124512760528c3c8617090c1ac817901620f041c4837b070217ec4e887790e2627144d089c1061626ec2738755137e159c2c585cf08d212744db477986b205e412183c107120dec1c085fb13a21de423183390f1e1e444e689cf1346271c4e584e70ea91e4605c899302c6265a3c7c35902f215b4052811102711c6e02980b100a21d642a5819d92f202e40ce81dc8aeb1a6c2ab849f8b62409424f42b986b205e40ba80510572090c0cc85750b8e13d4280871a8aeb06642ba893b0e2617ec491824306b205e438dc3c107121b8a2bac199126615d43b1876d0ee625244a1858506e221c480d45758332090c1ac817907820d8c1c4837b129224d42c2871b0bf62514185893d09ce15d43aa89410ace2a4a3aac7650a9a1c0c24cc5b109321d52185c35902f215b405281390616162c088471b86b205e412183c10712066466c45758b0a1d942348939093b15542d8901b09333d3442e42b982ea01443ac82b90b8e13d42808499033a1d84371449986b205e480583c085730ae40cec3d3033a008215cc54b0bf6248c2a582b8867305e448e42cb800a0004003800300f601e40128023004e04bc0908131016205d40288499029a053c02a8575093a13742e384f50a0213ec38d87790332090c0bc878f132a27344e382cb0ed21a7c310821313460ce4405478f8486)))) (q (q (q (ReplayFast.packedGroup 6 0x229c3d642138bb2084a209c78510ed0f5600b808c8787194c2e8864e8573044c0e8861f006e013c5fe41518d92174c36140318ee61dc43b7876d0ec6171c2e08b6516c22d8c1ea8b5308b613ac1e18555093a26740b982d900622c3c11c861f0cf621d43c187af0cca0544019876d093a26741ea8b530b960efc1de802f0a9505463b6877316c20f545a9845b0ee22d8c3b78b6500622c3c30f8763047219ec43b878510c6205443a87830f5e21cc3c087ed0f86155415c8cfb0d3a2cec1a5849d133a0b640b983c309d60ee41d981e102fe0a7c04880a501b6054451040318eda12744ce855507861dc45b183d516a60ae43b78b650b960efc1de83b90766159c34e8b3b08262d5c302829f040e029433a8049006202345718017025d18163b98771030e060c30246758eda1dcc5b0876f16ca18743b88b6307aa2d4c24e899d05b215541e184eb08b61d8c33a81730b8e170443a87830f5e199606f84bf812212e2209c76d0ee22d8c24e899d05b205cc1ea8b5309d61dcc5b0845b08261994019804500862884478823f097e1e5c3cc879b0f021e0c3c287c30f5e2054431815101b9199615c85cb0b8210b22bac7890fb9159e3b6849d133a15543b98b6105721dbc5b285cb0b8233ec30e8b570826159c21644138eda12744ce83d516a600bc20988f0893b0f0c3b6877116c60f545a984eb05721dbc5b28763077a0ecc2ba86650592024405180a1167628841a382d30dde127444382070f0205fc3d2466587861db43b88b630ede2d9434e8b3b01460b222bac55507861db43b98b610ee22d8c15c876f16ca171c1df83b9161e187c67d869d1676028c07645558ee61dc41ea85548acf00cc3b6877316c21dc45b183d516a613ac22d876305b21bbc4448783093a05cc3cc8a21008223c411f8084893b00cc3b6877316c21dc45b183d516a613ac3b78b650ec612742b3861d11e2010c5ab43c38ede1db45b2877116c62d6c34d877316c20f545a982b90b96171c2e083b907862d5c21680330c4233ec30f8b0f008601144788a210cca15d2310c7730ee215562ed85fc878718741e18ce887ab172c2e383e50eda1dcc5b0876f16ca15545ab861d057216e41df83bd07720ecc1d58019003a0f540b58b0918b62d7453e80b5133915562aa876d0b96171c1df83bd07720ecc1d5862115c6047c00c801d011a2c24478802d1339188615c86210aaa001c674462185721db43b88b630ee62d843b78b650b96171c2e083b90c3e1a7c587841311e210b41f28033008a288431085670d3a2cec00f812e8c431db43b88b6309c60f545ae45678ede1db45b2834d0abe1dcc5b0845f047e05d43b88b630ec60efc2b345758ede1db45b2834d0abe1dcc5b0845f047e05d43b88b630ec60efc34d84e70acf1bbc44388890f021e0c3e1879910c2049c04085b101de0524028807914f90546058876f0eda2d943b185b9077e0eac2af834d0b62049c1d0815101de059c53e455585721db43b88b630ee62d843b78b650b9617042ba861f0c3a2c3c5ab869f0c4210b40198043008a23c45108175047e157c1a684bf0f2e1e043e1812702521554277856713391a7e3b6877316c21dbc5b2861f161e1dc45b185c70772199616b82d905a62b8c4ce8b3b025e006c62146218eda1dc45b18b5b09ce1dbc5b2869b0ee62d842ba861d16ae187c58782b90ec60ef41d986ef11121e0c3cc8413179e23c42ed823f0d9212fc10381830bfd12fe019804311e205d425f457585722f2a2b3c5cb0b8e0ee4621801d07c9155607782b90eda1dc45b1877316c21dbc5b287630b96171c2e083bf0766024425c81390d322884377849d022a222430f861d0f062c3c5ab8799085a010c478823f097f117c04242b98bb21db43b88b630ede171c2e082b9097e139c2778b5b133a12bc25880a309bb1a1436044bf85721dbc3b6877116c62d942e385c1097e1a6434d84af16b512fe25f80910c361db43b88b630ee62d843b78b650ec6172c1df83bd09ba28840b8855f069a12743a0839b114a22b43c0878710e61f2433d812908be00cc2a5c08f11e1137625f87730ede181c324864b0c361db43b88b6316c21d8c26e86ef11121e0c43a841311e2141611f845f0cf514061a3874089bb0b64169899d013e2cea25fc2b90ee61dbc30386490c961db42e083bf076612fc26e8a21008a04f226ec61b0eda1dc45b1876f16ca1d8c2e383bf0772127416c80ed133912fe3b6877116c61dbc5b285c70b821a6434d84b316b512761a6855f0dde1d04443849b914e2292209c5cb077e0ef4021808e87eb1a6c27385570dde126c425888685730ae41c6c7710ee617fa185c6970bad0ae63b9876f0c0e192c3b6877116c62d941dc83b307560fd42eb86970d26388459d869d05720c2c1c642b98c0e1dcc3b7864b077a0ee47f981f118060ae400b81b687eb1a242eb43998f121ed21c6c32f16990db600a8c428673157c094430b9a0233241818cdc85d733145fe81d519310b2e34b826c8593171c1df83b901d90ae6611876d0b960efc1de8bcf011a01dc478427987660eac66a8330848f1a54194826c84271dcc3b786070c9107761948108833b1f8c4214189877a0eac00f8019046106161de83ab0036005411841638a2611ea098c6130cd104be1248183036d04860908341067a2822090ca030696) (ReplayFast.packedGroup 6 0x6dc3b987710b96171c1f286028ef31dbc3b686950ef11e0e29c84028f0321bc44e4779864e1c8a3bbc7e90e1a2034450475991d2240c02c88d68eab015402b8a6e8e772e3c5c6861f16251c6e28e89008e2705c404b82d501bd1bbe0178237006e09f235cc6ab0d72175a374c24b01151b26239825301191b0e23485630b9d19e63b586788d3f1af42b5874a827b05e409e467b8d22122a33ac34d0e7d199630386708ca705d401c855d0251193e0b88349006e04a2310c689095212220a9c2d909de16c40a980da85af0b5c0d3460590ce1e722b3c23f08be02022aac5390801152e34285018bb6175a275c7730ee2172c2dc845107a617f2273c5e317e506ee2af81bb0e8222b426ec8670f91127634285d687eb1a2c2eb43bf877e292451a80f713dd0efe1df8a9101e62e021eac5df0c950efe07a80f115690d2e1828ff0868f0c1c0e043398672233c01f88e4867300e401d8a0a85f305cc2af809503750b3e43c87d8820705cc08142c98742037440982b991161eba034c5cb077e0ef4034808c84ff204c1d0407b8ee61db42e5807b0cdd04c633787730eda0ef41d5819b026208c213ec17301be021413dc7af11161e62128c8b3101108f6447821390ce1eca107c7730eda08b433541bd8c0e19a20ddc34d0251066634e8500830b16c40a9c7af111621820a7c7850f35053645987ca8273181c335410381be116c09440a188f23fbc12c40758bc60632018c7730ee201d401885db0bfe172c2e383bd0772188475181b6813f1dcc3b885cb0b8e01061f285fc806300c43b9876d172a1dbc5cd81390c3e2c5c08181850082242422f823f02ea053c0958091029a0954019877117321d8c2dc83bf075602845c484e70d36054c3778c7d168a2224447809f0f061e1c4dc87990f66036c04080b10282059c553418580ea1db43b98b950ede2e6c0a78091020600cc3b88b990ec6172c1df83bd147601240b8855f069a04a43e181850f022bf4408823d011a018c0308b35154e0dcc16b83a0829f053c03a876d0ede2e6c3b88b990b8e17041dc83b3053e0b242598b4513722e2434e8c4a829f1db43b9814d04aa040c3b88b990b96171c2e083bf077a066457e860305ae053c5c484b901420124046801907c9028604887710eda2e643b78b9b0ec602820ccc0750eda1dbc5cd814d04aa040c3b88b990ec6171c2e08031029e2e2425c8091030a0124050c0a1014a26e45a284ef02a506162e583bf077a0ee41ea81b682a71a741a381bb04f9053e03a876d0ede2e6c23a877117321d8c1dc83b307ea0244164829f1372026c5a240318ee21db45cc85c707720b6416789b90062031c621414d8ee21db45cc876f173601d41dc83b305362d1434e8c9b002633b209cc1390036005c0a6413984262f2c03a8c990eda0ef41dc8138829b1dcc3b68b950b960ef41df808d121208fc3b1845f0cf621dc3c28863102a21d43c188890426307c5d2877117321dbc5cd85b907720ecc1d58c5b161205ac4dc8aa709de0b640a7814d0dde16c439d83a0820701d410987730eda2e543b78b9b07660ef41038b170c3e040c4848bfd19320ee45e58077183e005c09cc1b71962069457e4103877a172c1df808e80f31e243cf407580ea066403c80750ee21dcc24e4079923e01d615c82130eda1dc45cc876f17361dcc5ca85cb0b8e0efc1de83b900ea1a7434d8b451712060c58b861f1796013405280ed189226e406b804b18b600540464075857200cc0bf87710eda2e643b78b9b0b8e0efc1dc8075121201e451d804d0abe0d340c18b4505a6040c048809509d5040e0b881bc80f3172c1de83bf011a014415c803302fe084c3b6876f17361dcc5ca87630b8e17041dc83b300822c5c11c861f06962e9467d8bcb03c2178c3f587f1031e1e2c3c282970f9622ac0768c4902721d044dc80d701de167c62d815302b22a9a03ac2b900ea09443b9876d172a117c11f8175057200cc0bf877117321dbc5cd87630b8e0efc1dc8b45068e0b4c08189b901da024413f8805100e1e043c1879710221f1404083a100f20ce451d407980a21dc43b7876d077e04ac050807902a22a9c0a38c7c82071dc43b68b9905a61dbc5cd83470ee62e5411f817500ea0ae40bf87630b820efc1d984ef09ba024404a8a3b0272012c0f5820f0f022014452827b02060e84409878311121bba081c2550eda1dbc5cd8763030a2a9c080810316da2e4417c85510e7906163b683b907560dcc1b78b350062066c0c282c6841f1dc43b68b9905a61d8c10744dd8ee21db45cc84ef05a61dbc5cd83470ee62e5422f823f02ea0ae4019817f0ec616e41df83ab04fe20143c087970f5a204404080db07420144058814d02d62a9a1c6c6131fc10ae610987710eda2e643b78b9b0ee62e542e083bf076613745a2854b071a060c15c8b171476187c09e8cfb014a1a6c5c4438d8bba0e322a5c76d09ba2d142ee87710ee617041df83b3052e04f451d82b90bfd13ae07689b885731db426e8b4504261dbc5cd8773172a172c1df83bd03062c5c04782b9121113762ee82130ee21db45cc876f173609bc34e84eb09ba33ea275c7710ede09bc2ee84dd0766084c1de876d0ee62e543b78b9b0c3e2c5c102877117321a7460187730eda172c1df83bd011e2f3c48480771846184c114866a893b061c2ff445b8f86)) (q (ReplayFast.packedGroup 6 0x319c60890051ffe313a020c041198a0e343bc832b04f232c2018c5dd130e17042dc8977019e15141d9813b0082172c21585d10ee61db433583bd07720eac103808b02ea00c464f8c81181221b40ed8229140a05a40798a66806301041d983bd040e00c43b785190dfa318c58a81db17b905d63b9876f0e75022e02083b3077a081c4c385c10b7225dc06785450276172c21585d10ee61db43358bfd18f233fc28c8b1314720bac01b822901162412067c98707660ef42ee83b9075626240678c9f00163022067c6990082033c3978c9900162ff2067c9770082172c2e0842b00620ecc1de82070ba21dcc3b6866b0cd21dc43b787630b720ee45c98b15172e08e4175822901160734483832502ea117c14d8679168621f443a82d306861e5c41780cf0dda138c5c549898bba176c64d800b180521b62e887730eda19ac1048669085e010467f8ccd181207644364987877a0ee41d983ab130e10444f9840b130f0104674840d17f9261628a847a930720bc3e4498197da0fba4bdc12b009925361de83b912990d2e28b834a92ef17444bb89610f0925de2e887730eda25ec3b685d10ee619ac3b8876d0ba625da4bfca8714f202dc49a497d8dfa2a424bdc9630cd5171e0f5818a85d70bac2e38c8703b22f822e3c1d703b62f9a09cc76f0eda1c84391850905de33d2020c7730ee2172c2e385d90bfa0f9409c818900821dcc3b785cb0b8218342ec864b0c9225e60f8842892ef067c36f497599e21794656406f80de11424b9c60712bb1a144ae49719ffe314a4b5c32b0f1525a630385d690db21b41f6437186e219da4b1c7730eda0ef41d58231089619a2020c9630081259e210820092cb050402f49638c1625863b9876d088a19a23bbc7770385257e3c087e492bb177c2eb495b8c1a07c40e549598bc2175a4abcfe507dd255624d87c2900b20143f349538656073a1f9c3f30a7d254619281ce929f004c478494d803e06da4a5cff704b12256289889486e3104c45b43638c1610841ff40418ee61dc42e585c70bb2010209cc7730eda04e2067c36306ee0dc45528b5500e2033c0b5494982ea1f2c3e4814f0572020c1cd80de928f15842a2493b8d2a24ea4a2c35d0409250e27d84f307b124fe349853b091124f624d896c92770a2413549398bba175a49bc53b114924ce1ab8241078124c639587230aca235a497cbfb17ee0f02496cc7718ea0f023afc60f04561d7a495c411081637fa492c18d031609bc0e88259055a06fa374c46d0dd1248e3f38801103524760038d869207007c00c8e2c90db21b44164901800e35a2478c8f1000e000c73248f19ade004469948e58e561c841aa874e91af0d6c3a748cf83820ab412d48b3894e1222296c5210a5a173a458c00f1ce1229e7ab820d1c8d2296349848a913b021c023482b8256202c08580a9015a0c5c1918177105522563d3847c9117183c437488984de0962443c329101521fe1f888798f4211ea43bc01310e300146d64133821605e409985ce90df1a1c280483b8a2a20ea3c3c7870fcd21b63bf81be8e4f0b643ce47258e4e1754392486b80c2030c0b548698f9a0e82433c50907e11f3e3e781be90c7004c0028d8090c3104c33c485d862e217242fc46d0119217619183c090b70a4c0c748578e1e175a42ac2ef03812146443849b0e79213640e83c88ff31f5c3fc484b870605aa41ecd49000e3a9a41dc3f10f42201a408c40b102120c610481be90570b941e0482186021e7a40dc30104b60704137881983a2063a406c60f1019205e43288b8902b0764208862c90271a54194826a902314543d38806901f1a8412d480d8d0e336a405c12b021d202621783f0900f145423e48059fca0fc2401c12b015905c633b84130f95039e0b880e68ddf1174377415382e6054a0ddc17103751ffe0b8883c8e2713a438940eb85d203aa33ac7670ce906663b481988fef0b744f846ed8ed21bb2093c171024d04960b88124824705c4091412982e204a23abc7650ead1d4e3b2875280ff05d403f46eb8ed21baa042c175010902060ba808081bf05cc06f40db82e6036a06cc17301b103760b980dc8e7b1d9c39e47418ece1d0239fc7670e7d19de3b586768feb206c3fa47f190ce20823e6c8670f991fb640688028f7f216c3df47a990b61ea23f5c87910751fa643c88308fbb21e43f845e79116179a3ecc88b10a11ef643787bc89e3225427847d7912a21fa2f3c86b0bcd16c643485b08f97218c2d847c990c216c23e1c85f0b611ee642e85b089e3215427843a1902e0e823dac815074105560b78154810705d4041415782de055a34fc76f0d3d1ba60be86e88acf05d42b345058ed6141208fc4fb023d04be171812e8f6711a44da47af85c63882047c17d011d02360be808c811705f4045413b82f204ea0b5c17702d5059e0bb816681db05ec07640e982f603a23a7c76f0e9d05960bb816482d305dc0b4474d8ede1d323a5c76f0e951d263b787488e8f1dbc3a346c982fa1b223d2c78519791e8e44587d68f3f097415681c08f3b0e842d88a5710311e6e40783a08f2f0e8440d88188f2709743c8c1c3055b0ab43ff478f91661fda3bcc6170ef10846108882a8f1718340f881cc8f132a1c5b7805511ed1e161c687730c26172c3b885c70f0a174c02047858bae17743c2478790b61e4a3c2c3bd0772) (ReplayFast.packedGroup 6 0x13dc0d0801f003608742eb84db03ce1ad423f89330bba0a7a46bc60f0eb60afc3488a99063a27dc36f86b3153a068410e8ddd03ce170c46b4a9d857e1a443ad86df0c1e17c42eb4a99857e30024fbc31113ee0d6c1334a97861e09aa54ac30d04d503b617280a309fe03b22bfc6130cd9016e801805a882f002c009841689c313842bf85b0952718641ff413d808a04f2047c24b011d2a4627f84ae94fb184c11481ce8177050405d4a738d1a1824395488393a2145c4414a6d88021184201441183b210444c04977864a0a24132826b0baa174c4a881cd031a09041c081e912ed29a63fe884304b611ec137848d0159299e192898894cb1e0c29c82258baa122a10cc2250432079a531c26b05b609b2530c60d0bc226a24c6c61511c922961bc818f131a01d2415c4610d2614b434988a51056122252ec4a3099a121252dc31d057a09b252cc47b20121c2a4a9c6170452254a52bc5cd0b86109c5044a558bca32ca528c3b10776080c5054a4f8e5e211a526c17902ee0ec41d48960949717342e185d70bb210b2524c5e5195d28ee2258072946b17946074a218bca3192505c17d02f2011a504c17d02f20122502c5e518e127e637886c08f831a3c2eb414d93f22f8a092c12502aa05343e04a01857209fa22dc38f0722116c09449ff869a1cf24fdc5db0de218024fcc5e517e127de34a83110e4527c60fe818e93df0a2448f49d18a2e11f2354c5ff05ce1aa4348829c881308fc22f867884f70b6427780dd04f6020a203c40708121f220fdc51708f507d60fd81f503cd273e0f981f903cd27363a187229397185465b49c78c22112c1ff4479898611e24e2c48d0151270e238808c938310840fe804a937f07ac0e649bd8aca1d324dcc1e3137126ee0d685dd05ce06324dcc1e9035a17740e281a106f2063416d81e6933717744cd45c183d61702170c2e103cd26de2ee82d2936b178c24e45c1839607342e089a08edb15bc3b649b383d607b421643898c320e241bf81ce936318641c08379039d269e392872b0d0e1d3a3b6c76d0e9a0d540e649a183d6171c4d089a7031d21fe289887e935f255439e49a9839a072c0c5818f13460d3c4d449a7869e269a4d6c613039526ae195810e93530dec4d3c24303cd04f62b8813c9347063c171818a934307ac2e382e3031d267e14986c2933b062c1ab818c933706b40c549998a2626424cbc1cf06a2072a4cac217049a072a4c9c613039926461f887a108f9263e30b822312a50c5618a81cc931b0b744c3498b839e261c0e5486d8c26088c4c5886d06fa006c0b5486d8c2621b24c5c59b0b3a19c24c4c6190399261e124835103cd25de16e81e692eb06b4300497182ee05e4192810892c705e40bd8c34896312bc27384b092c30cbc084494d8bca3292499c17902f602a2483c697090d2416325864d06b621d62b7874a90db088c0e7485d8b2e0592415c4f30f4b164c19a47858eb61b723bcc69504d51dce1be8591020e059a3b8c6cf1bb91dbe26b868f090d049e2af849b202e11dc39f8127060e077a3b6c35f0c8e1d322f9c5f30bad1d8e2f586590bad1cee3a6860f10de1d3a361c135014d116e22d80da8c471ab41ad85d70c1e1d322e7c5370801172e111895a8b83072c1bd81cc8b7319f4336452d8ac615a424444eb809a0124125808c826f16f409b84a709c702b405482e51885113e2ec8607084a10ae33e864c87d7184420f83fe806300c449943c1806220aa099c03102650ef6018852c875700c442e433780621b0a19ac0310b9d079e01883c0819f0cd41d1833680f7079c0e5403180f60ef42ea83ab0ee61db433589630ee200c406743ab87561e121ebc06915650f4e0798a32877b01ec01883b98c22175a1d9cb25164e1bf458f43ab80f618444b0438d8b120ddc24c42eb86ee1d5a169c68d0fa509e67a68756847328e455180f116d5083e29d810a83b7275453480f514c5062630b832b039905d62af812882d31a5c13541319fea11ea04fc89b0fc60704311870a80f700c43b98771077a0ee41d983ab013e05a409887850b56005c03d413180621dcc3b885ff003200c43b9876d09d604c20b4c0310ee61dc43b685ff0bfa05a400c83d3026105a604f85e50f4904e61558258813f027c00c81b9031204e204fc031013d01ee2ff819b00f504e601887730eda13ac33740cf833617fa045c68d0a3501be30b895280d32dfc0788a4680830c0c3c9403192ee00c42e887730eda19a40208c1d089e083c4ba40418b961db42e887730cd225dc2dc805108a2174c3b886dd0eda17443b983d70cd100c6018804112ee17442e585c100de33440f58069039901be2e887730eda01043c286690ee20f4c4a6860280d300c402085d10ee61db43358669038a01a402540418ba21dcc3b6866b0cd225dc2e585b9031201ba018c5d10ee61db433582090cd210bc2e9876f00621c8c09c804101160cac5f38411075617443b687730cd210bc2e9866b041200c409c83b307720ef43b7872301160cac1948ca10e420bbc284877107d620a47f4825d05421b7a045c76d0ede17442e9872305de1c8428487730cd60824334842f12ee17042dc83bd07720ecc1d58cd50a82022c63585ab041e30548028970811717043b6876f0ba6174439089770b72150466a872305de14243b9866b041219a4217838d0452))) (q (q (ReplayFast.packedGroup 6 0x1cd4576802d0e262dd435a874f00d217d42af8675034e2dec0bf845f0c3e02145888033040d1cd605b875309c20b3c39a475382ee2a240bc837706de0efc3698b4a89c305e405b8a2d02ee2a241d885c3068a0d3459e84e100d11cd60bd89a502f228b40be88f902da0e8435e85fb16d11af6109860509da1f6235ac6990d6201a42af873c859f05f447c823b047e2bb42fb8b7a816f01f40be817702da05e44a080b701e20cfc46c82cf0b4216b427284ed09de2ab454d8ab106ca1b441df850b0cb21e5c11d823f14be17e4557465982ee0b542fd8a5e8a1722ec3ab436582ee05e41b2836b14f60c2636983be859f05dc05b80f102fa236419f894100fa0edc0b6817907620c2452f802d04760b5432c83bf0d6a2abc3b5845f0a160d9453d86d315620b3c13e8085012202543cc8a77105e1e8c37582d70d3205fc14f42cf85aa08ec016817702f20ec41dd8033006e04540ed80df040e1ec40bf82cf05ad142e16a823b005a0e8428586050ea51ad60be817711b205b432d865d155201cc53784550eaa0d9c5d08a9c8cb3250416a817d02ee03c446c823b005a0cfc0b6876506d6142c3cb83a1022a22ec30280850b461d5a184c177016e03c40be88d9128201f40b681790762170c39a830907220b3416c82d114f62ac453b85f7155e117c36983bf0daa2ab42c08757117221944a484e18d661d3a184c0b701e21cd40bb894102f20c241c9836706ca0dac5378a7b077e197455786590cc625242708a9b0db217ca32cc3b10b861d342c2c2670e9d13860be817711b2199c55484e10f62104c20444e182fa05dc46c845d02da1f6403c84e10db62ab2184c0b701e21cd40be817711b201f40b681790762170c1848233047e29bc55786590bf2197c32e8a9b15520efc4d3845d0b0a1d343ab8949102d0c2605b80f10e6a05f40bb88d9067e25040b6827f07420ae430287d915360c242fd8ab0861302dc07881770d6a29dc4a0817d11b205b439a833f04fe0ae41d086050fb22a6c2fc8aaf0f3620e43cb88af0762170c184874f0d7a214c55546b582da02dc0788735067e09fc15c8941012a1ad406f4853812e008c06f4309816e0cfc078807d02ee05e41d883bb12922acc33a873d0d3a187c34c8a7703b61ebc0c18255040606e418447d9805e11743dcc0df0ea70454042473582ee1dac3b48aaf0bee2ac235ac0b702ee03c44a0817d00462362285c02d0476280406f40b782f202dc52384c78b860ec439d42678e22152a05bc17702f2279c1b48941068202dc52282d909de1d9c0bc817d119a01f40bb816d0dda22144488f4d0f2e08cc11f8a15148619743a983be816f1cb44a080b70e4a01f40bc817d119a2f44017802d146e17ec4fe4251805a2f4205bc17702f2279c4a0807d02f61b4c3688a1f00ff034c059875b18bd01f60bb81790762170c0bd86fb0e9a01fc12886cb0da61b44069807d098e0c141838941016e03c40348a41143e02e413340b782ee05ec06985c307621bec3a68ab314f62ab405b826798b23154628872f04ce184c35a8c5c898f05dc0bd80d30b860ec437d874d15122dfc5bb8b4b0172316439786f118b901f637d85c307621d340bb816d02f6142c28b85110b061ccc1e9876700fa03cc446897f150e13943e487d9098d01f63b3817702f6034c0be816d02f2276c4648a1d145602cc166836f09ca131c62c885317f21cd41cc879b0f7201f406e458382ee05e4506425180fe170c1d886fb0e9a05dc0bc82510b06283607b80f50e0227b22c1c17d02f2223c2c1888d01e6232422f8455145e196c51345838b061cca490c17d02ee234c11f8a8a911f05dc0bc8a8d01e628c21e9c17702f20f4a446c17d02ee234c22f84551516196c541473382ee05e40bd892101e624d22c1c5110a1605b444743b38ace045406d42f582fa05b40bc817b145a291c52288cd1252290c17a82ff0ece0b64277823f08be1e5c448887d0dd61cbc33b42518df601fc2e183b10e9a05dc0bc83b3060a0bd417f873304a20abe52280f1156109464a0817d02da05e43b482d909de1bb4442888d112209442098797153e223c55280f10b0e160c0a288cd147a290415782330cce1b6c5064aa582fa05dc46c840904662abc32e8a6e953f05f40bb8a9f01e223642048455155e196c5544a9f82fa05e4466840908aa290c32d8a3c8e670c1c2e183b10df61d340bb81791292291c398873319f2330c4c1c6130a952526078855f156525060bb817902f625040788928911f1da416c84ef13061bb21d9c17d02ee05b40bc817b151223e45bf8a2d134a2df43b3855f05b213bc376888d111e104c2048b7b0cb62dc42c3845510c901fe2e183b10df61d340be817702da05e40bd83bf0eca27dc46b8a8911f22dfc51689a50b12157c54f823f047608cc5bd8aed076617dc2fc865f16fa2da45b884ef005e117402a87cb1292053c08a807e953f05e451685c307621bec3a68b7f0abe0d340bb8a890b120ddc3b2816d1eea05dc544858902f626940be88f90eca05b416a82d915da2df42fb8b7b08be17ec33c8b6910f613b44324a9d8106053c3da486981660b34434815693ef05dc0bc87030dfe0f5a46bc17702f21bf41e9c3d3151d0c7615f869104d21a4415f860f0eb627dc36f862b05ce235c54c8721063a2a7454f46b58d6a175a54fc58b05ce) (ReplayFast.packedGroup 6 0x24b4181849311e90e364ac806886df0dbc38086fd11fd0dbe47e870312310bae39788fc80d305dc0bc810d00d231bc0038bb485af05f40bb820914750b3e6328019140905d6289892c823b176c37885fc822f176c37885fe816f02dc38086ff156902de4be8a8880fb08240be8177085e01f203fc097184d01f60398057181501a60be817702f201f4034807f01ee03d446280b713d208fc22f8117023a0efc1b582ce823b045c0bc806900fe03dc0be817701ea231405b89e908be1dac0b683b10b860474204887b10ca15442a689ed13c61d343a787110d7104760bc817702f6246c27284ef13ca1b444f5411782f201a403f80f501ee05dc1d885c3022e0d0419d89ed13b21d3c35d8622822f01fc03480f701ea05dc0bc857b077e15e44f0866713ae0d9c0bd891b0aee279436889eb05b205f446280b713d2117c11f816d1e5d02de034807f01ea03dc0bb8179016e15ec2bc83bf0cb6278205bc06900fe03dc07a8117016e05dc0bc84c713da0d042a8876702fa23140bd891b00fa05b443285b1115a1f6c1cc873d023a27740178bd10eb61c9208ec699022e05dc0bc84c713da05f4462817b12360edc1d885f50bf227ac4e982d90d3a00b411d82d713b2037c0bf8091053d045e0bb817b02f2246c27684ef13ba17d44f540b780fe05dc03480f701ea05e426389ed06821d9c0be88c502f6246c03e816d0b46115422e89e113ba196c32f85f5077e275c4f5836b04660b6425e407f80d201f40be817702da05e41d885c30e6601fc4ed88d3071a02dc44782d9022e168c22f845515162a0c32d865f0e760efc53583d306ea08cc1a684bc822f01a439980b7111e13bc16c838d02ee05e403f89db0aa605f4469807d02da04741df857b10ca16c445c80790732045c3ab83930fb20bac53f802d0bf2294a08ec38d00d21ccc05b888f09de05dc0bc807f13b6154c0b681750b6201e40be88d3023a2a0c1d9865d14d608cc02b836f01010ece0bb807f071a01a439980b7111e13bc0bc89db0aa605b40ba886510f62a2c490867885d70e6403c87b882eb01fc0bb80690af22a0c08ec65b022f01fc4908177151601a439980b7111e13bc16c817913b6154c0be88d300fa131c20483d310f621cc1a6860509ba126c08e86750d321a7430e861f14e22a040ba81da816f0e340bb807f00d205e41758117016e15dc2bd8a870da20efa1c6c17700fe01f40bc83b10b861d943b38ba9077e1614547411782ee01fc034873309da29fc1b785f5124205dc54582eb02fa234c2fd8a53005a0214302811686df05dc0be88d302f2276c2e685c3006600e42168a8085d705dc0be88d304a3117c22e8a8b0bea29fa05bc06902ee05e403f89db0aa605f4469873302da21943e185b1115a405c03c8399016e2a2c2fb85f514a629fc11d82d50fb102de034817702f201fc4ed855302fa234c399807d076217342e1823f016e1a643a783d30cea187430f8a8103b605d453882f9006610b20bac17702f2276c1a6817d11a60edc1d88251006605d40428091005a0a7c0c18a5284a317342e1842c816f05dc0be88d302f2276c1d885c313fe2a3c3a786b10d662a1453882d110a501fe0be817900d203cc4648251145e117c11f817700fe0efc05b857d00fa0b3e3ab8861116d09460bb817900fe0efc3b280b702fa01a407988c90afa1ccc03e84c70eae0f4c39288b5117222ec2a88cfd105e0b3c44785f704a227d2167c17d02f223240b682d909de1bac432873908aa1e5c51382330cbe283a03fc17d02f201a407988c900fa05dc03f8a2f0cba196c507807300a61d6c612407f82f201a4079873300fa05dc0bd82cf111e1b4c368807f14390b3e0be817901e6232422f823f0ed615f4399816d09de0b3c0bc83b10b861544519874d0e2205e41d885c30aa215345198a290d721d3a167c865022f21ec33c40b782fa05e403480f311921ccc0bb839306ee051c0a1837306de0efc5078a1d0cba1b4c517888f08be008c13d406982ee05e405b8a89022e2dec034815386ee0dcc1df865d163d01a60bc80b7145a05dc544811716f6131c034834d0abe05ec4d282cf16fa13bc16c86b502fa23e403e816d02a60efc2c48757117222ec432879708aa08cc133cb710cbe2c7a0a9c17d11f205dc544816d0cba196c58f8b710466161c22a879c82971624175411d90a21baa08bc17b016e26941678b7d09de0b6435a8179145a05f447c8177151205b41d885c3077608fc22f811500d21d343a78687023a04641a28349022e046c59e8b1104fa1aec0168aed03061f4c101411d82ee2a240bc837704ce0efa08cc14b08be08fc3ce83a10232047430282130ace050406d414b847e052a08ac23f09de0b641a681150297052c0a481450742181410983b2822b0d342af845f047e13bc16c879d0b62051c0a180790ace04540a942cf8d6a02dc0bd89a502f228b40be88f902ee2a2403e816d0762170c27082cf05aa0b341688aed16962cf42fb86d316f60efc22f85890e6a1d3c2fd806916d2157c276838c8e6b05ec4d28179145a05dc544816d0d321adc3598b7500d2156427489ae8d6b02dc0bb8a8900fa05e41d885c30eca1d9c5d483bf0b0a01a2167c0b70ea61384167817b134a05e4516817d11f205dc544807d02da0ec42e183bb074225b413f860504261af424d87a316d2)) (q (ReplayFast.packedGroup 6 0x2da418585a90ab209f45ba802d15da12bc34985f2861705f447c817b134a039c58886ef16d200dc11b811b02ee2a2401a816d0c9e040c3e284dd005a0ae457680db0bf6050c1578769074104a60be88f901ce2c4401b823702f626940bb8a89006a157c09482af09de0b6418580910ffe050c22d430b82520abc34d8b750d3217242e184b8825305f447c80e7162208dc1c68b7b0ece046c0bd89a5006a05b43a985f70bea2bb45b482d50d7a0e82073c699023605f447c817b134a05dc544803500d20edc1d88095068a1d9c2af8267073608ec11f8aed16f617dc31f82af16d61a74277845900722cf40c1829f012204a407387c5028a0ae406d4267812a0d140be88f902ee2a24034838d16f618fc5b5845900720c2c0a7808100a60154133430b82fa23e40348095068a0e345bd863f16d600e43178639023605ec4d285c9076e0ec42e187c70ca60be40488097167a0a745ba830b09650e362af8767023605f447c817b134a05dc544803500d2186c0b68179022a117c15787530a0a21ec43e84130c0a1e5c1c682cd15da01f42fd86d316d20efc27685890f95025608d817d11f205ec4d280690762170c31e86330c8e1d2c3218b7b16d600e42ae84090f8e04a40488567012a2cf22b3c3b70762324c14e440982fa23e422f823f00d2186c1a6c4130ced046e01a8069072e0d2408d834d16222dfc31e8b7b081205f447c845f00d2186c042860510f619da204c17d11f205ec01189a4815f05e40be88cd145a00d40348237047e281c31e83d6813705ec0bc89290d161aac3568a3f143602bc04d8c3687af05dc0bc8a4301e22aba1c6c02d05aa021408d8796855f00d41578b7c868b00d40bb817907ad0abe0bb8179055d01f601a817702f22d2c53c80f3143900d6034807d00690b5e2ec867d0bf905d63ad872a821b1824320885680ff1764304867d19c61874387864880fb1d6c539403580d205dc0bc810d00fa31a463f807f0446319401a817518e613042228a0482eb0edc1d883bb0752144c116868f125900d60bb8179021a01f4634807f044608a460580690f162f6c30683b10b8600d44ae874b045a174c34882d703da192c32f801d02e90b5e0058c60845b18346714175989a31941db817d02ee0ea463682c7055623bc5ac805514f500d60bb8179021a01f4634817518e601fc1148c0b00d21e2c5ed85bb02fa173463884510866242c01a8a3c82eb01a43068989080207b4322817702f204346378c6100d218342e483b70762170c1dd83a912ba175c63d868f0d2224b42578c6d053612441398b4680ff05dc0bc810d00d201f4634860d039d01f60bb8179021a01fc63f822d00d2181c0ba858502ee05e4086817d0ea20e34636830315121c3447c8053113e01f46058fe516e2112c1f88c7282eb05dc0bc810d00d2181c58f83030ace31b203fc27102ee05e40868c7f00d2181c0be817b02ea01fc1c68c6d0606234c16b89590dae1b6406988f711da02e462642d798da31ec1db817d0762318414d827311d505d6116817702f2043463f8069076e05f41d883bb0752187c16b8345181601cc225840918e61a3c0ba43459746186c16786910d9631b4181817702da05e40bd8a6b12de283c2be80550aa62c7432d834485af05dc0bc810d08120edc0bb83b107760ea40bd868f0d221b5c36c892d18da034c2898303189a31cc4bf82d700a6302a30fc0690c3b181c2c2c67d0cd515de347878c8acf1a4467144e1847e117c5f4836e898f19f40344409859e01a21d9c44b0f6d08b6116838d80d21a44167c60719c508b60bb8179021a31fc6368303059e09c403f806902ee05e40868c6d041206e41dd83a9045a3194118879104ba0aac00a8c4c845b181c6368c7b041208b460581c30fca3fa41c685d304b63fac1378c6113e22f6c03b8bb4859f08240bb8179021a31fc0dc8069076e05f41d883bb075205ec3318667059e302c1188a9918da0c0c0e187e51fd225741c6868f0dae1b64496801f01a61e2463884c318990e3663d8c6d12b23fac63042cf82ee05e4086822d059d0dbe11f8676868b2c8459184ef02e308fc22f8170867313bc39342718d0a01a4092c5df12d1048e3058421080101fe0bb8179021a31fc0be83b10b8601fc1b782710e96048c356868b024a31b2091c17702f2043463f807f04e2048c092826b18d904960be817702f205ec18188d3117e232447f88eb0afa154c1bb8095068a0494059879e82470ec42e1817702f2043463f817d00fe0dbc3a5827103722e8c034816d077605ec34f833918da0c0c46988e1117e232447a857d0c8e18f42a984e9012e0ecc47d8c2708ae0a5c3e18201202e00cc091433980d20ec42e1817702f2043463f817d00fe0dbc3a585df076e0eec1d4838d125a144c639860b0bad01fe0bb8179021a31fc0be83b10b8605ec46688c111f2245418186ff18da244c3a5868b04d61a7c146807f121909c60e8817702f2043463f8069076e05f41d885c307760ea41b7874b067231840ea8bdb009e10846398513125a1a243108c27071a31b414c830304e223aa1c6c26b0d3e122219cc3b10b8605dc0bc810d18fe05f41b7874b03a2282c5ed838d076600fc19c870311910ece479870312110e360bb8179021a139c613817d06de01a41db83b107760ea43188c6f071a1aac345868918da) (ReplayFast.packedGroup 6 0x5f446680230169053e38785f2829705ec0bc8093125227f451b85fb055e0b6427783b10b861d2c34c86ea824f09842eb40b582f205f404988cd024e020c3ca8f4d0c0a28b40bb89e706d205ec494803502960abc13d80b3016a051450f8a410eae1b6c1df414b810205e40498a2d02ee279c1b4806902da04a40a583a1067a0cec5038a1b0c66190c08c86cb0bad052e0bc8093145a00d403481770ed61d945d483d7077e182438786370bad04a60bd8179012624a416682d1143e286c36981188103049c0bc8093145a00d40bb89e706d205f446681290b3e054c04083bf0296053c04182790f29053e0bd8179125205f401188cc8297024c0bc817713ce05f44668055147a014c50a803501020efc0948153024e28b4034861b0cbe052c1b883d6810305e40bb809313ce05f44668081147a053c02986671429053e0498179010228f41a281290aae28fc0bb80350ab608e42cf8a2d06821d9c09389e706d205ec494817d119a05b44348a1f0da60abc16c87b50742053c3e6808302ae00bc05a8a3714820f4408f408182f2024c1a281290aae28fc0bb80350ab608e42cf8a2d06821d9c09389e706d205ec494817d119a05b402a8869143e1b4c15782d90f6a053c3f58083010200bc0198a370f66047c1f383cb0871054e1a2817702f2024c4f3817d119a28b401a8069060e1cc404b8a3d00aa181c4ae8c21198e08a4039412982f2024c516834506821d9c093817713ce0da40bd892902fa233401a816d02521bfc1df8097147a01542c388690672287c36982ae812f05dc0bc8035068a024c51686ff077e01a404b866105ea1b2c671412982f2024c51683410ece05dc4f3836902f624a401a80690c3605b439f88a3115e3d343cb82cd05b2287c15786d3077e16243ab412782f2024c516817713ce0da40bd892902fa233401a80690c3605b42d785a908b2117c22a823907ae28f431f863b068a048404b873f115e1e5c16a82d913fa046e2fb82ae812f00d40bb81790dfe025632d83be812700d4034861b02ee02544a080f10236049c04b839105fe0d9415784ef02520d144a4867511520ae40a9809301bd054e01a809501e205dc0be88d91282046c0938097072201a430d82ff025225241a28675115a1af454d88ab082600b452f85f90a0a0f5a094c035012a2504078811b024e025c1b282af09de05dc0bc836b077e0d9c53782fb02fa236419f80690c3605b432e83d708be04a40ed8647154600e42ae815310f6181441988650102105421a86671551054e0be81770a0a2362094c45f006e077c23b88730ced049e0be8177006a025407888d900d205e43b5876707ae2acc31d863d1546013c01c8b9e823705f40bb8035012a03c446c8233047e29bc1eb865d02fa05dc01a809501e2236411f83d700d205e411b81db0c7e2a8c01c863d12920d1431c862f067e250430d83b707621c9405b8675180a22b43c581fd09ba332c32982f90602175c0488a7719be1a2c14f409782ee00d404a80f1067e25040b681790762170c04b85a109ca13a427784ed155a2aac1578a9b0da219641df87970a161bec4fb86b10e95025e0bb8035012a03c44a080690c3605e404b82cd05b20b4453d82af14ee1b4c1df8119068a25244fb8675115a046c2c086d51559046e0be8177006a025407888d902da219422f84c707ad046603483b10b861acc08aca730e95025e0be8177006a025407888d9067e01a430d816d02f21ed43cb896d0fba1fa420988af012e045408c879d1292157411c863b09c20f5a08cc035012a03c40bb817d11b20cfc034861b0b3e19dc1eb8119068a1cfc05b865b0cba1d54554411982fa05dc01a809501e2236419f80690c3605e431e863b03b62a8c01b841703c104560b68095067e25b404b87b50826053c0be8177006a03c446c80690c3605e404080370072076c11c863f06de0f5a04bc17d02ee00d404a80f111b20cfc034861b02f2116422f823907ae18ec31f834503b600dc093409580d225cc0bd89a502520abc2778769012e046c0be88f902ee2a2401a806902da05e41d885c3012a2dec08a823f08be04645bf8377028e050c3a583bf04f61824387802d005e2bb42f98b68812b05dc544803502f2054c04a40e78d1a377204ac129055e1da404b80e7023605f447c80690c3605b40bc80950f2e099c4578b11006e2ffc027863b068a157c3a0409582f6269409482af09de1da4073811b02fa23e40bb8a89006a01a430d816d02f208dc1198b11163e025431f865d068a2dac1df855f0e8211642c489548253025c073811b02fa23e40bd89a5006a01a430d816d0ea609c45d384e116f617dc576802d1799025e073811b02fa23e40bd89a502ee2a2401a80690c3605b40bc839d059a0b64168807d055e2cf436983bf0b1204a435986b7068a2dd42af84e9012e1d040dd88ad006e00e44328b110472117c31f8b7a825305ec4d282d9055e0b3403e82d515da0e6c03483b10b8617dc3b88b7b0e960e341a240e782f6269403483b10b861a640948b7f0e96039c16682d900fa1dc415740e78b861a640bd89a50b92039c048809709722dd2073c17d11f2039c5888237023605ec4d2803502da09f42d685a709de193c15784dd0ea60e8213ec0690762170c34c812916fe1d2c304817d11f2039c5888037046e05ec4d285c90dde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc4ef407980fa00d4040802301ea05dc0bd817901ee246c16c84ef02fa23143b480690c3605b4381857b06d601e44f6855106821cfc45688af10ca1e5c22c845f046e277c4f4863f03b501e6011836b010215ec381807d006a03d40bb817b02f203dc48d82d902fa23143b4806902da01e42a789df0c76191c4f481db047e0cf425e407980d200d4040802301ea03dc016836b0af61c0c03e817702f605e448d84ef0ed205b424c402d82f205f40bb88c508b2117c4ef863b13d1008e0348973010200d403f80f30e66008c0348035010201fc079817902fa23240168a2f08be08fc03e873305b213bc30d8079028203741a687b0804705e40be8023119101e60be81791192117c11f80830c0a21ec282402d82fa05e4040803500fe03cc464857d00fa1ccc16c84ef0ed201a40bb816d015e00b44fa80930b62219403c8399115a025c5018237010a289431d809507a6048437e879d077e0dcc32e8a0e812f02bc0be817911921ccc16c84ef0c360edc1d8863d07a6066450b8183053e024404b80de810b05f40bc88c9046e00ec0428097805e17e45114095815e186c0bc863f0c76048439f83d28127020401a807f01e605e40be88c900fa1ccc16c876900d205dc22c8455144a289c31f8a030cb608dc1df83770126025a016c069006a020407980af02fa05e4464857d00fa1ccc16c84ef0ed205dc0b6809b08b211545128a270c760f4c01686fd012900b6079817902fa23240b687330afa02bc04d8459144a18ec1e9863f024200b411d861b012e1cfc0a188a905720372057c1790aa2153c1e9863b1449026e016823b016a16c403c8082812f05f40bc88c90c3605b42d48459144a18fc31d812107a61e5c457873e80ff05dc0be88d3006a01a40bc807f124208dc11981db14d618fc54084590cba025a03fc08102ee05e44ed855302fa234c03e80350e660b643b480690c3605b403f83bf0126025c22c845f08aa2a045458a830c7e18ec32f81db07a629ac1a4873f06ea24f204bc035010205dc0bc83bf012615ec4ed855300fa1ccc277876900d2186c0b683b10b8621944568675022a0f4a049c3b10b861bec3a588d680ff02040bb817913b6154c0be88d300fa00d439984ef0ed201a430d816d00fe19f40b88a8a80ff00d4040806902ee168c30d807f0cee19f4545407f82ee15e4541851102f2276c2a9861b0762170c439849b0cea0f4c3a5810d0cce01fa03ec081006a01a430d817d02ee05b40bc817b012603cc2a980f511a624d454680970bf617dc53f825115162484276876b0a0a21ec35e8865059a15ec184807c812f020401a809301e605dc07a8a5304e200d4040809301ea05ec0bb80f3126a05f4469802d04762a34034861b02f2094404b8085006600dc01c81db1502191c31a8a4b07a61b2c36786cd0d1a02dc4bf80d318bd025e0bb817d11a61724128817b126a00b411d82d50b861e6430282b910f61c4c33b8a85151617d453f84ed097e037a049c081006a01a430d817d02f2025c138809301361ccc46480d9015e117c22e8a2f0bea288a057c17d02f223244fa802d047602bc04140d982fa05e446489f5005a08ec16a817713b60edc30d816d076205040a3867d145e1dac28284e110f621f4109857501b2069c048817f04ee0a7c50b40af82fa05e446489f5005a08ec16a817713b615f42e4816d0b861e643028079057221ec33b8a2f0bea288c5ce84ed0b62037c2a68091097228a204dc081006a01a40bb817901ee274c04d867d13d1026e0bb817b02f200d404080f7123605f4462802d04760b54034861b08be141443d887d0c0a15d4042800b034d024e01a8081012e01a430d80930bf602bc0be81790e662324517809b144502be040803500d2186c0be817702f205ec07b88c5123627a44ee809b847e117c28284ed005e21ec30287f1010a00341ef409782ee05e444780f713d5024e0bc80930bee28c2049c081006a05dc0bc80f70bee27aa040c03502fa05e40498a2d119a020411d823f13fa0f5c08d80690126020401a8179145a05f4466823f07ae026c0578345046e281c31f8a390ab6116431c862f047627f41198a1507360e7c0bb89e702f624a430d816d075213bc04b80dd016202cc0a28a1f10ca1fdc4568199024e286a04bc093010202bc1a2817902fa233411b8a0700d200d4516823f07ae18fc51c855b08b20e5c1cf817713ce186c0b687ad0572126c3e4873f0b0e025c51e40b5828205240c280dc813705e40be88cd047627f40bd8929005e17e451b408182ee05e404989e702f624a40be88cd145a00d403483b70762020405a814100a6015450a8a3d0cce04a41ca833d05e20cec5038a1b0c66046415784ef0296037406d802d005e02444fe8a3703060a7c04d85f2829705e404980b502ee279c0be88cd00a6285402a8a3d0cce28b401a83bf02a605241b482790f5504a60bb8179006a024c04080b513ce05f44668053142a015451e8667077e1d940a98149028228b41b4817b125205b40a5814f055e04a425e414f89de0b64164414b82a605e4049817713ce05f446680b5006a05240408a2d06d205ec494806902da00b401789fd146e17ec157876905b21e6c13f8f4d105e052c3048757029e0efa0a9c0810762170c0a940b581020ec42e180b502a71bec138874a816b05e4049817b1252) (ReplayFast.packedGroup 6 0x1a142a8454f8922153a2a8c6f10d89126e0fd82f790861544424423583d6139a034c2ab04ba0c140344151852e139c0c681d10c5a1cb42fd8150842b154c2ad40bb8cc21b72034c2ab04ba096417882f704de06340c781a303a2065c80986290c5a08d439e88a309361e3c03480bb0429160e0f5818e8afb1a142bdc6f10db915e630b81ce8aeb14641f740958de2063c36280950d81159e0a983350a4e0ff22afc615192515760c6899d0539156e30985c08ab315bc21645578b82154e0f58a0a8aa31f8c3f6881a8a9f145c397830714b113862ee84e08847176c78040f9822603e21c6c423071915360eb81be8a93125c73f45478bb2176c7ec4425884a0972288c3a70405143e0e888308a1714f4200450585563d8a1afc35f0e4513b61a685310a4a0dca1a6c403069a10021c0c381046113a60a08c2a89cb0c147c444e18bb63ca226ec5db1f0d133628a8fe2898f102c22e416786fa059a25fc807079a0fc225ec5b502d512de2618806896b075c18083d1055a3faa24cc433107511de18181c288bf08a44ad445d8a2a1e9c22dc491130911660ec81c088ab124423c44439bda0034782443b86ba073221cc49309223a0a212c0ff0f7e200220bc0130022397a20ac53d0805104e1808f0488133e0477883011f410f7e155825c87af0c1444143d38a123fe21e8c30103810efe06a80be87431bd44d882c6873f3fa409c439d8fda22821cdcdad002234f21ccc32703990e5e261883a872b00140078d3a8727174c54a43918b6616f426d438f83ca07321c6c42506690dde2c6894686eb04ac054437382a60cd421d83fe86e312bc499436f8b7e15a4275436b86fe19c21b4c44507fd0d9e2e985d1063209b41c081ce86cb0c341ab81cc86b3100c1ff858b0ac6150a1a6c44302a50136023885f00990d261ab8202868b0b9427c8c4281fb044c07e4341869e0b2a17ac35906ae0bd41d7835906ae0234023433f8362068219ec2bf03410cee2898a4e867311b421343158e5e1c2a130c5d304c10c2e1c0803086131d6c4984237802608da17fc6f30dea310a17dc5c505f3109c27542f5809a11b402342ed86f2079a0a9c41b02a50b8638b83550e950b562018a6d0f490b463ad872082cb16440b242b9890e0ae424542cd870e05aa164c17b02f2029a122c24501190ae62b084b8855f132c19a427f8d0211a4301427d8aca1d1a13dc1090a8909e6111899684ef07fc0fb81e684e31d4436f42678ff21a9a130c75b0dbd094628a83ee847f174c37086df09f2165426d423b8a12051e3ad814684730afc13442379c6a1244719423389fe029a109c5610ad210020f0c3e10d0202dc62182ed0c05077e28a83f083b717441f185eb066a163c33441bb887a106c1ff41a7899a121a06fc53701be20ac201419981ba020c17080d882db05b412c413984e604e20c2c32504d505ce25b85bd096905c60e8897a82db0a8437041478246051a0abc6f50dbd051e2e985d1028e1002041c1ef0105054e20f8334829f150c011414b84e6052618285171ff1051e20f898c8287250c257413d9886311c094c4f907b1049e222836282431a0c811411b83ca086c0e541198eca20da08ac5e3114904361bd89a0806b0d4401a402d89de00b207bc1ed14c103d630385b881d717744ba40df8c2a173a06ec68d0c5503663468784816f05ec07540b587021fda027c5e1009d02be1ae813c813717844f840978c32073a04ac35f012715ac3a640858cfa17fa041c617062902061d383b5058d01fe2a485b30a8d01f634882c104d101e6120823080d305cc168896c809f07f40c540358e3e071c197402d85b21bb2011c17702f201a430d80350102008c07a80f700f20efc042802d0b3e168c2bc89e1009e27b41a0873f1156104c0bc817d02ee231432d836f13d1013e0bb8179006a01e41df8081004603dc07a8069010a00b428785a30b3e01f40bd891b05b205f446287690c3605b403f86090e1e04342eb89df0c86076c027803b17ea10544c4883517ca0bec041407f8762170c03f40858762170c37d858300ff25cc3a5402d82ee05e401a8079077e01f4040802301ea05ec07b891b09de05f4462876900d2186c0b6807f071e0d9c4eb8093005a27b439f88ad10ca117c32e89e8805b01a403e8769006a020401180f501ee05dc0bd8179123613bc03f838f00f20efc04980950fea0bec1c9817d118a186c0b6802d0f96104c04b89df013602140ed409b8076077a04bc02d0c3605dc0bc8096812705dc0bc83b10b8615442a7854d13da277c4f18631021a1ae43a5407f82ee05e401a807d0102008c07a817b01ee246c277817d118a1da4034861b00fe21f404981db067a08dc04a85a90aa2153c4f689df012f18ec33b89e8812b22bc30d817702da05e42d8873f005a27b2049c17902fa05dc462816d012616c422c845f13be18fc4f4409382ee05e4049407f80fa00d4040802301ea05dc0bd817901ee246c16c817d118a1da4034816d0106076c03f80938aa2153c4f6864713bd01fe01a817902ee020401180f702da01f43b480f502fa23140bd891b05b2020c0ed84ef00d2186c03f89ed010b18f40b889e881070cf411b879680ff01f401a8081004603d40bb817b02f203dc48d82d909de05f4462876900d2186c0b683410e7e1e5c456823f046e21944f481db08b2)) (q (ReplayFast.packedGroup 6 0x3fc6bd434b975a340c07f8d2284af1b1437c86f7188602aa05ac069000e179405a8257069617746c28d7d05ee12da1cdc30104b61ff43f183d08697179400984c31df63bd425b88110602210c41d8eff0fc610bc2d881c284af095c138c6110a95095e05a80690bca001c0098d7d1b1635a40a8c15108a903e605e80d501f102d603485e5000e0044009800d04ae09c405a8d0d046a34d205ac6f10d0a176c05882551df637ac25b814910863c0c41384cd1dfe1d6c4ad8085016a1b7a138c5e5000e004c00682710bba36146868d8b098e155c3068d8884e33c0477d8deb098e0e5c2198eff08be38b212bc0690bca05be0038013001a18640b740f984de095c07c80a684a311bc27a83e482df35a42ee858482db185443741518bba0bda0a5c5dd0aad04e66bc8d1b179a03fe2ee85c081730bdc22d40b38bba213a034c14b016601a405c8013000e007c37885db01fe102c26685a710460e6c6b8848d1e2a054407540ff81ce36f205cc0690166052c003801f01ce36f42638dbe80d302cc346814b0026001c03485db0de202e407f840b099a169c414848d1fd221142a8816d100d03fe3468ddd1b1102e62ed868d055603fc28a82ab01721d0c4068d7681ff102c26685a7105212347f488890aa102e62ed862f0c861234137894a80d3001c00980b3029601a405c85dd0bb2108c2638efe81731a341698d8b098e116c7fa80b9124635a205ccddd1e8901a6003801300d217742ec80b9098e35da05cc5dd1af101a615580070d1a0b4c03484c708b621243f6825d060237746cc40698556001c0098ddd1b96102c26685a7104a208c414848f11321f4478a8fe904ba0c040348f0c816704e400f814b0026004400380b30172176c0a4816f01fe36320b7c1490d0a176c28a847b091a15446bd82971a8d03fe155884310921f8c41387ed04ba0bbc26680fe8293176c28a82708167052c0038013098e116c42188490fc61fb40598d8d02920aac12e82ef01fd05262ee85d91e7103fe003800d1af63474323878b1b9902ce22d88490fda0c141ef80b28173001c6e7800d0a2a0c1405c83c704a220a43de8fe9108a03fc315825c817302e40a485a7069609bc20582ab0c75051662185bd027504e60a58515002604e40c880071b820c1405984e10d3e1962059c515060a124422d845d14b202e40a48c2b107e0f143b3869d069605bc0a280b309e2179c20341398a2a001c09c85db1b8209c6138848d0b1104e600686590922131c22d88490fda141412e8259060a09bc09c8fdb0136387a282c0b1055614147b386ab1df116262ed83050ccd052e0a585890026022c2ee8679800e35ca2c4c589139619dc33c464f8c9e0b1a33cc0130bba13b630a800d000e342c5db84ec8cef133c37980d88c9f0b743014589939617742a3c013046f001c6b8414b829608dc1d0c0071b8908de308854b046e007c1d0849109390e8622280ef0c220e842c488490a8e0c040038d9c8b13111423d85090f6d151e3f6825d055613760038d8c893b001c6e743a188ea130454983590a1210141ec847b07b6213441f4237800e37020a5c49d0bba176c11b8699003e052a11bc5d90bb617741d0801f046d0e862e983050a2e02c412a86790d6619dc0fd89d10556124425d825d0a8e13843fe858911361c3426e87510dca0e8436e449d860a145c24e864f0d3f1a7c138c6f10d0a0c1428b81fb0292210c424826f11361fb4321825d0e5a0a8413887088d3f1234333464f8d3e007c32784910d6b001c6e1464f860a07ec27488490fda0974155864e8297052c24880131e61052e00c814a8d3f0c147e88699092207ec0a4884904de1fb412e891f055606b47af449d8c22127434f801f00321ad424886bb0556194235dc3050a2e097440087bf000e03fc0a08d2c8d6b0c140fd84e910921fb412e82ab0d63001c692423780320c1428b814b046e050407f87bb0ca61ff41ef46ad800e35e20a5c30503f613a442487ed04ba0aac716814b1c751a7e34f8679035a1ab40a4826f123d1a7e18285170d3e1ac435986ad03f51ace05888431092226c3f6825d0556141418a8f648d631aac356c4910cb11aae18281fb0292212413787ed01360974155800d1c011a7e1828677055609744008ff503f612440098f288d37001c6bd46999e46052c7e8423788ea08da33cc0170cb212440a584e91c6119de77c814b1ec919d60a082ab084913a6182851709d1199e34285510c5e09bc396825b0cc30e743854659800e36fa329c4910ca3001c6c540b98a2e0c140fd88490fda097405c8c2a8c9f006471c4647800e206c6ce41399ece3cac09c8fdc8c871a144fc450b8c2a142a20ac6150829190627986e08c7b06340c781ab139d18ee7038f0101363dba31bc44b01e918ce308849c8c63182c2a5462f8d0a1bc435f45058a0a3afa315c0b913a118a60068df08c471a4442c461f8c0e19422f9c60d0be518160fe84e68bf7093c04645f383e2108432645cf8d0e37722dcc5871976079a2d8c20901e916be2068e048b5b1504011444f83fa113a2d4c14101fd169e28a887904a1168e2008023083a0cd22d0c6d70cd1052e248814a82db12ec137816c829f0ea42e183b10662053a2cfc275029116563078ffc8b13075c410458783d2216a2c2cbb90b8234321fec5bf0b6e11a42a183fc8aa7) (ReplayFast.packedGroup 6 0x1aae0bb81791426014c4f0420187620eec35586cd0d8a080435e85ad0d261aea35ec2010d9a1af4362c5bb0762170c1d486c48d9f181c7e646cd8d9a080434886cf0da7181c4ac46cf87620eec35546cd8d9a080411d85bb0762170c1d4832f0a7e008a2d6c5bb0762170c1d485ac8d9b05dc0bc83b10752083c4b046c58666151401146bd8d2a1aee30489588d670aac49246ab94ae081213dc5bb02ee05e41d885c307520cbc13d80228ccf20140df420187760ec410182010cce0b3a34ec3b10776259c10145ad865a16b234cc5e51789190e2e685c312f2109a2d1c5a30b9a170c4d9800700262eda168c68d05a118d614b82c88a3b05f40bb851c8b47190c1d883bb040a18d410085c30b9a10a44ac86910d1e1a342e485bb02ee05e41d885cd0b860ea419785a30212150a32cc011001a2f4a321c6430d39191e01185c90b7605dc1d885cd0752191a321c64303fa295c32c86ab02f205ec4b182c901521a640c384810bad1aae34e86a98b9205e42e1817b059202a414b84ae8d3f17743e0469d800e00445d846598b9216ec0bb83b10b9a0ea41fb86150cb1147628e869d11ce016446a469d82fa05dc38d46438d3a0ec41dd82030842190a34ec5cd0b860f9c213842903e218d432285d707ce199e33385bb02ee05e41d885c307521a6434e8693065e09ea34ec5bb02ee05e42e185410a7e1c7408446998b9216ec0bb83b10b9a0ea401181330659199e2e485bb02ee0ec42e685c307521a5434b853f0cb3008c323c1330665190e0098c908c77038c25580a88c5f0dfc199462b83560a040c685d304d10d3627f80d286830afc1a0834c86971d244de834b0e9915ce27c84ff090d08e63488238827715cc1b0874f0e96026c409813a86230c443bc45e78bb218022d2c2491289167e79a80fa894b097c2af80a5021d0d2e25284ec85db0b6c176430b85b60d2c18585a4872712542cf43658ba20d941c942b5856a0a0c13445cb8bb612a42a945c1814e02ac2b6813a8b631a2c13545a78ac2163c19a41af843a06bc0d04103844e040a2c4c5890b43168428a85171f8916867e585191f7d16267788eef0a263bb22c2c613132a19aa2c0c5811da63b442898ece8b03383428c85171e59157e34b84888933084c24c455b8c32072a076c76f09ae0b0403e80ed01a5141e283807e8aa31a4415f86e48a9f1a5418487788a933104060443b88760422283c5430ac62a4a282c109070609b2145c1a90515140e34b826889eb15cc09d428b83c60a2c2e8818a89e31a44427428b83c6085c0e541158d160a2c134811504d513b6344848889d31bc4342819f03361b7c32e811689b306b448f44cd8092119c03284ea893313cc16a42d18c1e0b42247c56109e6162c19a43f58a261c121edc32f07930df40854373860a3d1a178c4910a91049e09480b1091e004c0088007024e11141ff840508061424003801308ea0bc40778373092211ec41f881d07920f6c1ec83590abe177426784ec86e70fac5e6837285e300cc20382f0824f11142018509024e35b45de8d391b4e17744da808b0ab636a46d58d8f09221cbc2a788470932356a1f5c5db07e90dce222840307d606ec34885d703b60f6426784d906e5123e094800d0026001c6888d0b080f1a4449c41298c2204a426680070022003403480b10322179468a80211a7a357c22585dd136a10542018215091e36fc6e0850909e2364a11dc5dd011504a600c8445099a001c00682ab00d2101c27481290476348410685dd0f26022c1818d66847701a40068011000e13342228407055613a409484030a1206ec00c8415055602c42ee823b041a1e4c49283030366351c046812b1baa123a11dc5dd1a3e34bc11d848f09e30c0c248826f1ff104a65dd8d590292133c37983e3128604a428344e98032343c68185dd196e08340208d1c880f11142608a930ac6101c270c5dd0429101e5d585dd01ee101a266c5e5000e004c00680691ae21114178c40307fe23c46858d55176e14cc1788152896f0a5c03a449984de123e095818d08c7200c3bd80a688bf01b4088442382560132203c55b0bae10b423483fd88d616841ec41198b0204621efc46307f90f462e986a883c317140f043c580320bd206fc61501bd0e662ed8642872f176c31742798c2609e21a6c68f04710d2e30b8398810b176404241bb8c2206ea19bc2e3036d0bc609582a3928604a40544233825608cc4014149829214cc1a641298a0604a2138c3e3066d08ee2a58d2c843704ac084415185ca0a6a0a4c34d0a4e0dca09cc20d0f25040e10d81e681ff1d0c39040f9844615e205ac433072d01a600380110026003405a8069098603e408181390bba06b40c68017011603fc14b8d3f0292351a09ccd731076005c2198d228207130c08185dd035a171c00b8d170932340a081cd731a1612dc4218827099a172c6bb40f984e203e405a800d0026005c00380ff139617746bc8d6b1a46342c2488301028208ec61540ff800e004c03484c301fe05041eb8d9d1b9e05446bd40ff800e004c0348d2d1a4e054469140f980d2130c05a800d0026005c00380110c32152c09c849108aa2104421883f109222643dd87d70fda0d2c0a084e9018202f415180ff0d1a26dc6ee8d331aee03e412d86a70d4a0bbc178872d0e6e13bc08187290a1203ea07fcbd11a3a))) (q (q (ReplayFast.packedGroup 6 0x8c1de414f80460eaa077c023066903b601181e6811f124444940598bca3c1a02bc0230ac20cd42d3858d0dba17bc1ec405580461a3c2018a6d0916111c157403f8086023a01cc51307dd00de34783b8805718447e640278cfa192a011c037004e00e401f85c30b9a0164216802b004625740a740238cb2008a01fc02700b217342e186150c1618641fb8647085900e602c80230b4617342e18039141610b201cc02700b210842ec860b14963f343478054806f00dc011402780b2008c2e185cd006e10a2011c0590b9a170c01f802302fa05e414f80568047009c284802307620ea40778beb01da00e2077c059084229440778ccf12c60772077c0270a12008c1d883a904aa00e601c832c807f0b24214402786e22fac13d8ce500b205f40bc803f182e009c637802b0402011a013c0ef06e22fac02c80270282075461d82c906e22fac02c842119ce014413d8ce5004e05f40bb81790762170c0bd80a9095233ac3a78bc1004a0b0446d85370e5e33ba169c69709520a34363403f8032338400b803e84f70dc402c8beb04f60b2650582018c86080213dc27b17d50b0660b802702fa05dc6378141004a236213dc17d02f209ec14fc6a3191600145e0427b80b2108423a8a510d52077661d81d580062f020a6c695059d03c63498ddc81db00240058c3b12c6322a068c61106d1016602c80d1000e00dc5d540d1801a01660be81790092015e1b88bea80a7088c4d64037806e2822013c02702fa05e40298bd90092282c2d18c5680a7009c0008bb2807305dc0bc8059021500de2d18a0a805714e41694029864e1a5430b83eb1bba153a013c029004e007434c4029804e006c5dc40278072034400d8037076e05f41dd817b000200140148003004e00ac45e805312c606da01cc0d1007203b402b896301e1015e00e814d0072015a0a6c0ed007200dc0be81790d4603c600e8005191d03b601c801d1789015e5f88009187d014e0be817917a61a8c614403f8bca32a201cc0d1006e25c40bb817b05821a44069826d09760c9c01c881f108a014c5da803f13a22f42029c17701a203b401b83b702fa05e41d883bb0752014c0008005125e1a8c64a405382ee03440bd82c101a612ec01b869104da0c9c01c881f108a014c01b80d112e205f40bc8001000a2f6c3518c6080a705f40bc89d10002001460286a3193900e62dd85c3006e03444b8817701da0b04348826d064e150c0bd80d30976005400d83cf0bca10bc26080f0806f006c01b805704020074505814c806f005401981dd00ae080401c802305de05f42e685c307760ea4214801b046209ec01b842f053e075465f8cab178e014c64841d5881a075214fc17d197232a45e08c8b00a7083402941d587760edc0db817d03aa320c5db8c85041a01dc47441d5876e05f41d883bb075207542d58bbb034a01dc46e41d583aa375a13dc3bb076e06dc2e185cd006610a41008bad181a303c6098c1b182e07540d2840d1571077602b8039004605dc0bc83b10752042c19686c5023b177426240578072008c0bb817907620ea402b810b06661a5430a840112720b3c5288a4a80af00e4011817702f20ec41d4810b065900e600a80d1023a00e2029c07703aa237a01cc0d10036077403e801d0d7a17242e683e507760ea411880390d22014c1fc85d70b920edc1d885c30a9617742578933053d014e1d883bb0a3a0f7402983ff006e182c102405387ee292a01cc1790b9a13ac505869d07ee061c7e6403782fa05dc0bc80390eb2014c58680371421014e02980571541077606885bb02ee05e42e1827b0a82077429f427b81a204760bb80ec80b314e429e805881a3034400e8cd300362532078c6d919550346078817702f6034426b80d281a30f4c078801d0b9a17241f280d10ede1a3c13d82b90a961bc408e86550db909ee3478255076e0ec425482c9053617742eb861104aa213c13d43d381e209541db8179076205ec34983d3015212a4164829b0bba146a1e9c0f10ede17242e1888b09710dc60008bc085a705dc0bc810a81e303c41b8801b149103c631a814f05a6006c355863506e209542e483b70762170c259829d0b5a125413a83d301e228822d6cbb10bba001461442d380361aac31a8371076e05dc0bc83b107760ea4169810902160bbc28485ad05920f4c2f2877487a709d41e945ad84aa0edc0bc83b102f609bc14e89c51ff10b4e12a805580aa0b4c4e585ac8d5718d41b8801b14a918d631a817702f21a14084810b0d561c7c28046ab82ee05e431a810b04aa16ec2e180590a7e18642a5463584aa176c02a89cb194616b21b8c01d06e230fc0018bc486e300741b88635191e004c6704371829e0dc400e8c3e86e31aac37783710dda0f4e0bb8179092a042408582ef07a51aae355801d18e11aae1b886ab0ddf09d4376c01d19ed1aae12a83b1076e0a742e185c9096603c4249849519d503c60bb8179143229d407980f11ff10dc600e8cf2829f17242e1837080b3293402ac5bb029d00fe26b8bc8807719542fe403982fa05dc3558039007600fc468805911bd00ee0be817702f2231c02c88c4807305dc0bc803b00aa00e44ea46ab8dda00e435546ed82fa05e4471803f11950f761db83b107760ea45d58bf107ba27ca35dc68d0d751bae0d681a08db310cc60746cd880a260235eca351831) (ReplayFast.packedGroup 6 0xf3c00f8d71017a09bc0cf8d6d1a9202846ba80171a4612a421c8621097616ac1a285091aaa02a40a081130b3e0302050c007002602ec1e780690986355412c812b0ff6028444c83be833f0afc00d8013010a001c05d80bd051a35e41438283003e35c46a4869104da0bbc00b8d23063a06bc6bd80ed07d60c6c3b08d550c3a050431a8d771aea1cbc22741778282405205ec239010a004c00380bd1aaa35b400d80171a92348c03481411aea1a3c15c84bb091614240bb8d7b060a11542124177802602140038d6d017602f46aa801b1a9201a46ba82b909761a3c2458487094605dc1a1819f0d02131215cc2b908ab0a841a1c085000e004c6b680bd1aaa006c6a480691aea02ec1e780171a461a3c0a082cf0b9635dc6bc83431af61cbc182844f854a142428c851d1ae50d0e0d7859504c217a417f86f50ebe1b0c07642b9810a001c0098d6d017a355400d8d49002e348c0a080c111321fec12e80f985de0c141808d7b01f235aa05ec013010a02ec1e7812b1006029c05e801b112e0bfc16f823f80361a3c15c847f0dc102f60098085079e02ec40180070256029c27f80d5091a007c6b88d750036005c6a4889705fe02dc2618479074a0ed41d682df1082013444c80bd027e042408581a1047e00d40e28cb7065d095e65d8256810b02ec04281d389b20a3c0e942b98d1e122c26985b884230fbc1088314855f162c2a242ad86f20e0c084429f87d60e1c0844257855e088614980ec83a7266c0d685c303ea08ac0d041318bc60a5c254868904ad021600f81310036021405d8007001a177426c899b04de0a240e88d11037e165468e41bf8606233a042c007001a341c68a81b9017634640cd8d1109b2266c0d6826f052e0a4c68d8455092220fc42487d70fda1a9412c86e7054202143be81a083370a2426c4131800e00340988d0f13360a2c05d819b0442177414f419b83d20a2c0ab80ed05861baa0abc1ab056e0682098c1311336170c37541318176266c0cd85dd123e32ec115803081770044003894f0cb202ec0e98d37026234f42ee899b03a2170c00d86eb1a62082427481bf1a8a1f9c7fa84550c1a1a3c3e0822b0cc6055c0fa4131803e02ea08cc607026102ee05d823b129d02ee00880071a8e02ec4a78d3502320ab432c81fd0bba1a242f285d71a7a135404a86f10af6060c32a85fe81770044003894f1a6a04642ee85e51a7a135434782b9090e175c27e80bb12850ab64a785dd000e00440e98d37023234d44a7818f04de179469e868f09aa006468f82ad0916121c69c856100461a642e484b883a7184c32c814b129d04660038011129e046469b85dd0cb208544a741318bc20d8c21081fd1382112c364864c8233183400880071a6a1a8469c81191a7e04a4698801d0bca34f208cc94f0cb2001c00881191a8617840fe809b0bca34f4227867d0c0e192c4ae86bb078a1d2a08cc40b0022001c3508d39129e2ebc2f28d3d0bba00640458d1f1a8e08341818513055a22543c981310eee0d0c0e981188d43253c0038011004635142ee869112d200ac0458d431a7e351c2058513011d1a7607681f50366062a34cc18b1346063c14282bd036603b232cc659002200340038d048cb3196469d80011bb1196600480031a25191e3068db10c57000c747460d8022001c6a042b1856218aa193c695064d0ace159828304c913d634784d5057104161a9810509e901ee306807a85830d3c16046418b1a1184077417b86f2063c0c682dd02f5172627e864081b313f406c42ad8606096c1568fec826326040e083c702610c9e193826b0b9209b22f9c95b0be6197c1b146438d1e1224243851f099603ba31ec4a3034d18d60a084c3110517be2cb859b14c9173612181b7074a08c22e4c2db012e26244d8803085770aec18c82648493161c0c6818f049203b22e1c2b7058607d22ddc9a3020626b22dcc017025616ac23f85ad8216103408745ab8256150440145a7875e0ed414d45a38a7a26aa196c5d30a720cb42454567811201222a7c523116515061a280a8865b174c2e88539065a122227cc4f90151133609584cc8a5b14dc244451d8c220156200868f0a5a015228dc26b14c600c2185c695048e0c2c0c244c58eb6183c33544b38196212a24cc2e9036d123e00a82fe88770de40bd44398d1212a424342d78d960b5a214cfbd06063dda206c37d02d5100e2b4846901dd00fe236803e87f31a3c269848a87d70d3c1bd80ec87bb3fa4422878104b611ec350870a87a719f40de43cf800e003468543bd88fe1b1a1ddc44101dd0bc61788f7b092a39e21dbc4391efd04c609887e6876337bc2058df2875717946f84299875e0ed414c43a982160d4c197438d864a09b21bbc313087505d6346860f02e90dc6243837709150da61d682e30b81028605380a904de123405043358866266208ac1bb0a4a03ba011c0230229040e0118102865b008c24c42d580460b52185c02306150bb601185a68593008c24742c180460bb2138c02304e105260118148855f008c31e429f804616e213dc023071909de011856681bf008c06f41538046054a0edc02303b5066601181988433008c13b4201804625da0fac023139d079e01181f481ef008c07b41dd804608620eac023137105f6011898a82f7008c4c34179804626a2086c023021900c6011803082ef)) (q (ReplayFast.packedGroup 6 0x18441ff856301a20bcc18c8542805f02bc06885d0805b0b5c222861107fe158c05780d1005a16dc21684e10ba100b61798611088a0ffc2b1801f01a2150c13883d9005a361c0008e03099e0522016c4450c220ffc13883d905e60b5c3b68563003a02bc0688019017e3b1c7148d531d86152c2678ec502a603bc331872f1bca11ac0f0802f00ee19a424b88c30da200b448b40bf888a18441ff827105e6158c068854305ae142422283d9015e034406d80bf01ab001c6d240bf8f5211141ec84bb015e034415580bf01aa001c006864706ea346206dc4450c220ffc00e80d105e600643ea880101b60aac12e825905de09bc4c4809704820824166819706ee04240d18045123e081a06dc89f1f623eb42a584cf1f5e03bc397846b0e0a1d4433440af815e089c06d844512861edc295847f0685036e22280db08aa1114308846907fd036e06d80f307c61022079c445003a18443c18ea505e63af400c848509820fec2af84ed09a2132442e80cf018204fc75d80ef1d721cbc2b8856f151e28cc0798b7e881314ac28f40db888a18441ec84c90f6e036c1ff4227815e060600e8eb6815f0b5c057413f883a106407740af815e0346222861107fe111426a83d90f6e14ac13840c18812030418383031dc903066198ede815f11143db801f0a123f1c17986110032391c7e58f57015e3dec06082ef1c8e3d5c7bd80b11f36229c6d887ef04de0604144862a81833fb43f28781018102c61818478815f03446d8801f1eae0bcc7e585310a123f1c30880b1027e0c647cd822705de02bc4c443198a66158c18c84f0844f0aac12e87fd1136030618a854b1f9102c62228db1003e3d5c29980b10032089c17783251f360aac12e87fb1132149406042279312025c113816b015f0424057812b0b8f000470b4531888a03442b1801f01620bcc308801906b205942a183d90b6e16d42c786710cd21a0c0ed85f91dde10b47e58db10a62171c0028f1a8a63391c0a080b104620e047bd83a506f60c1c621897e8a4b12ec35042f3888a18441ff82f30a4a14c4354867701dd1aae364866c8d5311ac81146a58d4a002c0008d6e8d4b37bc0028d128aa7154c6bf46a184e20f622e8c013000e35d22d8cf711c8208347a445539a96361c0348d56827b0b9409e41a58aa6367a0c0cf571ef636c478d8fc7034a075c3e7818085af11141e985b10bb218443db83ff12d209c416b45b1888a163c3db41ab8efa0814126866c835306a40d580ec89e70a342d8434d89e60d32193c18b031a074413781be86330b0c19385428303075c0c0403b8ba200ea0bec4f10446174c2e882bf067a301c13682e3063205f234cc287152d161613985848587174c2e883670585198e23680da8cab07bc4c9404380861ba2320c2df188506c60d885d10dea17fc2ea81570ec603aa215c6070bb210aa306c3b3138e112c53e82290ee626b42f4c03f00e5172e2e982df05ca09a20b3c04700920744366410180e600540b38101009116e62e985d111c9112622480ee8907128426584828b570c141838f110c463c12223c44701dd167e2a6878712c916160eb81be8af70c042d445539b6a36cc25a8d90882f105c056451f8a3e03ba2a0c4cf07b10bb627d82ec88df01fc19980cf06f2140a133c3030e5e099a21dc5dd017b0a2405e89ef180e10ec0c743e58de2176c08b860108de0f9214fc3a7053d015e2e98056868711141a141998236066208ac5310229141618d8504876f0edc27c452d8d2614b21e7c013079d085e10b85848a37176c2a9443b85ba10ea27cc5630c81100e27d840285c31594170411b8c26046a277c01710d9076e1f081da89d31bc434285db0d7e0d6c2a944bf89d2068203dc21700f512e62f28f7688f713cc27c4479855604e216cc7430d8100b616c802c847b0dec01840db8ac6162c077402d805a13bc11e80da88ab13541ec426784ce096a227c52f01dd113634b86e4861f1d6c31742c3864a254428d81cc825b04b41878108856f0b0c15b80ec882f1504243440d84e6099c7f540718b3601c4206410d8bc21e2c086895a87e7102c04743eb800e352a1eac41711623bda1dfc12b008d0ef63a183d487771a3c4b443b78b6a16f41f9402f970a2724017890e87070e0c07643919e163c342488f0485e30bc41db8f8e868b17742ca42a992760a240bd82a881ff1a1c30480fe86230a1c18840a78256029a1a1c61107b2100c1ff42b98d121c5c1de423f874a0eb4141832e833f1cb44228fe90c1e1a343ad82d10e461424177880f08f5044e2cb840c81f713341ff40f9889a0eea03ec28d00f902f614487ee81430a2403e4085810a004c00380bb0572005c691801b1a920f3c050812b1aaa050408980bd014a067c6b6868f0912142407d87bb0ffa09bc07c825a8143001c00980bb010a02f41e782b9002e0bd40cf801b06860a6c17280a90b4e01340e882e305ce35b4050826f034208fc6aa839b044635aa1a1c4a90a8210e215cc085000e004c0cf8d6d1aea006c6a480bb079e007c6b880bd04de01a46aa812b0986028400b81af1a4601340e882b91af60cd40df8d731ad61844111854b058b1ebc0d042b98d1a03743ad8391068a1b7c05486f30de212ba11cc5151fca3fd425f40a1858a02f416d82a1002602140cf83cf002e028417a829a8143021400980070176) (ReplayFast.packedGroup 6 0x1a1404a42af8bb60aba128c01f04a10a7e1d2829e85930ba41b440578592015a221c4830885089e05d8226844b14e411243cf879e1a921dec0c70c810b4e30483bc8223176c16940cb8222032a15ac691056904860bf8120812b177404a42c38c260b0c2eb448581de148c242856d0b590be62db82f88a4b1a54292457d8eba15f22d1c53502c2042a2cfc0191f6d143e00c8e128243179400280130a1e04822a0c0191eed143e00c8dac873f00647dd439580323ed207ac0f50a1e10aa184c5e51d2d04862a085e5061204840458005002617642ed8dad1b6a36cc00e84c91a9e0e7c3f24121800a004c09083fd1b5a004c2cf86a5003a15641ca459f800a004c6c84599803a3b022b7c01d0ab30cac2ac806e822704ac29d8937041e202c06681128acb17947c1455f8bca3ed2184c3090abd156640585590435157e00280131b3d156629a82cc8a9b14d4425454390062a44053435f8c1e1a343ad835f0a850c260a686950c1e04841fe83290612204a090c005024211360098d288573188421c85db09e60a3415c41218bca0484272844d0026001434986a51b5a03c400e8d4f0ab2364430b80830a0213542a685428ab303c46d9820d0b3e10bc2ca857703b7076c22a40d98d26135427a80d9090d15361908198889b1a4c22641218242150600980051a5104860908503800a06960098db0824317940908541034a21dc002800b0026367c28a860f10de039c00e8d131a9e020c0a082ab0a06150a2a2c1031cd603b22a1c75b0d1a183c0ba87230aca1d3a0d2c1210c1e21bc00280130d1a37740d24541800a004c2678dae8243133c0148013000a36bc28a8695001e05342a0801d1b22083469d8db31a9e0c4415a84d10242167a2a0c695001e004c7dc8f771d1608340eb8311056a1344333812181da10bc090453183ca03b2184c88b06111496498826a8a43007475a451f9cce004478b450b80263dda22fc50b0b4601140c44401802a1832088c53d082a0ca422f40cb8a7a105430a80cb0d2a0ca408885990e55044612383291096044216ac02d1eed032e29e82470652032c08841159e2e01a475440dd8c2a022c06e826109ee0454200841f05a9146e78e800d1be9133e2f284ce8a0f001c6b644cf899e141c2678007005a35c2283c02d1e2d140e177842489db003c73c44e580260e52268c69514b5133e2f2802d10ed1326106854c892f0aac75944838026002c7044355845226b2157c2d30c4213cc157835513790abe169862108721d141574479800e358a226c521116511263448500888f10142154445838210fe4af8314887b046c076441d8d1e16f42da854509050d9e34782ce86cb046c1b2836701d908b6347822c87fb0ff420cc013000a35721fececb000e35521cbc5db196e12a43108715072d0aee345812484930a2415d824887330eb444b40938a36024c1cc43fb9ac2001c77643df8b1e1c644a34169851205a21e1c67b120e11342c7875b128d09460d683e481d706b42ff825101d505ee375823d133505a6281817b02d10ea6250824286b31004536855886870ea40884319874e0ebc19742f3869e0cba16bc7a102c503a62b980e884e31a3c36e82ed2021091632f83c284871a3c321852b091108961128554848310f4223409386aa024a109c30504b5081e21f8448840b158c2b48484827b11b412240bf817e3dcc2728ee0817f04f405f83071f4904f677383031de503ce1ab8204817f0c141808f88815f03bc109864280b71a24092402d803a0b5c07980bf088a130400f805b005a04f4057800d000e081c2708d110252343209ec02d01e6111405f84c11526158c00f805b0b6e10b4270813d040f004c0038d69025235b209ec0bf088a130454985630b160f640ed802a81e7016c0798127801a001c68340f3817e016c27080db8026001c6a440bf8c22007c02d813d005a001c6a681271af9016e02d8445017e00b423a80db0f6d016e05f802d08ea0bcc22286110032130428383590a12163c1ec80f30ce219a42f585f509c2081c02d82319a9e001475342079a520014717405b840e1384104805b046200147904231846200142d5405b8462050402d4231800a3b2a02dc5a9004a016a103cd5d1b6e050431186e31b3e0a841828424817f111430887b707fe149c05f82d7085a11ac234866907b21b5c2eb85dd0d4904f609e8207017f111430887b7017e0ffa113ce27000634a2103c4450f6e06e4016847501b504f622287b7005a11d417984450c2204f41ac80f2827b06e42228611003214cc293801f07fe0b5c138842d07b211ac33686690ec21b44118824304fd02a6056813d0151068e00680071a0503ce016847505e6111430883d907be1edc1ff856305ae10b2016c445005a1eda068c26d069e09a2016c0d1088a18441ff8563005a250c2a584ae805b0b5c01680f3034507862e986008347111430883ff0ac6007c068801901b614cc05f8271085a0f64235866d0cd21734368827e81e70b5c01686110bba03cc2eb41979d863f7c72b8f6b1f5a02c47c640f3888a18441ff856301a2036c29980bf04e20ff421640db888a18441ff8563003e0bcc00c83590a860f642c786710cd21a0c2fa83810dc502fe22286110a6605241388540805f1774015402d85ae111430883ff0ac600b405785b7005e138421640af888a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef4807805f0af60bbc1048f0506be0722073c75b0d260abc24440dd81be02d603880b5010a3c6a05ac0850cb601c406e8f19086602d41fe80e711160f3c24380711e3e04ac4c78f051e3a048c4118829105a3c540cf877f02da10144bd81d110aa0d7a0b6c6250c5a19cc0e885010989048e1f883ed0a12101409182d109d616fc3a740b5816a051e00d8ea681bb02140b680dd1d9614f4307868d196e051c1688ddd06b103760ba8f05060205b430783cf196e006c06e8147107a0a8428483e082eb088c1e782790af2046c190833e82470c5c0ba4071889a141c00280130246196c03883cf09ca006c089812b090a105c2b88db5084609cc0e881bf1b2207c427781ef1b6636bc0a8872f08661234353840d11020bbc7f28867101501c600280130246196c27285030b7236bc2be83d3086601c21e9c5970cb501c63ad801b079e04ac11884c313221424405810b07a601c430e457d8cb6004c00281230a0616e46d7843309ca15f42cbc485066a130c2d4457d80360f3c095823109862644284880b021616b416883170b66165c2be874e8b730f3c272812b000a004c00d861101f610846d98347090a16bc2a58d910b0a36d21ccc31704050d8633e86070856192c482887506c20e622d7c2230c2609e408d81cf063e0cfa2b5c11b067f0adc19f80ec89d31bc434486bf09d20d2a196c32d0771140610e8422855f0b442b585b88247048c2834261855e0152091c419089a004c130865b02460f5c18085010b5e139409a86210866142480781410b5116be00280130a0604d400d80b51a9d140600280130a0236d425a83671b65140618080050026140c09a8db50b5e3faa091c3d70246140415c83ce8a03048c180801302da140c24286350b51048e00280130a020c040028013079e36d46d981231fd6142440087bf0af616a600d82308a0312d46da43d7802616a21c4c6110a01098622680050026006c32d838907fa0f5c1e782311b5e05042198613044609e408d87c1039e0adc17781a1201e17c428c826109090f5e32d838907fa0014009801b046236bc05a8db0871318641eb80df044609e40e7833186620e244d8866b034217b43e043d788320014009801b0cb60f3c1188db10282130c1eb84850106046c15b80dc8cd335c40038f168cc335ac0038f04885b0f24405415186ea0544401422d89de08b421644178d1212a420b4171880a05c22f7c0cd0256042c2f785ac8be7080c1a483988ae30ed42d388968aab19847f544ef8c32155429c84ef00a60114085442d8c3214e45368555085a13bc2b8810a848b17cc2ef82448cc71334811464d803e193232fc0131f6d196e00f864d0caf007c43b464d810a3c5a2e8c00f000a34f21a3c53d082a042c2cd85ac85b3002c0028d1483f70a4416c419d83f606741a345af8472200207ec0fd14d116960b0853e8aef0cbc1a7839889ab17840f3864c894b39a40018d7289430e7456844718d2e0c941c68185094a086c29784b288df1a6c79044098a720152112c5bd0b6a14fa0d3c6890942069a066c5390256297408585ef019a054c11243ff89ae40421d4c3bf00c2086a170c3dd0fc909163c583630842256c09181f105c2091215cc611037601541d48408855f10242518242840f0ae4157413f8c16081c09f83fe88ab00ec0d285d11e350696002803b034910960028d8687c3050421242ed85560bb21ecc013001a37aa040c00707b1015e49585ae8077006402b803b01010b0e14780ec840b001c0068d1680af00b402b41379e4200346fc405780ae04dc0b4c6791e3104de02b8135802600146d7405780ae020409a80a50cb104d602b83ce81f3093c02640578102015c01d8486814b17740b440578102007409b869707ce13542bb8471120e128c07c845500ae0b0c16783e1040a13ac052813508de1fba276c5a509d9193e24184408c8739c40048dfe89db13b478246419dee002c6ff462b817635740018e5c8c2b02ec6cf80031d0d183605d8db700063a522fec0bb1a9e000c72d45f9817617d66c880031cf117ae05d8d81000639c2243c4e511e1020600e801f0101121679080051b6d11c634784d5090e128c2bb801d07ce04ac29784850bd61334024847108a917ae34784d5090e128c13d82048baf0f640008de887d30fa41c245ab870236040008dfe8b4b004c0088e608a0f169400985068b5336440028f048b4b3c440028d9e8aeb218c1b841a3834637440008d288adb3f942ba44f59c5a004c71b444d89ea113469144f5800a001c71743eb87d63ab2241c007001a3442234cd7f000e3d22220cd9f000238421f1c3e31b6e003468e43e38002001c70d43d99aba003468443859a1e00346c84381800e00340428d0c86e3240477b42ed82820c1428c842483b706342d2818e81671a3c05940d9851e247a02bc60f10de165426a857703b6036448384410946015a161c4d50d2e13c4161837103b509c6254880281031a3c1c285d709aa15dc24385610102401c07c86570de617f2040c5770d1e13542438385109e11541f082ed04e21b942fa8081070219ba1c2c4d50d1e15dc243856103b6401c07c86f30b921b741c2865b0c9d076e2bb868f09aa121c2b081da840b0814213846908c20f62110c221031d00ee347893909aa17740b4802309ea1bcc1f1803b0db90da62ee83ba812b) (ReplayFast.packedGroup 6 0x3f9440480a8861f10ec7b8823b1f02063400e8eaf05da3b7c183c1db10050be611d8f791f8a17947da843b1f32006472280b10a410bae40180a7025601dc0fa815f112e038c2578561021500f62ee803c84870c0c1ee403d817a00f2102c3070a32260201ec64f007a081400680071a35081601e8243054a08ec248820507c606be181851302c60f7442487e50fda06bc23b41fb8c0e19f448241819c923af433a8ef0807b193c2f28181073e1504287859f03f60c0c01e839483f708ec00c8fbc8303060470c80011b6906062f2823b07d2060470a8e171c3607ec6e8418184760bac7e58e471f6e02c40c042eb85d60c0c17b803d8a260f7441487e5007200f40e042f7800236ba175c23b000236da170c01d06c105160a28896859703b40a782bb82be086a157c02d1f7d0a9600680071a3109e60fa818a84e70d34257422f85ee26120edc0770bba1dec44b80a703b5088603b85dd045e087c0f382208487001c1c2423180ee17740fa8168845b07cc0fa814f042f056c10d42098b1e19c20fdc3030a260f743f2819e832b0c0c22c41558bca06543978dbf042a05520cac191166e06545af82c706f229f20f1c1910041070e0958169025e02b20d9c019004906be0ca8ad0833317947e8417d8206184c2dd81cf02eb078c0b6c31f01d905560008e1c80bf08340e187e50f021f7c78a87e120021cbc0a387070c5a189c28685172036115c45b88b90fd61f3421b815500bd05a60c581b30845053634381fa81d7177407541438076050a09bc04b09e903d604085d681b7036c11840dd87b2190206cc04b0b99024e0388efc80ef06d406c4071802e012a012c44d00e200946ba802500e2001c78d405d8b660be2012c02502d900a61838076804b05d4334802913060092014c02511160094014805d005a0aec25284f3051a024a014c487005a0094038802907fa160406e801d02f903762798c89051a0de419983ad06a6007444b40298052017600e883d0a0e01742374029805a0aec2798c89051a0bbc01481370886146c2898fed08221f9c1d889568053007409580a705be225a012c1750cd2133c0b48487079e009407a80290ade0ff428a85070106046c06e83a5003a066441e84bb02820aac2a440f5879e121c01280f5003a05341fe851502fb141c41e8069082619d20a6c08b025615c4026814d0c721914331414d87320d7a07ac3cf090e009407a83fd0622134415a80ed003a1d6c28a860f029a1a0c29284c520460bbc104842f200a20f207ac2470652221c10d801d0a9900960ba81af004a3ca479585131e2e12440068df1011e058c43f84050816210c2178f270fc603d421581f11e0d051e21f8fec804b121c1e78071035e11bc012811b003a03440d7807108de00942898147107a141c17683fd02fa108c0a881f1091a085c43f872f085e29640a182ef0ac2202a068c0d109e10096012801d0a0e20f402ec0b10cc1009600e8691056a0b3c289883d042e051c397802502560ff42638e2500ed00960a3889704de20f4289833b091a0e4424880a9041a35bc217802500b9085e78e80071aed07267d4881480bb01741f841bf86060b820d7c1750cd200b40b4419f841a11da0bec3130ca905d62f2816d809615d20a3c6ad1e3d03c6219887e81bb185c2a240d1856a0d92038c071016b00ec33440af8116183c29b852d01ce1ae4168407782820a92038c04b0bca0dc2025c44d00ee012c03880851e3600ec78b40718036012c41e8071009605f418e82bf00ee021478d8f21059603741778f19086602bc0bb8eca815f0afc165831b090e0d0415f82b5015d01de02580710c9a02141e582bf0d2211d46b7826d01a201dc18d81af01da000c15a8e6480ef0afc34880d104da05f418e801b0c5e0ccc36f8551045613dc19e84db0b2617dc337405d904a400402e404b80e202d434b82cf00e20afc02580f10372139403b83ce809701c405a82bf059603c40dc80dd063a0d0434b803b061e0f0c19986df09a60e9c115833d0be20eec2fb82030cde1144230846700960f3a091c0031cf903c6038817d07ad037615f82cb063a0d0434b832d07720ccc187822b0dbe17c419e40b58026140c226865700e21a4400d82bf063a09b406884e5090a08c417782b50c6a106418d80af835e03b203dc59102d501de03881af0846080c1a8835704c901c60388077010a3c4203bc44d0cb601c405a807700f602bc00d883d010a12141e784871ade009478c8f05060610cc0bb83fd0256105c2b8804d03a2070446787e104de400444b805d074a0eb4104833e815f184403b851d079e121c29581bb0486128c057407b8446184c03d83fd04f2073c1e7831f0ad501ee32d807b00e2021478c8433016a3c8418285190036403c0a08ea680f7184c1118077016a025c13c822d066101de0428071016a196c7908f1b00ee3c6419a84c3028d01de32d8071016a3c8430880771e0a0c0c6b783cf090e06ec00d8ea70c6a0094765812b0a9613ac2b88f1f083e1084211808d0e8e3c74101835105d501de79082230036025c7538d6f05de18d476584c30c223c84111827900a6025c18f854b0b5e0cfc78f8def00f6085c0d7824b00ee1d2478e86db0e5e244205ac08501ba196c038860f016a112407885951e3210cc00d8ea701ce142429d83f107fa209441481412002)) (q (ReplayFast.packedGroup 6 0x1a3c34f85dd0da6184c30880c71f723ddc2148fb51f761cbc02f8e13002a030475982ab15a21ff444d870b0a121464094405f8392065201bc5e5007a00ec02f80ab007a17741dd85e5014200f401d823b006e005409880810182001c6c98dc11b7e36f46dc830303b6142428c81691abd00de01b803c8143177405080ab816600f2050c03d007608ec05085e51eee390c7de8f97060602c402283bb1d663eec7dc817107fd028601e803b0142179402f40a1814200f401d823b0bca02fc2f2803d007608ec05580071b8234ac058868f0d3e04e46a886110542135c3b783ff07be1b92055c5e5007a00ec0cb40a1807a00ec0c880a1046200840ad821b06fe0de434784d70dc9028601e808180760282022c13109520a5c21c80c9015500f6022803d0bba05f2022c5dd0102006405e803d010203dc2c385e504763ef40228fb900ee100411480c70b12005403f874902a902f6040801901a90206040803d017a36c427085c6817b00f410a82a5010300f40cc8081017a138432740bd807a08540228127005a02f40c0823b01ea068c17683e2824f179411d8fbd1d66390c0228eeb060a145c33a4081807a0854327803d042a0664022808100d2049a0ccc199003a179401e8dad09c200047094045808a00f20ccc01d01a906066a780011bc505161448181040205f42e9826b04d20c342e082df003a05120bec289030208042c3817d049205120c0c5dd0b0505160a285c082fb0a3c164818c82eb07a4189899281ab177401e8215014317940cc40458b0e01dc0be40418206073c0ba81ca807b010401e802d0c220a2402280a103c5011600a85dd00ee063c44b835d138e112c06a80450355010601e83e7008206042f282af1f6d0606020803d0bca00b40038dba82e314240a34041807a010401685e504763ddc7cb8dad08523ef42ee86331f760004709811901823ee439781711c8600541d98eb30a120aac250870a82e33ef47cb84291eee051c2848517025305a47754041807a08ec020829702e102a62f186328083179401e8041005a017e0038da08083179401e8129008200b40038d50808300f411d8181035e179400a801d023201047268e4f1c9612442ee8267093609bc0548e2a808304a41f3820d000e36fc6e08dbd09220c0c0208267054e09bc02f85dd103106be09481270bca00740ccc00d000e34520c0c03d025217940c0801d032f001c6c94181805a3ac20b8c631012903561108636818f0a5c04a40bd85ee385201ec03d052e178c11d868512d2025201ec5dd007902e614485d304d204ac05380c70b96225a054c803014e13fc25785610ad205a40fc897a807b02f40c080b902e200f47d785e51faa006472c80b1003a3b1201ec1710152035401e80a9030202e40b88199032e026c0fe823b03f5065e2f28303018208ec0c881af08f205a428481db1fa6006400e819683b7102c10841af924614647f283ef000e102c6e3419982e2060405c8fa70bca3f3c00c8e51016216620b8c0b9030200f40548199035e05c40038da882e3144c181800703b635940958a690fc6209c0e081710071076e1178923078e3f9401c41af8a26070c0fe85e5035e25ec202808e835f07f424881af04760b84773844708b9070e24881af0a260fcc0038da6833302a40c080b9007a076c04d826f03863eac181825b0ffa1f8c7f68e55003206620e1c09b04de07f411d8491038617941708fa283870304181849b03863fe20edc0a90d6a02a40ed80071b45076e0548491030202e401e80c104760c0c24d83fb02d214241ee8ff914b21f94137872f1fda063c1758e52817302a405c823b000e372205cc181015200f411d81db05f207f42f2830701720b847ee430783fa0b847d240b983fa268c02780c101720c1c095897b077e1014127808f01da1424216430783fa0b8477942f9830200f405481db047612742f2823b05f23ecc7d283f3098e00642848ee90462202c09583c885f3030405c823b05f2001c6e642f984760fcc2848169000e359a0edc23b0741060605e80a90302001c6cb4181830202a401e823b03b6090c0fe809b04de179417c81fd05c23e1a17cc5130922023c42384050e5a187a121c5130486001c6cd424387e6001c6cc41db8152001c6ca41c387f614240b44181807a0304054823b1f223e2c7ca81811f2607f42f282e11f1106061f984c70a123b8c0b4c12b07b6202a060c29308c902a601e823b04b202f40c085e505f202a401e80c11f363edc00c801d1c8e02c475b40c18bca08ec019817f0a26070c137829304161d247ce8f9f1f2e0064397823b032239042d8814705de030410d880b025605a4118829f0b2212cc0c18b1b03262b120e1c5130bca08ec0c6818f03a2070c7ce8f9f1f2e1114060801d060d070e28985e506061e7c0e082ab0fca090c7dd801d1d7506062f280a9047600f47de80190302026c0e14181847610ec7d081db0b12030400e818083b708ec724820d02d200740c186b31d79070e11d843b1f4206440c6818f03a2007475e82ab0f3e030400c81db0385082e289830304b6233c40087fd1fca1f8c44d803907e211dc385845304161fca054c2f9007a08ec7bd85e51eee0064054825983fa07ec04d40a99efe08ec7c08f7d0e5e10ec7b885131c7a0c3c1378847091a007475782ab05da096476f88010256) (ReplayFast.packedGroup 6 0x75e0eb810a818b028c095825f1016086c2b180c5084e171427141d982560124125897a80fb04ac09981d90216200c2b080a709fe12bc13482df00fa310a0ecc269014e0b7c40184ff018a310a099c12b0d2a1a2c0ec82630636200c05384ff095e16cc2df85610ad204cc435804883b304ac405821b0b2214fc2de856106ea075e06184e2814b04ac18583250132086c2c8853f0ac2158c1ba880312f60b9414381e5014a03b42ea829f12a1016612a80390076043c25c80b9021e095401c8058821f1a5c0958505021e11c20eac0b900e1027604e810080b300ec0098058839b004c79e40d590060dd417280d502a2383c0e5c34f0751065e2ee8196839300046be41038c2626b40e683130205070e0028d82837f054417a8802836b04ac15682c705be0b6c053418583b21112087c699030a0c941418531075104263288f5a816304247aa40ad816202b205cc12b051202e40c680a7031e0ba40fa831b055a0992084c0071b0901ee087807b021106be7b4840b1ed500be12a802e8353012c0bdc2b1057e1a44603817b04d905562f08cbb03ce05540c541a58256200c05384ff095e16cc2df85270266030c2d641a38046012a09bc137004e06540cfc68904a20e2420e419984561baa0cbc0c102d106563588e36826f06041a281368303009c090802482e70c041b94147828e3cfa0aac5e102a9014e0388053044607540e7416380e2014c11181d5012d05560d481e710b5051e0138f0702423e22073c08b0bc6039a034c01d1daa3aac0348f3c826312a42ed839709d104761828554805f179408e802f026203442e841318bca0b64017412985ce1b8208ec02f00721794285402f807200bc013812901a2121a017c11d004e00ba094c02700b1047601383aa805f00340174039806e009c2834037806e04740948005002600b434881a5059e34a41068121177e36dc6d78bc31b66144c0eb84c90cce1f9c3f28431086a003c01c4129803200da08ec037020b009c0d94037806e004c08241118896087c3364105804e00dc2f28236820314e42f740d58256005420b40bd80c20224227810a815b13cc14681110952188408280ac81630a34138820680733f947fa87810072103c289847d02c6137c432849f11721cbc22283f505fa406a04ec2b50d1e14e405e8699025619ec40583f901da042c265808700d601b40a9810080bf184402f4037806e179443840958e8e09f44594037804e00be2f28f16804f00bc0548026805f00bc08e8155033204a401b80b1012a02ec06a4095806e02ec01d8027006600dc0bf8e8f013a025474a40b1825200dc2f280b11d150356013803701aa39e2094c11d005e009c2f18155042a009c406817302aa04a40cc8033004e00dc0bf80110bf2183404ac095041504a601d819681ab178c10a409d9116009a017c973004f05542708026805317542e98556804f00a40168026805300a401b802f0bca39ea017c0290bca04c2014c027005a009c0148119006e179401785e5004e00a408c8180805300dc05d85dd004e00b42f280371d1602742f28029004e18447dc8fbb1f6e32dc13a849504ce3ef204ec0a1004d00a62f28027005200dc04e802d1d11027600880290bca00b47cb402781aa027406a8155006e17940138e791cf6177401d808b1cfe3a1412c8242804f05540148037004e03540148129006e0bc40088f7d1ee23dfc7bd82750bba0cec0458f808253179406a803b0261035606a811d806e04ea06ac19502aa08ec09480d50332047401b860d0c8e089c05d8513033e06fc749411d805200dc08e809b009e06d41e2829c823b00dc30683030c8e089c05d811d0006144c0a38db4833300a401b861481ab179401480370356035474e8e991d16070c74f419580320652013c5e10136013c0fe82e3053a0d6c0d58609004d065601b85e502e605f669e80071d1505ce2f280d5802203520b8c0ed0cfe135209dc0bb1bbe36ba08ec011000636ca014c11d0051048e2ee8622805300a43098406814b0c941c68a6307050266192810e805f05f469e4029805e00a404c809d9b2a00dc0914099804602640148037033202747418e850a260fcc74085e10a260fcc3678e80813b004404cc029006e17d2014c023013200a401b8011000e34fa04cc129005205540528199006e05cc7468fc51f861254348801d0bba06543698eb5198236bc7e080d70e5e27243a4828508c900a60588155014a066401b80991d263a542898691003a17740ca86d31cb63a4439780191c4e051c01482ef1cba05c413682bd0d39026604c80031b69026601b860d025200dc0b98003092a17740ca8259003a33046d9833b0e5e09bc04c809d139204ec49340a5833200dc05281a3061200440cc80a50abe068e01b81a30022179474e8e9f0a260fcc74d81ab8bc209620d1c0370346179406a41a38bca3a2a0ccc129032f00dc32341958bba0a040da818c8303000c0048d1482fb00046ed4171850a2a5a052c0370bca02920aac0370cb104c60018d92817b1a5c15e80bc825300dc2f2803b0162049e74580d5800636b205ec31b04d902c601b80ba814b02946ed80111c25029600680091d1502561378094807b124c16b8038806f00f40528036815718643e040a18c221a7a040c1750081017e0dd8260806f00f401d823b0142179401b8f971f7a))) (q (q (ReplayFast.packedGroup 6 0x13c668874f0a7a0b42035c05d025601ac037822d12f6029407785690ac60dd40eb810a80df038414780a680d700a409584e30b5a1584257829708c612da02ec029025616cc2da8535021605742cd84e3082a12bc302805c80cf3d3c18a8f50809b04ac1da804c80cb0194014812b00d6025c1ba80a7017a1564037808312d60cac0ee880b04360a442948067095e01242e28426817b025c053837500ca016409580bd01aa0c4c18f80cd0b7a15a42b084ad12f6076408587af01da0b9c06540cd80ca025c1ba80bd01aa0c7c18980a7005204ac06683bf12f6029444e842701da256c1488067095e089408540cd80ca025c1ba80bd01aa0c7c18980a7005204ac0f281f101da0a4425785c5044a109c08580c980c2012205ec09706ea01ac032802902560dbc05e81f100ba078a05ec029012e029c095837506de019403581e7095e0a44081409780d60194014812b019207c404b855900ba16b429f822506de138a04bc0c903de0794032802912a6025c07280cc812f254c05e806b012e03240f2849905fe0194014812b09c603540e381c50196042c2b0853f0b1a0822065c06b0256138c0b080ca81ab00a4405821b0ac21692066c22501da0c7c40540cb80320184024809d023e03bc2358602819301ac032812b077e25ec052809d084e256c031813c817b01ac032812b03d604344bd80a5084e02762de856909c5025e0958071002e0a2c0f5804c80d7025c0358065005204ac1ba80a7013a07940f781f101da0a4400a836f05f612ba04ec37500ca0efc4bd80a50ad2109c4ad80150279025e03580e1012e0c4c21e40978186086a035c31f042d0196095806500d6202c08584c106fa0c4c2cd816b003a006c08d812d012e0092035c06508be1864299806b0966041c3c58989039e0e3c4df81ef059a0e1c076804b01960dd405380fb080604bc173815303c2172204bc8630103179443b406b8a66149c30c802900b204ac1bb806b01f6054c31d847b01c6150c06982db01020a6a035c21b063e18641bb852700ca117c014806b0ab607ac0f2804b01da008407d8149076e03941ba84ab028501ae10d8065038a0efc09e897a80cb117c30c80290256005407d8065076e01ac10d809700c6071402340978bd2156a035c06b0ee6025a032c065021500a602c812b0052037c29c8101019a202c085837d0aee019603684c0805301640958029094e128c2548065002a02f40238049013a058413d80d510160d44089816901ce0322089c12b0052129c2518065017a012404e816101de11ac035806d0afd03560958029094e128c03280bd009202740b0827b02be011c00b80150952120423f877314fa01640da812b019207d414780a705fe1b82064c5710be502760958029094e128c03280bd0092011c00a80590436083c08584f900e607141bd857680cb019408980290946129c01d805902560084064805d01de029406a8027016207cc0f581f9032e1424094812d04360bbc197837b06fe0272096c0c302b60b0c05341299e7a043e0038d7c81ab00a425184a702560194064805d01de029401d8021022612a402c80cb014e169c70782e70f5e09fc34080491386180a065c05901c2030c10d8351019607940b640cb86a2144419740c98076008408984a300b204ac06481f103fe05a4297848108fe09ec02484cd0d92032c0ad821b06fe06f2065c1f703fe07c402c832f01da086c07084b30252029a064c11300b20efc4bd8423027a09ec1d3895b0a5e05741a14065809601940aa81fd016f0e9c21140658036012c08980290952128c25380590256017407780a503d60192052c3bf08da25ea032c1f901320e94156822b058a225a014c059005203540df8375087203243448573016e200c1728c4713f500a6032812b03d61a8c014810d12f6153c19c406590060dd4172893f00b204ac05283bf12f6075c236821b02160bcc1bf8523074e0a7c02680650cca109a052c80306ea0b9402c80a5002e035400a848f025e061c6238600814b200c1ba82e502560294025818303ea0ab405cc29f0341029601d876f004102760b386c908ce19ba04cc32f00f5016612a81d500b2026401d810f013a02c401c8564813b027404cc12b01720c9404c80a504361644533809703ca07bc03582cd070e0acc07640c58c16108407d40b980b2075405c8255018a02c401c8f0900263de2062c0c50d1604ca062c0c51006029c2a184ff0b6616fc20f84cd04ed0316065812b05060a1c062812d00c2057c023804901da09341d983f70221031605c802504aa031401c80130bca0b52062c1d5018904ce1468132825b086c18d812b021604b414180ed03b2227404383b7047a01ca0ebc0c302560efc030804d18860e9c25e41339006029c13484ff077901660ea8059018b02e42ba40a3884e076203ec33b1e8d01661f3812b00b204cc34c850500fa0a0c14680ed03b2028c1ba8569095e171427e84fb084e08641df824f04a6180a051c3e700b204cc34c812b0a0a01f414180ed0146031444e818103ae138c0f3c5bd0b6a078e29f85ac83af01641f3807d025604cc34c8505050603b4062889d03020efc12981d9027a075c2b183b70a7e163c33741d78256030c08540c5814604cc34c812b0a0a0a0c07681d903ee031412381e30b7a158c0eb41e38256109c2db85c50a7e) (ReplayFast.packedGroup 6 0x1242b180ef0b22086c11f82f3074e010c1b6808c8087016401a8031005225ec02480a50ac603bc03285910436008411f834f05360dd429984270d5e0492014c03100420164119802900860dd425580468087013410d8031008608ca026c029006a00c4119806500b202dc1794029846600a4024c03500ca0164405834f02d100a6119802900b200c401a897b077e01941db822507ee0ea4031836b05e500d60108071006202944bd80350ac614d40778233009204ac44e83370a7a109c026840309fa179a026c02100b200c4052897b006a158c29a80ef0a7a109c2e780490466072c0a84049806225ec01080350a7a02942b1853501de08cc02c84270b9e011e2d38422806b04ac0858035007f00c4052897b077e200c05382330ad203bc0b0815d011a0ed462140358256042c0188035007e0dd4021c2e503ad00fe4058323062e04ac0858031014a25ec1df802100b215a401f80ed0536094c25582d301de109c2cd8414807f00c402640358256042c0188061077d00c6032805900620e8c01a880b064605a201ac02100ca00c41d183a7040600d42c8858d0b1e086c1bd803f0c7e19ba01fc031006a162c2c785b50b6e008409582ad074a016401f8043014e0db427540439c1e1adc3714035806a16f42df85610ac600fe09584e3002a13aa01ac0350042019401883a3074e080c02183230c12086c1c5803f0d0e273201fc3a50746008401480590536150a01ac02100ca00c41d183a7018a080a018c06500b204ac018803f00f60d441978347007e04ac018805900520194010807103a201ec1778351065e060402484050162011c28485ad0b6a16cc085859d006a109c0fb80ff095e0f02024c035006204ac2754035806200a4010807100b204ac01f807b06a20194197818105de07442df85b70b8a16b428480350e2e14f40588047080a01240ec84730406192427185df095d011e1f78981104e3cec5348f42807f00c401f804f05ea011a027c021006200a40388065025601740978067076a0384173829104060dd41b784af0b8a13ec02784ea80cf0084038805d007e0194018807900b204ac14d80ed0c760764126815d02a604ac03380ef06de030c1ba40678b7e1184033804380ca00a402c804280bb00fc023c0c3014d010e29f8168807f01940108071006201e402c812b0436042c1a8832f0a5214d401f80a70466038407780ed03b209342308066807f04ac085805904360d44032832f0a5200a401f80e105b60a441398374807f00c4010807100b2086c1a88065065e0604095810b0a7a02c428482ef004a03b4125816707ad00c600a812b0086042c0328059043615dc2948029007e011c2e2808909c601242578461052200c403940478256010c085806500b2086c2bb85290b4614f40108071007e04bc1ab80ef008e08642e782e702a213ec2f340438256010c04e80c880870584014803f0256010c02e84e301de0224257804905221184235803100cf183c336405d80860174010807100b200fc09783570256171402382190b9e0b9c0a884fb0192013e31f8602808f008403280a30691010e0b080290042016401f835700ca04ac0b4853f00c201b4024836307ee0d241268110807f008403280590256200c0538233007e12b400a889705fe0ed41d682030bbe0534197821b01aa058409f403f802a00a4095803f013a150a01fc12b0092200c0148233095e1584030810a8043019401480590256008401f880b0216057c0ac8577008607cc0fa83c1051e029c119877b00ea12bc03085690091010e01f880b02560084085815f00ca01640ac8577062e00a44bd889d09ce0274076828f0a8500fe0108029025600fc2da804312f600540374043807e164410d82ef0a6a16d4284804f0042009c032802900b204ac0e881fd03f20cbc1d28017002a02c42718897091a09bc14b8109008e070402187e4808f3d0c03e8f44807f0084095803f0b7a158400a84e280873fa43c08066807f00fc4bd8021008e021c021804f005214fc0778233051e053c15d81f4807f008402380870086013c014856319a200fc29f80c113460b2a023c043009e04ac023804903fa158c2134043804200a409585bf0b8a0224024801508c2138c02184af014e1dec25b404f804204ac0358533009e106c2b3404f80d6149c02780ef052608ca035c02100ca0164095810b032e01760368414809f008429380ef138e0084119853d00520a3c1db83f70086021c031806101da0dac10d40438256011c010828f03ea057c14f8072804301940148059025601740218047009207e40b480210ac616dc20d853e804304ac021804900ca016402e804703f205a42b181f303fa109c299815308f60084071812d014e086c16080d2804304ac0218049008e07f4032805900ba07e40b48563084e013c0108099074a0ab444b81830171013e09580430092019402c805d008e07e40b4853302a600a41db82a28087010c035805d00b201940cb856308da109c2fd804e80df027425884e2808701ac032805900ba010c2738029034a0a4c0b483f7076e04f4355406b80ba0194014805912f607640fc8169011a16fc2db81bb0a7d019e12d806680bb04ac02e806b0b7a1714275806f0b5a14f421381fd009e03e41df406f825601ac2e284eb0b7a038c037863b133e08b41df85fb0316)) (q (ReplayFast.packedGroup 6 0x10ec0018049802e11a200dc0170076005400d802f0ae900f60268ef68037000c2834017802e00f4025801b0b86266a00dc04b035a00f4025801b034208ac10e85dd04ad006e00d803d009201bc347804b009f17740d689390362157201ec03d0036000c0378440807b006c001806f0905000e0018071007a17740d6899b0f8206c42e1819904f1012615c800a807b00f40018071006a17740d6899b010a06344ce83e903a209bc079877d064e093437583e30bfe1b5449b839b01e900f6001836900e1000e001803d0056009c05a403d8bca000e001803d01b9000e001805f07aa00f60508003800600f401d804780923d4a01ec0030056009c05a8003806a000c01e85e51af900f62f2803d0ae9010603383fc807b002c08480b1000600462ee859500f60c0c6c08011077600346c4805103b614646ab40038016000c01e8027006a001c79e400380d600f40008003000e009c08485ab0bd6010c76b83010bba165403d81ab0a323d6422281d1009d00f62f285748063176c0d386890076135c37883e502621b8416e81b7075e0a641a586c0801f02b412a8035004601c401e400b8016178c0078031001500de05d81268017002c01b803b0a8e01d478b802905b100de03885e500cd003e2ca805b035a094427484fb13f5002e0058017001e00c601380450bd5002e01886890016003c2f180370b2a068c09b8045007617f401a80bf019e18ac34480e9007605f401d8141126a035c0088dac806f00c40078027007600dc0228e72806f00ec01380468063003c0138035006200dc79e8045002239b201bc5e30b2a067a018c00f006204dc01b8045027500de2f180450b2a18ac21983010c1a05dc2fe4031801e00c40d180450c2900c60078027008a008c03b8f48801f0ff40078025009600c401b804100720f5400980ad1e9101062f2830100960654058843307aa0fac31081410a12403a01bc00f0096009400980408063003c02583fd006a00ec0188e3f1e7e3e0c0a38eb105da00bc7b940318076003c025803507fa00dc01880ad007900de0258035007600dc71f8f3f1f06051c1768eb0806f012c01d803700a6125c7a940538076151a01bc301009600ec2a38f5300e6390a007c0170aea003c01d85e50a8d003e01b83fd001e3c4477b8f191d4e0aac01a8f05060225cc78e80531e42097428c88010ffa027c2b640538bb61652007c005001e34ec4b98130808300d401d84b91e7900de01a803b00e2010401b804d005e3cf2026c2550072218a01bcef7006e3c12020c0ad017500f6276803907a900d600485e5004e00ec33480090bca00ae01d88768013014c004400b90ba0594245400993060024015804d001200ac7ab84e1006900260048863021200f40128ec906aa3bdc00580b108ba003402a403f9dae00346f3403d8bba08542d5400980ce002401e800d008239c2004c009007b015c01e80111bfd00f60848057092a218c01f800b016200f40f5818900f60d540788194807b002c05880251dee0d544a98055007a01ea02bc043000e01460438d0c808739c40148dfe807f06e401f8021007e010c0098050809b10940494043807e06e40bf8042807f06e4041803f1ea601340068e01046a004c77c404d80b204240158f6100163d4c0268ed9005200fa026c0b1098e01347b14055801602c420580551bd607b402b405583d607c477f402b816615d2005c1630c32018c044854b0212037c03d800b00563d647a4869f0e5e102402a8ef71dae142408e408982c605ba03bc0111cdd018e031816300ee380c30c8f57011a155c044408d80c61774044c013012501de000806302c6361a005c0f700c601dc0498163048a002a03bc5d90155018e0b180770112004c01580631e9101de09186190296018c7a4800d1bf9018e0b78062808305d402040638aea03dc7ac8619136e01ec0318ed70bba05e40f485570c86010603b8040811310040124087805234d2041c0211ea501f670180291ce901ee26e8f5c80f30f5c33040418c26010203ac5d10a3d01ce09c803880a7184c029405180a2240a037c0170351014602880248087008400c806f000e010a037c4e10049008679e80210aea05142f540219e7a008476b857500763d5c07b8f5900c226dc7ae4021804215d2027c305009d01b679280271ec101ae2f280b080cf037401483d480cb3d242ba8063860a145c054810907ba0c543f288a10bba1fb4109881b04de3cf42c185aa80c3218c77b8f4900c601840844063860a145c1c983151ce2227c44d87bf01f9018630d86fb018e17aa010c5eb004216aa02ec8631ded00ae01585dd00ba03441ea405d8056177406e40599c0200347a9404f89ce063c084826f062a0e74109404d9ea600fc4b980b100523b6428a804d0f163cfc7a9810908b6210c42487e30fda070c77c85e10136206c1448f4a809b02c47a98607009a25cc084808f0386101477c85e103fa268c0608170809b00a476c8f5306fe0dec332842f03be20a4422845b12e63d92024c0071b05011e0088f52808736040068d0c807f0044739400b8016380a01ac00d1c0500c601c8f4a805301640328031077e029401a80290086029c01f821b0632023402383a506d9011e0218031077e04ac01f80a500b2019401a821b0632023400a8576808700a401a8031014a25ec1df806500b2) (q (ReplayFast.packedGroup 5 0x1600085ea800701c40bd8003035a17741e58001133a0634027829d07a2055c4dd82db0cba03ac371400380e206b408b84bf0d060adc14a84d8800300040428003000a000403885dd035a0644004808b07d20c9c1f14003800a193c0018000800b00040e980708003003c0008027002606ca000c001000a003c0038f430392002c6fd8f3b005201a2003c00d002a004400780910002001c028801d0aa5004e0098010802b15d4000800d0512004400780910bba0aa40c7807b03a200b405880151c0601f404d8edb035e081200ac2890bba063c0e882a900f6008c08484910a2606741f98015005216aa00acde701363b72006c00d002300540088f49001e008421d803c802300542d5801500ba00540078011002e08ec03d401780523b5c12a86fb00c23d642ba8605035500560078027002a00b409a8f18802b001400a803900163dc200ac027000a01e400b8001001e0f9c12a8005004e00a400c83fd03020c042d080cf00fe11341068073163e064c06c8aec802300047ab802708a900160078015005a00240088121004e0064002801d003600a41fe8135090a113406d80d105da367a00dc009002f009c1e74015801e004c008c1050011003e0078011004e179400b801b1e2617940138f170c52009c01280291d9a005408a401b8102004200bc0010022179432f806c8023004401985aa802300040238009001e02442ba80111e923cf46ff80431eae3b5c2ee8923047202c44e5811900f601947ac4011801e11a4000891d0aea00441c08007005217740238d571246022c11c807b0162126c319865280230024087400f805e10ec2ba400b80de04a401380788007066c03840018006179401580008007005c00083670022005c00581090002004c001400b803600040bf801706ce222c00780310015000e00b800102fe01040018001002e12d401d401b8006000400b83670c22112408480af00f6006c2c28035007701347a440358026000200dc01706ce0004008c0131eb1000e0008035002e0732000c01b004a009c00b85eb0036009400b8027008a04241b3805300023d6421d8f4f00060154058400380be012a000c43b0d1e005c013804502120d9c029803500760124001876f09ae0ffc31e85610a120004058861100be02bc2048241007e01ec0678173012a1cbc5bc8b73030a0f34700400180060ffc2848027002e0114084809100360654029803b00ae3d4c21983f10bba00440008fe51246010c76b4057804e005c022810900a6015600380108093009c0244053802e009c01a8128807f005c01f404b802e0d9c702800d1eb1006e00d8017004e17ac00d8015004e) (ReplayFast.packedGroup 0 0xa007c0018001006d001600280270002121a001c0030bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32495 : (runProg 6 (evenMask 217) (s32495,get4 s32495 0) p32495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h98 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s32495 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3560,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1142,Z5087,Z1142,Z1142⟩,⟨(R (R Z1922 u69 69) u97 97),Z6091,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6962,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z377,Z3848,Z377,Z377⟩,⟨Z1335,Z5259,Z1335,Z1335⟩,⟨Z2115,Z6348,Z2115,Z2115⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7233,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z647,Z4860,Z647,Z647⟩,⟨Z1483,Z5394,Z1483,Z1483⟩,⟨(R u112 Z2285 112),Z6708,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3115,Z7498,Z3115,Z3115⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4978,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1603 96),Z5746,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R (R Z6808 u68 68) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R Z7651 u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3658,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1185,Z5137,Z1185,Z1185⟩,⟨Z1960,Z6158,Z1960,Z1960⟩,⟨Z2750,Z7009,Z2750,Z2750⟩⟩,⟨⟨Z498,Z3872,Z498,Z498⟩,⟨Z1360,Z5277,Z1360,Z1360⟩,⟨Z2165,Z6402,Z2165,Z2165⟩,⟨Z2965,Z7271,Z2965,Z2965⟩⟩,⟨⟨Z692,Z4910,Z692,Z692⟩,⟨Z1507,Z5538,Z1507,Z1507⟩,⟨Z2327,(R Z6733 u68 68),Z2327,Z2327⟩,⟨Z3152,(R Z7530 u98 98),Z3152,Z3152⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5004,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1642 32),Z5883,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R Z6830 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3422,(R Z7696 u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z287,Z3699,Z287,Z287⟩,⟨(R u96 Z1229 96),Z5178,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6202,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2777,(R Z7118 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4746,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1402 123),Z5332,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2202,Z6464,Z2202,Z2202⟩,⟨Z2994,Z7370,Z2994,Z2994⟩⟩,⟨⟨Z735,Z4932,Z735,Z735⟩,⟨(R u32 Z1523 32),Z5611,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,(R Z6757 u68 68),Z2343,Z2343⟩,⟨Z3184,Z7570,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5033,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1658 96),(R (R Z5990 u68 68) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z6855 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,(R Z7743 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3760,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1284,Z5205,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6294,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2827 119),Z7203,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z594,Z4802,Z594,Z594⟩,⟨(R u96 Z1446 96),Z5360,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z6534 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7425,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z765,Z4950,Z765,Z765⟩,⟨(R u96 Z1561 96),Z5704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z6785 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7598,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩,⟨⟨Z1121,Z5065,Z1121,Z1121⟩,⟨(R u116 Z1850 116),Z6048,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2555 113),Z6916,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3572,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨Z1929,Z6100,Z1929,Z1929⟩,⟨(R u113 Z2712 113),(R Z6972 u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨(R (R Z2134 u73 73) u97 97),Z6359,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),Z7239,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4875,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1488,Z5410,Z1488,Z1488⟩,⟨Z2295,(R Z6716 u68 68),Z2295,Z2295⟩,⟨(R Z3128 u57 57),Z7504,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4985,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),Z5801,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z6813 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3339,Z7659,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3666,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u119 Z1190 119),Z5141,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z1972 u98 98),Z6178,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7061,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3876,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1372,Z5287,Z1372,Z1372⟩,⟨Z2172,(R Z6410 u98 98),Z2172,Z2172⟩,⟨Z2976,Z7311,Z2976,Z2976⟩⟩,⟨⟨Z697,Z4916,Z697,Z697⟩,⟨Z1511,Z5542,Z1511,Z1511⟩,⟨Z2331,(R (R Z6738 u68 68) u98 98),Z2331,Z2331⟩,⟨Z3156,Z7536,Z3156,Z3156⟩⟩,⟨⟨Z1016,Z5014,Z1016,Z1016⟩,⟨(R u96 Z1646 96),Z5951,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z6836 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3706,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z5186,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z6216,Z2018,Z2018⟩,⟨Z2781,(R Z7136 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u67 Z547 67),Z4757,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨Z2217,Z6484,Z2217,Z2217⟩,⟨Z2998,Z7398,Z2998,Z2998⟩⟩,⟨⟨Z739,Z4936,Z739,Z739⟩,⟨(R u32 Z1533 32),Z5653,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2347,(R Z6765 u68 68),Z2347,Z2347⟩,⟨Z3206,(R Z7578 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z1090 u81 81),Z5040,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6002 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6868 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,(R Z7751 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z336,Z3764,Z336,Z336⟩,⟨(R (R Z1304 u73 73) u81 81),Z5217,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z6302,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7207,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z613 u68 68),Z4817,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u96 Z1456 96),Z5366,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6552 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3073 u52 52) u59 59),Z7443,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z774,Z4958,Z774,Z774⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z6793 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7605,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1126,Z5069,Z1126,Z1126⟩,⟨Z1873,Z6059,Z1873,Z1873⟩,⟨(R u116 Z2665 116),(R Z6936 u98 98),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3615,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1165,Z5106,Z1165,Z1165⟩,⟨Z1934,Z6120,Z1934,Z1934⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6982 u98 98),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨Z2144,Z6370,Z2144,Z2144⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z7252 u98 98),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4892,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1499,Z5459,Z1499,Z1499⟩,⟨Z2311,(R Z6720 u68 68),Z2311,Z2311⟩,⟨Z3133,(R Z7512 u98 98),Z3133,Z3133⟩⟩,⟨⟨Z936,Z4994,Z936,Z936⟩,⟨(R u32 Z1628 32),Z5810,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6819 u68 68) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7672,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z1195,Z5145,Z1195,Z1195⟩,⟨Z1981,Z6184,Z1981,Z1981⟩,⟨Z2768,Z7086,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1388,Z5304,Z1388,Z1388⟩,⟨(R Z2184 u98 98),Z6432,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2984,Z7334,Z2984,Z2984⟩⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨Z1515,Z5546,Z1515,Z1515⟩,⟨Z2335,(R Z6748 u68 68),Z2335,Z2335⟩,⟨Z3164,Z7543,Z3164,Z3164⟩⟩,⟨⟨(R u116 Z1024 116),Z5018,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1650 96),(R Z5962 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z6841 u68 68) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,Z7717,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R u96 Z1245 96),Z5196,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z6246,Z2025,Z2025⟩,⟨Z2785,Z7145,Z2785,Z2785⟩⟩,⟨⟨(R u67 Z558 67),Z4769,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1425 32),Z5347,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z6496 u98 98),Z2226,Z2226⟩,⟨(R u123 Z3031 123),Z7404,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z743,Z4941,Z743,Z743⟩,⟨(R u96 Z1547 96),Z5669,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6770 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z7587,Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5055,Z1095,Z1095⟩,⟨Z1796,(R Z6026 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2507 113),(R Z6891 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7773,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z346,Z3826,Z346,Z346⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z6314,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7217 u98 98),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z621,Z4848,Z621,Z621⟩,⟨Z1472,Z5374,Z1472,Z1472⟩,⟨Z2266,Z6572,Z2266,Z2266⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z7452 u98 98),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5727,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R Z6797 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7633 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1131,Z5075,Z1131,Z1131⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6066,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2669 116),Z6950,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3619,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1177,Z5120,Z1177,Z1177⟩,⟨Z1953,Z6134,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R Z6998 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u2 Z473 2),Z3868,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1354,Z5271,Z1354,Z1354⟩,⟨Z2158,Z6384,Z2158,Z2158⟩,⟨Z2946,Z7258,Z2946,Z2946⟩⟩,⟨⟨Z678,Z4903,Z678,Z678⟩,⟨Z1503,Z5511,Z1503,Z1503⟩,⟨Z2315,(R Z6724 u68 68),Z2315,Z2315⟩,⟨Z3145,(R Z7523 u98 98),Z3145,Z3145⟩⟩,⟨⟨Z967,Z4999,Z967,Z967⟩,⟨(R u32 Z1635 32),Z5815,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2435 112),(R Z6824 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R Z7689 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z262,Z3682,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5160,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1999,Z6192,Z1999,Z1999⟩,⟨Z2773,Z7099,Z2773,Z2773⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨Z1397,Z5318,Z1397,Z1397⟩,⟨(R Z2188 u98 98),(R Z6454 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2989,(R Z7357 u98 98),Z2989,Z2989⟩⟩,⟨⟨Z720,Z4928,Z720,Z720⟩,⟨Z1519,Z5588,Z1519,Z1519⟩,⟨Z2339,(R Z6753 u68 68),Z2339,Z2339⟩,⟨Z3176,Z7560,Z3176,Z3176⟩⟩,⟨⟨Z1042,Z5028,Z1042,Z1042⟩,⟨(R u96 Z1654 96),(R Z5978 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z6848 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3443,(R Z7736 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z320,Z3735,Z320,Z320⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5200,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6274,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2817 119),Z7155,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z586,Z4779,Z586,Z586⟩,⟨(R u32 Z1432 32),Z5355,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 Z2232 123),Z6504,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3038 123),Z7414,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z761,Z4945,Z761,Z761⟩,⟨(R u96 Z1557 96),Z5682,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6781 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7592 u98 98),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z1105,Z5060,Z1105,Z1105⟩,⟨(R (R Z1812 u97 97) u115 115),Z6038,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6907 u98 98),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3512,Z7788,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z359,Z3830,Z359,Z359⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6332,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7228 u98 98),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4854,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1479,Z5379,Z1479,Z1479⟩,⟨(R u112 Z2275 112),Z6678,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u116 Z3093 116),Z7492,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4973,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5741,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R Z6803 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,(R Z7644 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z1138,Z5080,Z1138,Z1138⟩,⟨Z1911,Z6075,Z1911,Z1911⟩,⟨(R u116 Z2673 116),Z6958,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3561,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1143,Z5091,Z1143,Z1143⟩,⟨(R (R Z1923 u69 69) u97 97),Z6092,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6964,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨Z1336,Z5260,Z1336,Z1336⟩,⟨(R Z2130 u97 97),Z6350,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7235,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z648,Z4868,Z648,Z648⟩,⟨Z1484,Z5397,Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R Z6713 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z7500,Z3121,Z3121⟩⟩,⟨⟨Z920,Z4979,Z920,Z920⟩,⟨(R u96 Z1604 96),Z5771,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R Z6809 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,Z7652,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3661,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u119 Z1187 119),Z5138,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨Z2754,Z7015,Z2754,Z2754⟩⟩,⟨⟨Z501,Z3873,Z501,Z501⟩,⟨Z1363,Z5280,Z1363,Z1363⟩,⟨Z2166,Z6404,Z2166,Z2166⟩,⟨(R (R Z2968 u50 50) u57 57),Z7277,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z693,Z4911,Z693,Z693⟩,⟨Z1508,Z5539,Z1508,Z1508⟩,⟨Z2328,(R Z6734 u68 68),Z2328,Z2328⟩,⟨Z3153,Z7531,Z3153,Z3153⟩⟩,⟨⟨Z989,Z5006,Z989,Z989⟩,⟨(R u96 Z1643 96),Z5895,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z6831 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3424,Z7697,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z289,Z3701,Z289,Z289⟩,⟨(R u96 Z1232 96),Z5183,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6204,Z2014,Z2014⟩,⟨Z2778,(R Z7128 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u67 Z543 67),Z4749,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u123 Z1404 123),Z5334,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2204,Z6474,Z2204,Z2204⟩,⟨Z2995,Z7378,Z2995,Z2995⟩⟩,⟨⟨Z736,Z4933,Z736,Z736⟩,⟨(R u32 Z1530 32),Z5623,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,(R Z6759 u68 68),Z2344,Z2344⟩,⟨Z3189,Z7571,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5034,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1723,(R (R Z5991 u68 68) u98 98),Z1723,Z1723⟩,⟨(R u112 Z2480 112),(R Z6860 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3452,(R Z7745 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3761,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6296,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2828 119),Z7204,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z595,Z4805,Z595,Z595⟩,⟨(R u96 Z1450 96),Z5362,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R Z6539 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7433,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z771,Z4951,Z771,Z771⟩,⟨Z1572,Z5706,Z1572,Z1572⟩,⟨(R u112 Z2376 112),(R Z6786 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7600,Z3264,Z3264⟩⟩,⟨⟨Z1122,Z5066,Z1122,Z1122⟩,⟨(R u116 Z1852 116),Z6050,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2557 113),(R Z6922 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3589,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1149,Z5101,Z1149,Z1149⟩,⟨Z1930,Z6110,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6974,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,⟨Z1342,Z5264,Z1342,Z1342⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6362 u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R Z7248 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4878,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1489,Z5416,Z1489,Z1489⟩,⟨Z2305,(R Z6717 u68 68),Z2305,Z2305⟩,⟨(R (R Z3130 u53 53) u57 57),Z7505,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4991,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),Z5805,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6815 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3341,Z7666,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3668,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u119 Z1192 119),Z5142,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1974,Z6179,Z1974,Z1974⟩,⟨(R Z2758 u53 53),Z7073,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3877,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1374,Z5293,Z1374,Z1374⟩,⟨Z2178,Z6418,Z2178,Z2178⟩,⟨Z2978,Z7320,Z2978,Z2978⟩⟩,⟨⟨Z702,Z4921,Z702,Z702⟩,⟨Z1512,Z5543,Z1512,Z1512⟩,⟨Z2332,(R Z6739 u68 68),Z2332,Z2332⟩,⟨Z3157,Z7538,Z3157,Z3157⟩⟩,⟨⟨Z1017,Z5015,Z1017,Z1017⟩,⟨(R u96 Z1647 96),(R Z5954 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2463 48),(R Z6838 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3432,Z7709,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3708,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z5193,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),Z6224,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2782,Z7140,Z2782,Z2782⟩⟩,⟨⟨(R u67 Z555 67),Z4760,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1414 32),Z5344,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2218 123),Z6490,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3026 123),(R Z7401 u98 98),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z740,Z4938,Z740,Z740⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R Z6766 u68 68),Z2348,Z2348⟩,⟨Z3207,Z7579,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5042,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1765,(R Z6012 u68 68),Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R Z6875 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R Z7753 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3787,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5224,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6304,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7214,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z616 u68 68),Z4827,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1457 96),Z5367,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6558 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3075 u59 59),(R Z7444 u98 98),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z775,Z4966,Z775,Z775⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z6794 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7613,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1127,Z5070,Z1127,Z1127⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6062 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2666 116),Z6946,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3616,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1170 u55 55),Z5107,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1946,Z6122,Z1946,Z1946⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6992 u98 98),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u2 Z470 2),Z3865,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1350,Z5268,Z1350,Z1350⟩,⟨Z2145,Z6371,Z2145,Z2145⟩,⟨(R u113 Z2936 113),(R Z7254 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z671,Z4896,Z671,Z671⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2312,(R (R Z6721 u68 68) u98 98),Z2312,Z2312⟩,⟨Z3138,Z7513,Z3138,Z3138⟩⟩,⟨⟨(R u51 Z945 51),Z4995,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1629 32),Z5812,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z6820 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7681,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R u32 Z1209 32),Z5146,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6186,Z1990,Z1990⟩,⟨Z2769,Z7088,Z2769,Z2769⟩⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨Z2185,Z6438,Z2185,Z2185⟩,⟨Z2985,(R Z7353 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z706,Z4925,Z706,Z706⟩,⟨Z1516,Z5548,Z1516,Z1516⟩,⟨Z2336,(R Z6750 u68 68),Z2336,Z2336⟩,⟨Z3166,Z7545,Z3166,Z3166⟩⟩,⟨⟨(R u116 Z1028 116),Z5019,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1651 96),(R Z5966 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z6843 u68 68) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,Z7726,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z308,Z3724,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5197,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6248,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2786,Z7147,Z2786,Z2786⟩⟩,⟨⟨(R Z561 u73 73),Z4773,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1426 32),Z5349,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2227 123),Z6498,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3032 123),Z7410,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z746,Z4942,Z746,Z746⟩,⟨(R u96 Z1548 96),Z5671,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z6772 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7588 u98 98),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z1099,Z5057,Z1099,Z1099⟩,⟨(R u67 Z1798 67),Z6034,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2508 113),Z6903,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7777,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3827,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1316,Z5237,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6318,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z7218,Z2840,Z2840⟩⟩,⟨⟨Z622,Z4850,Z622,Z622⟩,⟨Z1474,Z5375,Z1474,Z1474⟩,⟨(R u112 Z2269 112),Z6574,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7460,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5730,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R Z6798 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7634,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1133,Z5076,Z1133,Z1133⟩,⟨Z1899,Z6067,Z1899,Z1899⟩,⟨(R u116 Z2670 116),Z6951,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3620,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u119 Z1178 119),Z5122,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨Z2734,(R Z7000 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z475,Z3869,Z475,Z475⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨Z2958,Z7260,Z2958,Z2958⟩⟩,⟨⟨Z679,Z4904,Z679,Z679⟩,⟨Z1504,Z5530,Z1504,Z1504⟩,⟨Z2316,(R Z6728 u68 68),Z2316,Z2316⟩,⟨Z3147,(R Z7524 u98 98),Z3147,Z3147⟩⟩,⟨⟨(R u67 Z968 67),Z5000,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1636 32),Z5816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z6826 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R Z7690 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z263,Z3684,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5164,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,(R Z6194 u98 98),Z2004,Z2004⟩,⟨Z2774,Z7104,Z2774,Z2774⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3886,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1398,Z5319,Z1398,Z1398⟩,⟨Z2189,(R Z6455 u98 98),Z2189,Z2189⟩,⟨Z2990,(R Z7359 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z721,Z4929,Z721,Z721⟩,⟨(R u32 Z1520 32),Z5597,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,(R (R Z6754 u68 68) u98 98),Z2340,Z2340⟩,⟨Z3177,Z7567,Z3177,Z3177⟩⟩,⟨⟨Z1044,Z5029,Z1044,Z1044⟩,⟨(R u96 Z1655 96),(R Z5982 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z6849 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3445,(R Z7738 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3756,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5201,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6276,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2821 119),(R Z7178 u98 98),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z588,Z4782,Z588,Z588⟩,⟨(R u96 Z1440 96),Z5356,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z6515,Z2237,Z2237⟩,⟨(R u123 Z3044 123),Z7416,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z762,Z4946,Z762,Z762⟩,⟨(R u96 Z1558 96),Z5692,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6782 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u123 (R u119 Z3248 119) 123),(R Z7594 u98 98),(R u123 (R u119 Z3248 119) 123),(R u123 (R u119 Z3248 119) 123)⟩⟩,⟨⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6908,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3514,Z7790,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z360,Z3831,Z360,Z360⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6338,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u52 52),Z7229,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4855,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1480,Z5380,Z1480,Z1480⟩,⟨(R u112 Z2279 112),Z6680,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7493,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5743,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z6805 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,(R Z7645 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z1139,Z5082,Z1139,Z1139⟩,⟨(R Z1918 u97 97),Z6076,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),Z6959,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3564,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1145,Z5093,Z1145,Z1145⟩,⟨Z1924,Z6098,Z1924,Z1924⟩,⟨(R u116 Z2680 116),Z6966,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z379,Z3858,Z379,Z379⟩,⟨Z1338,Z5261,Z1338,Z1338⟩,⟨(R (R Z2131 u73 73) u97 97),Z6354,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7237,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z654,Z4871,Z654,Z654⟩,⟨Z1485,Z5403,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z6714 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7502 u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z922,Z4981,Z922,Z922⟩,⟨(R u96 Z1605 96),Z5772,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z6810 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,Z7655,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3663,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1188,Z5139,Z1188,Z1188⟩,⟨Z1970,Z6166,Z1970,Z1970⟩,⟨(R (R Z2755 u50 50) u53 53),Z7021,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z3874,Z504,Z504⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨Z2168,Z6406,Z2168,Z2168⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7297 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4913,Z694,Z694⟩,⟨Z1509,Z5540,Z1509,Z1509⟩,⟨Z2329,(R Z6735 u68 68),Z2329,Z2329⟩,⟨Z3154,Z7532,Z3154,Z3154⟩⟩,⟨⟨Z992,Z5007,Z992,Z992⟩,⟨(R u96 Z1644 96),Z5934,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2459 48),(R Z6832 u68 68),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3425,Z7704,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z293,Z3703,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5184,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z6206,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2779,(R Z7129 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z544,Z4751,Z544,Z544⟩,⟨(R u123 Z1406 123),Z5338,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2210 u59 59),Z6476,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z2996,Z7380,Z2996,Z2996⟩⟩,⟨⟨Z737,Z4934,Z737,Z737⟩,⟨(R u32 Z1531 32),Z5624,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,(R Z6761 u68 68),Z2345,Z2345⟩,⟨Z3201,Z7573,Z3201,Z3201⟩⟩,⟨⟨Z1070,Z5035,Z1070,Z1070⟩,⟨(R u2 Z1725 2),(R Z5994 u68 68),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2481 112),(R Z6862 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,(R Z7747 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3762,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5212,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6298,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2829 119),(R Z7205 u98 98),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z607,Z4812,Z607,Z607⟩,⟨(R u96 Z1451 96),Z5363,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R Z6542 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 (R Z3051 u115 115) 123),(R Z7434 u98 98),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z772,Z4952,Z772,Z772⟩,⟨(R u32 Z1573 32),Z5707,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z6790 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7602,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1124,Z5067,Z1124,Z1124⟩,⟨(R (R Z1866 u68 68) u98 98),Z6054,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6925,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3613,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1160,Z5103,Z1160,Z1160⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z6975,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3862,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨Z2136,(R Z6364 u98 98),Z2136,Z2136⟩,⟨(R u123 (R u113 Z2930 113) 123),(R Z7249 u98 98),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R Z668 u69 69),Z4884,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1497,Z5422,Z1497,Z1497⟩,⟨Z2307,(R Z6718 u68 68),Z2307,Z2307⟩,⟨(R (R Z3131 u53 53) u57 57),Z7509,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4992,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1624,Z5807,Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R Z6817 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3382,Z7668,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,⟨(R u119 Z1193 119),Z5143,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1976 u98 98),Z6180,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7082,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3878,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨Z2181,Z6420,Z2181,Z2181⟩,⟨Z2979,(R Z7322 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z703,Z4922,Z703,Z703⟩,⟨Z1513,Z5544,Z1513,Z1513⟩,⟨Z2333,(R Z6745 u68 68),Z2333,Z2333⟩,⟨Z3158,Z7539,Z3158,Z3158⟩⟩,⟨⟨(R u116 Z1019 116),Z5016,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1648 96),(R Z5958 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),(R (R Z6839 u68 68) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7713,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3710,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z5194,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),Z6234,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2783,Z7142,Z2783,Z2783⟩⟩,⟨⟨(R u67 Z556 67),Z4763,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1419 32),Z5345,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z6492,Z2219,Z2219⟩,⟨(R u123 Z3028 123),Z7402,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z741,Z4939,Z741,Z741⟩,⟨(R u32 Z1535 32),Z5662,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z6767 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,Z7580,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5044,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u51 Z1782 51),(R Z6018 u68 68),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2485 112),(R Z6877 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,(R Z7760 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3810,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5225,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6306,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7215,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z617 u68 68),Z4838,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1458 96),Z5368,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6560 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7445 u98 98),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z777,Z4967,Z777,Z777⟩,⟨(R u32 Z1577 32),Z5724,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z6795 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7617,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1128,Z5071,Z1128,Z1128⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6063 u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2667 116),Z6947,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3617,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1172 u55 55),Z5110,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1948,Z6124,Z1948,Z1948⟩,⟨(R u113 Z2724 113),(R Z6993 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨Z1351,Z5269,Z1351,Z1351⟩,⟨Z2146,Z6374,Z2146,Z2146⟩,⟨(R u113 Z2937 113),(R Z7256 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z676,Z4897,Z676,Z676⟩,⟨Z1501,Z5479,Z1501,Z1501⟩,⟨Z2313,(R Z6722 u68 68),Z2313,Z2313⟩,⟨Z3139,Z7514,Z3139,Z3139⟩⟩,⟨⟨(R u51 Z954 51),Z4996,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1632 32),Z5813,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R Z6821 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7686,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3679,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1210 32),Z5147,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,Z6188,Z1992,Z1992⟩,⟨Z2770,Z7092,Z2770,Z2770⟩⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,⟨(R u123 Z1390 123),Z5306,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R Z2186 u98 98),Z6450,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2987,(R Z7354 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z714,Z4926,Z714,Z714⟩,⟨Z1517,Z5558,Z1517,Z1517⟩,⟨Z2337,(R Z6751 u68 68),Z2337,Z2337⟩,⟨Z3167,Z7547,Z3167,Z3167⟩⟩,⟨⟨(R u116 Z1030 116),Z5020,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1652 96),(R Z5970 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R Z6845 u68 68) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7733 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z309,Z3725,Z309,Z309⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z6250,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2815 119),Z7149,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z565,Z4774,Z565,Z565⟩,⟨(R u32 Z1430 32),Z5351,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2229 123),Z6500,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3035 123),Z7411,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z747,Z4943,Z747,Z747⟩,⟨(R u96 Z1549 96),Z5678,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6779 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3234 u59 59),(R Z7589 u98 98),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z1101,Z5058,Z1101,Z1101⟩,⟨(R u67 Z1800 67),Z6035,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2515 113),Z6904,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z353,Z3828,Z353,Z353⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R (R Z2861 u52 52) u55 55),Z7220,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z628,Z4852,Z628,Z628⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6576,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7489,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4971,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5733,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R Z6799 u68 68),Z2401,Z2401⟩,⟨Z3318,Z7638,Z3318,Z3318⟩⟩,⟨⟨Z1134,Z5077,Z1134,Z1134⟩,⟨Z1900,Z6070,Z1900,Z1900⟩,⟨(R u116 Z2671 116),Z6954,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3632,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u119 Z1181 119),Z5127,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1958,Z6140,Z1958,Z1958⟩,⟨Z2748,Z7006,Z2748,Z2748⟩⟩,⟨⟨(R u2 Z476 2),Z3870,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1356,Z5274,Z1356,Z1356⟩,⟨Z2161,Z6398,Z2161,Z2161⟩,⟨Z2959,Z7262,Z2959,Z2959⟩⟩,⟨⟨Z680,Z4905,Z680,Z680⟩,⟨Z1505,Z5534,Z1505,Z1505⟩,⟨Z2318,(R Z6730 u68 68),Z2318,Z2318⟩,⟨Z3150,(R Z7526 u98 98),Z3150,Z3150⟩⟩,⟨⟨(R u67 Z970 67),Z5001,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u32 Z1638 32),(R Z5875 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),(R Z6828 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R Z7692 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3688,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u32 Z1219 32),Z5167,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),(R Z6196 u98 98),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2775,(R Z7108 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4735,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u123 Z1399 123),Z5328,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2193,Z6460,Z2193,Z2193⟩,⟨Z2991,(R Z7361 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z723,Z4930,Z723,Z723⟩,⟨(R u32 Z1521 32),Z5603,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,(R Z6755 u68 68),Z2341,Z2341⟩,⟨Z3181,(R Z7568 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5030,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1656 96),(R Z5986 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z6851 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3446,(R Z7740 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3758,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5202,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6282,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2822 119),(R Z7192 u98 98),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z590,Z4790,Z590,Z590⟩,⟨(R u96 Z1444 96),Z5357,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R u123 (R Z3046 u115 115) 123),Z7418,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z763,Z4947,Z763,Z763⟩,⟨(R u96 Z1559 96),Z5697,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R (R Z6783 u68 68) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u123 Z3249 123),(R Z7596 u98 98),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z1116,Z5063,Z1116,Z1116⟩,⟨Z1822,Z6044,Z1822,Z1822⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6909,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3515,Z7795,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z372,Z3832,Z372,Z372⟩,⟨Z1330,Z5257,Z1330,Z1330⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6340,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7230,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4857,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨(R u112 Z2280 112),Z6686,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7494,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4976,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5744,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6806 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3326,(R Z7647 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z1140,Z5083,Z1140,Z1140⟩,⟨(R (R Z1919 u69 69) u97 97),Z6084,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6960,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3566,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1147,Z5097,Z1147,Z1147⟩,⟨Z1925,Z6099,Z1925,Z1925⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6968,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z382,Z3859,Z382,Z382⟩,⟨Z1339,Z5262,Z1339,Z1339⟩,⟨(R (R Z2133 u73 73) u97 97),Z6356,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),(R Z7238 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z660,Z4874,Z660,Z660⟩,⟨Z1486,Z5405,Z1486,Z1486⟩,⟨Z2292,(R Z6715 u68 68),Z2292,Z2292⟩,⟨(R (R Z3127 u53 53) u57 57),Z7503,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z927,Z4983,Z927,Z927⟩,⟨(R u96 Z1606 96),Z5776,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z6811 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3337,Z7657,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3665,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u119 Z1189 119),Z5140,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z1971 u98 98),Z6174,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7043 u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3875,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7310 u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z4914,Z695,Z695⟩,⟨Z1510,Z5541,Z1510,Z1510⟩,⟨Z2330,(R Z6736 u68 68),Z2330,Z2330⟩,⟨Z3155,Z7534,Z3155,Z3155⟩⟩,⟨⟨(R Z1015 u52 52),Z5013,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1645 96),Z5943,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z6834 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3704,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5185,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2017 119),Z6208,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2780,(R Z7130 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u67 Z546 67),Z4754,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1407,Z5340,Z1407,Z1407⟩,⟨(R Z2212 u59 59),Z6482,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2997,Z7382,Z2997,Z2997⟩⟩,⟨⟨Z738,Z4935,Z738,Z738⟩,⟨(R u32 Z1532 32),Z5633,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2346,(R Z6763 u68 68),Z2346,Z2346⟩,⟨Z3205,Z7577,Z3205,Z3205⟩⟩,⟨⟨Z1077,Z5036,Z1077,Z1077⟩,⟨(R u2 Z1730 2),(R Z5998 u68 68),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2482 112),(R Z6864 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,(R Z7749 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z334,Z3763,Z334,Z334⟩,⟨(R Z1302 u81 81),Z5213,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),Z6300,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2833 119),Z7206,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z612 u68 68),Z4816,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u96 Z1452 96),Z5365,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6550 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7435,Z3052,Z3052⟩⟩,⟨⟨Z773,Z4956,Z773,Z773⟩,⟨(R u32 Z1574 32),Z5711,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R Z6792 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7604,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1125,Z5068,Z1125,Z1125⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z6933,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3614,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1162,Z5104,Z1162,Z1162⟩,⟨Z1932,Z6118,Z1932,Z1932⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6981,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z405 u68 68),Z3863,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨Z2141,Z6366,Z2141,Z2141⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7250 u98 98),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4887,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1498,Z5453,Z1498,Z1498⟩,⟨Z2310,(R Z6719 u68 68),Z2310,Z2310⟩,⟨Z3132,Z7511,Z3132,Z3132⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4993,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1627 32),Z5809,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R Z6818 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7670,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z159,Z159⟩,⟨(R u119 Z1194 119),Z5144,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1977,Z6182,Z1977,Z1977⟩,⟨Z2764,(R Z7085 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z511 u66 66),Z3879,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1383 u59 59),Z5303,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R Z2183 u98 98),Z6422,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2982,(R Z7333 u98 98),Z2982,Z2982⟩⟩,⟨⟨Z704,Z4923,Z704,Z704⟩,⟨Z1514,Z5545,Z1514,Z1514⟩,⟨Z2334,(R Z6747 u68 68),Z2334,Z2334⟩,⟨Z3163,Z7541,Z3163,Z3163⟩⟩,⟨⟨(R u116 Z1022 116),Z5017,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1649 96),(R Z5961 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2468 48),(R (R Z6840 u68 68) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3434,Z7715,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3716,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1244 96),Z5195,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2022 119),Z6244,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2784,Z7144,Z2784,Z2784⟩⟩,⟨⟨Z557,Z4767,Z557,Z557⟩,⟨(R u32 Z1420 32),Z5346,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2223 123),(R Z6494 u98 98),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3029 123),Z7403,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z742,Z4940,Z742,Z742⟩,⟨(R u96 Z1546 96),Z5665,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z6769 u68 68) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3210,Z7583,Z3210,Z3210⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5046,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6020 u68 68),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),(R Z6882 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3823,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6310 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7216,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨Z1466,Z5373,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6566 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3078 u52 52),(R Z7446 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4968,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5726,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z6796 u68 68) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7624,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1129,Z5072,Z1129,Z1129⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6064 u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2668 116),(R Z6949 u98 98),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3618,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1175,Z5116,Z1175,Z1175⟩,⟨Z1950,(R Z6130 u98 98),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z6994 u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z472,Z3867,Z472,Z472⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2156,Z6383,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7257,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z677,Z4901,Z677,Z677⟩,⟨Z1502,Z5480,Z1502,Z1502⟩,⟨Z2314,(R Z6723 u68 68),Z2314,Z2314⟩,⟨Z3141,(R Z7522 u98 98),Z3141,Z3141⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4997,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1633 32),Z5814,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z6822 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R Z7688 u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z261,Z3680,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5152,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1998 u55 55),Z6190,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2771,(R Z7097 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,⟨(R u123 Z1395 123),Z5317,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2187 u98 98),Z6452,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2988,(R Z7355 u98 98),Z2988,Z2988⟩⟩,⟨⟨Z715,Z4927,Z715,Z715⟩,⟨Z1518,Z5579,Z1518,Z1518⟩,⟨Z2338,(R Z6752 u68 68),Z2338,Z2338⟩,⟨Z3175,Z7551,Z3175,Z3175⟩⟩,⟨⟨(R Z1036 u68 68),Z5021,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u96 Z1653 96),(R Z5974 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z6847 u68 68) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3441,(R Z7734 u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z310,Z3733,Z310,Z310⟩,⟨Z1255,Z5199,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z6254 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2816 119),Z7153,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z567,Z4775,Z567,Z567⟩,⟨(R u32 Z1431 32),Z5353,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2231 123),Z6502,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3037 123),(R Z7413 u98 98),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z749,Z4944,Z749,Z749⟩,⟨(R u96 Z1556 96),Z5679,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6780 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3235 u55 55),(R Z7590 u98 98),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1102,Z5059,Z1102,Z1102⟩,⟨(R u67 Z1809 67),Z6036,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6905,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3510,Z7781,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z354,Z3829,Z354,Z354⟩,⟨Z1324,Z5242,Z1324,Z1324⟩,⟨Z2084,Z6324,Z2084,Z2084⟩,⟨(R Z2864 u55 55),Z7226,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z634,Z4853,Z634,Z634⟩,⟨Z1478,Z5377,Z1478,Z1478⟩,⟨(R u112 Z2274 112),Z6590,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3092 116),(R Z7491 u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4972,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z6801 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,(R Z7643 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z1137,Z5078,Z1137,Z1137⟩,⟨Z1905,Z6074,Z1905,Z1905⟩,⟨(R u116 Z2672 116),Z6956,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3647,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u119 Z1184 119),Z5133,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1959,Z6152,Z1959,Z1959⟩,⟨Z2749,Z7008,Z2749,Z2749⟩⟩,⟨⟨Z497,Z3871,Z497,Z497⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨Z2162,Z6400,Z2162,Z2162⟩,⟨Z2962,Z7264,Z2962,Z2962⟩⟩,⟨⟨Z681,Z4907,Z681,Z681⟩,⟨Z1506,Z5537,Z1506,Z1506⟩,⟨Z2326,(R Z6731 u68 68),Z2326,Z2326⟩,⟨Z3151,(R Z7528 u98 98),Z3151,Z3151⟩⟩,⟨⟨(R u67 Z979 67),Z5002,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1640 32),Z5879,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R (R Z6829 u68 68) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R Z7694 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3697,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5173,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6198,Z2007,Z2007⟩,⟨Z2776,Z7109,Z2776,Z2776⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4740,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u123 Z1401 123),Z5330,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨Z2993,Z7365,Z2993,Z2993⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u32 Z1522 32),Z5610,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,(R Z6756 u68 68),Z2342,Z2342⟩,⟨Z3182,Z7569,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5031,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1657 96),(R (R Z5989 u68 68) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z6853 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3447,(R Z7741 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3759,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1281,Z5203,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6290,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2823 119),Z7202,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z591,Z4799,Z591,Z591⟩,⟨(R u96 Z1445 96),Z5358,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6530,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z7424 u98 98),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z764,Z4949,Z764,Z764⟩,⟨(R u96 Z1560 96),Z5700,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z6784 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3252 119),Z7597,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1119,Z5064,Z1119,Z1119⟩,⟨(R Z1844 u52 52),Z6046,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2553 113),Z6914,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3517,Z7826,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z375,Z3842,Z375,Z375⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨Z2110,Z6346,Z2110,Z2110⟩,⟨(R u119 Z2870 119),Z7231,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4858,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1482,Z5390,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z6688,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z7496,Z3109,Z3109⟩⟩,⟨⟨Z883,Z4977,Z883,Z883⟩,⟨(R u96 Z1602 96),Z5745,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R Z6807 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,(R Z7649 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z1141,Z5085,Z1141,Z1141⟩,⟨(R (R Z1920 u69 69) u97 97),Z6090,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6961 u98 98),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32495 ok32495)
