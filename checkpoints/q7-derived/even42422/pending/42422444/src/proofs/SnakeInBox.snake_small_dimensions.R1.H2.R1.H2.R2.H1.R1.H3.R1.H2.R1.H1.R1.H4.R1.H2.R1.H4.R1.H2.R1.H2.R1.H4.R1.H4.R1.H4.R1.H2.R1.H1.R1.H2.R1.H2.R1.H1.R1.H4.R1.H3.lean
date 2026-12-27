import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s23875 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 7527028270378879615000) (lf 1597587) (lf 1597587)) (node (lf 102816619602099) (lf 9372062982216054931510) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995625029) (lf 78072305106958) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732084845) (lf 1062960569982451786) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161436819) (lf 9371909843336049639448) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 738678859104550926) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051466) (lf 9076545764274534137878) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3277083)) (node (node (lf 17044242358287) (lf 6862963501421172195358) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 945846092506480676) (lf 1564849) (lf 1564849)) (node (lf 1990885) (lf 8707610890496253411364) (lf 1990885) (lf 1990885)) (lf 3227987)) (node (node (lf 828755251310133384) (lf 7379535391378320605224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 981897982156300482) (lf 137449758998632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139104664576181) (lf 7748542329347709157414) (lf 139104664576181) (lf 139104664576181)) (lf 900827139132686376))) (node (node (node (lf 110512261177481) (lf 7379481339386699038744) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148170917) (lf 9150548940839411433544) (lf 12148170917) (lf 12148170917)) (node (lf 65427317907479) (lf 9076545759876487626766) (lf 65427317907479) (lf 65427317907479)) (lf 14093889002893308837950)) (node (node (lf 1237015) (lf 9150296715071022415900) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 738678859641421846) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 1098960780235964438) (lf 14832853149) (lf 14832853149)) (lf 3522857)) (node (node (lf 999903581619609742) (lf 9150404802561591132190) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 1157560355305472038) (lf 1663171) (lf 1663171)) (node (lf 581671) (lf 7453376408669798318116) (lf 581671) (lf 581671)) (lf 3178861)) (node (node (lf 15906218149) (lf 7822347321140702724136) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 675614717875765256) (lf 15906513101) (lf 15906513101)) (node (lf 69827109511255) (lf 9076861025044543668262) (lf 69827109511255) (lf 69827109511255)) (lf 1135026965952036954))) (node (node (node (lf 25840603766799) (lf 7527091320773662916632) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 9372026973210245202010) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 909805197034340366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 963857191877664914) (lf 7600896313666168111132) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 1098966829831716886) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 891803990382395418) (lf 14967070935) (lf 14967070935)) (lf 3506485)) (node (node (lf 99517413531813) (lf 9298059819944828796958) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 891820489163980868) (lf 5839069255) (lf 5839069255)) (node (lf 1135037413527748780) (lf 9224317882944665042980) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3449251)) (node (node (lf 12819226791) (lf 7379508373079091216430) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7231871349203642138632) (lf 14966972619) (lf 14966972619)) (node (lf 1144050111280234678) (lf 8707809056576439468082) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043708236831480463376))) (node (node (node (lf 26939175854089) (lf 8043681219631762702360) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 747686057956655112) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 7231862349700968775702) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 50031738724379) (lf 9372026939125384740892) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 115457378631706) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 108858631045146) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260743)) (node (node (lf 26940786663461) (lf 7600842277067709333544) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 1157560357452955718) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 9224173768856100552742) (lf 16846332147) (lf 16846332147)) (lf 3408255)) (node (node (lf 7583703081) (lf 7822320306140008218676) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 8707754990291166740488) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 1098986069003403332) (lf 69827377979483) (lf 69827377979483)) (lf 7379409281792660979736)))) (node (node (node (node (lf 565285) (lf 8043537104443686584344) (lf 565285) (lf 565285)) (node (lf 1089971177462849682) (lf 8043744288718243676218) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470319301) (lf 7453223274187839537166) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 9076861044835752968266) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147990675) (lf 6198817663272125448220) (lf 12147990675) (lf 12147990675)) (node (lf 67624193450011) (lf 1157532865903755278) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869909) (lf 801723204023762966) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 52228882915343) (lf 7379481342685233922078) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 1107975679092113444) (lf 1548465) (lf 1548465)) (node (lf 16443613413) (lf 7231925407792333471780) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 12483674284) (lf 8043618178033072422952) (lf 12483674284) (lf 12483674284)) (node (lf 1679437) (lf 1157560360003092588) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 9076707902657212792870) (lf 139104933028021) (lf 139104933028021)) (lf 981891932828155950))) (node (node (node (lf 109962438246537) (lf 7895990173451506008088) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058213) (lf 9372081006510169096264) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 801718805977251854) (lf 135804250415303) (lf 135804250415303)) (lf 17114783967)) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 801729254424723478) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 801730896981164058) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 270365) (lf 7822257243650597011486) (lf 270365) (lf 270365)) (node (lf 5167980613) (lf 1157532868319674418) (lf 5167980613) (lf 5167980613)) (node (lf 66527500509225) (lf 9002902910864219226148) (lf 66527500509225) (lf 66527500509225)) (lf 3408241)) (node (node (lf 11879686309) (lf 9150548923247225389096) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 747672307484540936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140204444672243) (lf 7453367409167124955186) (lf 140204444672243) (lf 140204444672243)) (lf 6715299469142098378768))) (node (node (node (lf 1216014782356914191) (lf 8043600154838469885976) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 135801968418983) (lf 9372063014101892137072) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 1098956382189453326) (lf 5973401625) (lf 5973401625)) (lf 3350935)) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 1125988427595989014) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 1062940778772611098) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 98967590600869) (lf 8043744273325080887326) (lf 98967590600869) (lf 98967590600869)) (node (lf 113263121064130) (lf 141300398358596) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114456239) (lf 1125990074984235044) (lf 17114456239) (lf 17114456239)) (lf 3219847)) (node (node (lf 1564847) (lf 7822320302841473335342) (lf 1564847) (lf 1564847)) (node (lf 13893165199) (lf 747672311913824264) (lf 13893165199) (lf 13893165199)) (node (lf 113643749955258445950812216) (lf 1098976173398753330) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6198808653873847435288))) (node (node (node (lf 10035389090458612408334) (lf 9371846792941266337816) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 3825541145) (lf 1157533965012746248) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 738672809240461334) (lf 67626206978075) (lf 67626206978075)) (lf 3211543)) (node (node (lf 1270064576834273307) (lf 6420223629252828135454) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325175) (lf 129753177489434) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 1107996566926999578) (lf 2105567) (lf 2105567)) (lf 3490121)) (node (node (lf 89462576903014139050622984) (lf 7379508369780556333096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455598217) (lf 1098989370558283850) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 882796793409601574) (lf 16577880275) (lf 16577880275)) (lf 878294296514854936)) (node (node (lf 11879702673) (lf 9372026952319524274228) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 8707809033486695284744) (lf 1728595) (lf 1728595)) (node (lf 1702428837122097210) (lf 7748542346939895201862) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7895918115857467949080)))) (node (node (node (node (lf 4899086345) (lf 9371702677753190219800) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864371) (lf 9371927876426256826426) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804037) (lf 9002749776382260445198) (lf 14832804037) (lf 14832804037)) (node (lf 9445872513900345131196) (lf 9076861049233799479378) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295474329) (lf 6715326497336932417564) (lf 14295474329) (lf 14295474329)) (node (lf 138001394393267) (lf 1157540562485264398) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369941) (lf 882787997316579350) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 52231030431767) (lf 8043591150937750011934) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 909818394999078950) (lf 1515681) (lf 1515681)) (node (lf 16443547813) (lf 801730900605157412) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 7305550239107557474312) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104664461493) (lf 9002956955159259398182) (lf 139104664461493) (lf 139104664461493)) (lf 1144021519950659638))) (node (node (node (lf 13758734481) (lf 9371729699350954491928) (lf 13758734481) (lf 13758734481)) (node (lf 31339772796951) (lf 9372081008709192351820) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 882783599270068238) (lf 135804116164759) (lf 135804116164759)) (lf 1056895)) (node (node (lf 1252047979033116695) (lf 6862972507520915324956) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107741) (lf 1157533965952270358) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 945846087204503578) (lf 6376087631) (lf 6376087631)) (lf 3162419)) (node (node (lf 1319069) (lf 9150422816960100646942) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 1157536166854606898) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129722466349) (lf 909817291662245924) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 1098953083653931016) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775308983) (lf 7748524321546269409330) (lf 136905775308983) (lf 136905775308983)) (lf 6862900443329807499280))) (node (node (node (lf 113811198713999) (lf 7379535382582227583000) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010591510958326464662) (lf 141301337702433) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 747680004065935382) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 10268893321) (lf 9371846795140289593372) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 91270269943834) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 882803388063301658) (lf 14966972575) (lf 14966972575)) (lf 3473729)) (node (node (lf 1368103) (lf 9371927861033094037534) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1157540566243360838) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084542638) (lf 7231925408891845099558) (lf 139654084542638) (lf 139654084542638)) (lf 3342715)) (node (node (lf 12819226767) (lf 9371864819434403758126) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 9224119709167897591816) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554745) (lf 9076689904751377694788) (lf 136905775554745) (lf 136905775554745)) (lf 7600761203478323494936))) (node (node (node (lf 11879456905) (lf 7896134288639582126104) (lf 11879456905) (lf 11879456905)) (node (lf 12416639145) (lf 141296371826696) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 6567788570245471715350) (lf 67626072694811) (lf 67626072694811)) (lf 3375385)) (node (node (lf 1279072873855819802) (lf 7379454321087469649950) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 9371806279240076607646) (lf 135250735710234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105565) (lf 135247849914394) (lf 2105565) (lf 2105565)) (lf 3260747)) (node (node (lf 92919941079177) (lf 8043591156435308150824) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819656) (lf 1157554860700041298) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007157) (lf 9224254833649393369126) (lf 2007157) (lf 2007157)) (lf 981891931351760920)) (node (node (lf 16174686381) (lf 7822320307239519846454) (lf 16174686381) (lf 16174686381)) (node (lf 185823505580115) (lf 1107960283043528712) (lf 185823505580115) (lf 185823505580115)) (node (lf 139105067032763) (lf 945864780378947654) (lf 139105067032763) (lf 139105067032763)) (lf 9297870665461944008728)))) (node (node (node (node (lf 40134926016521) (lf 7895981166252251250712) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136882) (lf 9372062984415078187066) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470487) (lf 7453232281387094294542) (lf 52232641470487) (lf 52232641470487)) (lf 2089087)) (node (node (lf 116558702772370) (lf 7822131141761518780444) (lf 116558702772370) (lf 116558702772370)) (node (lf 16845856947) (lf 1157559254183215118) (lf 16845856947) (lf 16845856947)) (node (lf 8389369885) (lf 909809595080851478) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 122608365592719) (lf 7822239229252087496734) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105505) (lf 141298385092646) (lf 2105505) (lf 2105505)) (node (lf 860231) (lf 9224173767756588924964) (lf 860231) (lf 860231)) (lf 3473761)) (node (node (lf 11879686309) (lf 9150485872852442087464) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849541) (lf 6124994647185017716744) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150688575524852891828) (lf 1098969576328986662) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 981897981551394894))) (node (node (node (lf 13691617424) (lf 7896017195049270280216) (lf 13691617424) (lf 13691617424)) (node (lf 65424633258007) (lf 9372081013107238862932) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 891790798524825614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 100615985504407) (lf 6863008536317934354460) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 88520753217558) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 1107975676205760538) (lf 6376054815) (lf 6376054815)) (lf 3309875)) (node (node (lf 29140078370853) (lf 7600959365160463040542) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 1157554858552557618) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104127590605) (lf 9224281854147646013476) (lf 139104127590605) (lf 139104127590605)) (lf 3252619)) (node (node (lf 11879702671) (lf 9371927868729675431980) (lf 11879702671) (lf 11879702671)) (node (lf 114912858267791) (lf 7748371176069194350600) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144050661371822294) (lf 909824988243640370) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9297969740255699828752))) (node (node (node (lf 113261375783055) (lf 7527172385566955733016) (lf 113261375783055) (lf 113261375783055)) (node (lf 9076653869361651826838) (lf 725157614459142152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1062931982679490582) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 14563877001) (lf 8855419025868775440412) (lf 14563877001) (lf 14563877001)) (node (lf 8523341871) (lf 141300398063642) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 107759119400986) (lf 761937) (lf 761937)) (lf 3178821)) (node (node (lf 11678318759) (lf 7600833269868454576168) (lf 11678318759) (lf 11678318759)) (node (lf 57729259986953) (lf 1062958374515998790) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161131920359472) (lf 801732000116785190) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506557)) (node (node (lf 3288703017) (lf 7379517383576880857140) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 801715507442368520) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 945863680867319876) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6420178589958019465240))) (node (node (node (lf 1466515) (lf 9371873814539030609944) (lf 1466515) (lf 1466515)) (node (lf 12416622745) (lf 1157560353292206088) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 7748380190965030502422) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 1548445) (lf 7895963155152276619294) (lf 1548445) (lf 1548445)) (node (lf 1056829) (lf 747687708901818404) (lf 1056829) (lf 1056829)) (node (lf 1777825) (lf 7305658340891777351716) (lf 1777825) (lf 1777825)) (lf 3490125)) (node (node (lf 101716168319113) (lf 7896026211044618059816) (lf 101716168319113) (lf 101716168319113)) (node (lf 181424653697099) (lf 134151224066152) (lf 181424653697099) (lf 181424653697099)) (node (lf 1675407239156768820) (lf 8707755006783841157158) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 878294296917508126)) (node (node (lf 32439284441139) (lf 9371873831031705026614) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929188018558074372242) (lf 8707538820807587446798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144052860663316666) (lf 1107994367903989830) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 6641584554839210524696))))) (node (node (node (node (node (lf 1589394) (lf 7600815246673852039192) (lf 1589394) (lf 1589394)) (node (lf 133603213615283) (lf 9372080996614564446262) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 6125057700878335901710) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084797) (lf 1098989367538286666) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537345171) (lf 9372026936926361485336) (lf 10537345171) (lf 10537345171)) (node (lf 1531963) (lf 1157516373229092878) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 9224119716864478986262) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3293467)) (node (node (lf 34636696870935) (lf 7379472335485979164702) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 90170758856740) (lf 1564833) (lf 1564833)) (node (lf 1876163) (lf 9002758795676143108132) (lf 1876163) (lf 1876163)) (lf 3277139)) (node (node (lf 828759099802173576) (lf 7600896320263237877800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113263389532354) (lf 141304022384744) (lf 113263389532354) (lf 113263389532354)) (node (lf 134706483601589) (lf 909818391173873702) (lf 134706483601589) (lf 134706483601589)) (lf 981891932425502760))) (node (node (node (lf 110512261243017) (lf 7527055291976643887128) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702322573477) (lf 9371909869724328706120) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 7305712371992677990414) (lf 65426780905495) (lf 65426780905495)) (lf 17114816759)) (node (node (lf 30238650343447) (lf 9297870667660967264284) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 1157515274254319638) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 1107967979624923158) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 8191210140627843072142) (lf 9297978755151535980574) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 1125991177113255974) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 7748524313849688014884) (lf 8121098345) (lf 8121098345)) (lf 3260781)) (node (node (lf 1548461) (lf 9150512894450206359592) (lf 1548461) (lf 1548461)) (node (lf 14832738501) (lf 9002686722688942260232) (lf 14832738501) (lf 14832738501)) (node (lf 69827109511223) (lf 9224434977634488516646) (lf 69827109511223) (lf 69827109511223)) (lf 1144034165206794330))) (node (node (node (lf 43432789811215) (lf 7600878297068635340824) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 9298276025712291807322) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8707773007988211138574) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 963870386017198226) (lf 7822257242551085383708) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 1157559254720086038) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 909818389160312858) (lf 14967070927) (lf 14967070927)) (lf 3506487)) (node (node (lf 125905692598437) (lf 9371864810638310735902) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839118407) (lf 1157533969039278148) (lf 5839118407) (lf 5839118407)) (node (lf 17114734799) (lf 1062939679261524004) (lf 17114734799) (lf 17114734799)) (lf 3506553)) (node (node (lf 11745419407) (lf 8043618181331607306286) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 7305658325498614562824) (lf 13893197967) (lf 13893197967)) (node (lf 66528440393833) (lf 9076743938051301589042) (lf 66528440393833) (lf 66528440393833)) (lf 9372026932528314974224))) (node (node (node (lf 44531361898505) (lf 8855337958876459368472) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639543) (lf 801729253485199368) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 7305649325995941199894) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 50031738740763) (lf 9372062967922403770396) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 141301337702426) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 1107994367903711258) (lf 1827037) (lf 1827037)) (lf 3342663)) (node (node (lf 22542605918217) (lf 7895990182247599030312) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1126008769299300422) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 7305793449980110340134) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 7583703057) (lf 7896107282434980642868) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 909801898499457032) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 1107993268392362052) (lf 69827377979451) (lf 69827377979451)) (lf 7526983234382605828120)))) (node (node (node (node (lf 1122313) (lf 8855193843688383250456) (lf 1122313) (lf 1122313)) (node (lf 1089973376486105234) (lf 8855419042361449857082) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14295916741) (lf 7748371179367729233934) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792886373586534460) (lf 1062964968028962898) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14295474323) (lf 6346391615862070296604) (lf 14295474323) (lf 14295474323)) (node (lf 67623924949019) (lf 891801246435426318) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 9076599807470062682134) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 52231030431771) (lf 8043564129339985739806) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 801732003941990438) (lf 1548449) (lf 1548449)) (node (lf 15906676933) (lf 7305712384087305895972) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 1425580) (lf 9297996775047603634216) (lf 1425580) (lf 1425580)) (node (lf 44535388921925) (lf 1126029660020228204) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641205941) (lf 9224281855247157641254) (lf 136905641205941) (lf 136905641205941)) (lf 981891933230809140))) (node (node (node (lf 109962438312073) (lf 8043564126041450856472) (lf 109962438312073) (lf 109962438312073)) (node (lf 16443154597) (lf 9371900864724097204300) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415255) (lf 9002812826777043746830) (lf 135804250415255) (lf 135804250415255)) (lf 17114783935)) (node (node (lf 1252030385236410391) (lf 7600815248872875294748) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107765) (lf 882794047717539862) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 882795691481792538) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 270361) (lf 7896044219945569435678) (lf 270361) (lf 270361)) (node (lf 5704851525) (lf 891810593559330866) (lf 5704851525) (lf 5704851525)) (node (lf 1941613) (lf 9076689887159191650340) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 12684992677) (lf 9298140890235679752232) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 909801896485797896) (lf 1695823) (lf 1695823)) (node (lf 136905775538359) (lf 7748515314347014651954) (lf 136905775538359) (lf 136905775538359)) (lf 5829873768000938803216))) (node (node (node (lf 1216014783430656015) (lf 9150404799263056248856) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135801968418967) (lf 9372081028500401651824) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901717) (lf 1107963581578412046) (lf 8120901717) (lf 8120901717)) (lf 3416479)) (node (node (lf 10330573028833030774806) (lf 9150422815860589019164) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341807) (lf 90170758299674) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 1098969576328445978) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 125355869667493) (lf 8855419026968287068190) (lf 125355869667493) (lf 125355869667493)) (node (lf 117661167575234) (lf 1157554859760517188) (lf 117661167575234) (lf 117661167575234)) (node (lf 17047617742) (lf 9003074047650059616292) (lf 17047617742) (lf 17047617742)) (lf 3244411)) (node (node (lf 1433743) (lf 7896107279136445759534) (lf 1433743) (lf 1433743)) (node (lf 14966972559) (lf 8707610875103090622472) (lf 14966972559) (lf 14966972559)) (node (lf 113643749955258445145505848) (lf 1107983372787712050) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6420169582758764707864))) (node (node (node (lf 82209907429036952849072136) (lf 7600977376260437671960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 909815644542287880) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 8707601875600417259542) (lf 67626341195803) (lf 67626341195803)) (lf 3227927)) (node (node (lf 1270064576834289691) (lf 6641584558137745408030) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819226783) (lf 141303082745882) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 115455700910106) (lf 1826977) (lf 1826977)) (lf 3162443)) (node (node (lf 89464347826477860678565896) (lf 7600869298665473605672) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 1157560357721391178) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880243) (lf 8707745999584586399782) (lf 16577880243) (lf 16577880243)) (lf 878297595049787416)) (node (node (lf 16174686383) (lf 9372080995515052818484) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 9076743914961557405704) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936633724986) (lf 909835983359918150) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043492068447412797464)))) (node (node (node (node (lf 2751668233) (lf 6420241640352802766872) (lf 2751668233) (lf 2751668233)) (node (lf 64325524299827) (lf 9298239979323086733370) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443416773) (lf 6567788565847425204238) (lf 16443416773) (lf 16443416773)) (node (lf 9445872513900345000124) (lf 1099008059235991656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14295670937) (lf 6862900449926877265948) (lf 14295670937) (lf 14295670937)) (node (lf 16845873339) (lf 88520216346638) (lf 16845873339) (lf 16845873339)) (node (lf 6241820701) (lf 891795196571336726) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 86441664369572614550765582) (lf 6863008537417445982238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 1157536166049300518) (lf 2105529) (lf 2105529)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 1351112876781576228) (lf 7822320299542938452008) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 12249124504285802504260) (lf 639585920856735752) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9298276040563618513108) (lf 9076743931454231822374) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 981891933633462330))) (node (node (node (lf 13758734493) (lf 6715425574329711493144) (lf 13758734493) (lf 13758734493)) (node (lf 34638307680279) (lf 9372026966613175435342) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 8707745986390446866446) (lf 135804653068487) (lf 135804653068487)) (lf 1056893)) (node (node (lf 87421443301523) (lf 6862999529118679597084) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107381) (lf 909815645481811990) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 90166933094426) (lf 8523604059) (lf 8523604059)) (lf 3195187)) (node (node (lf 1319065) (lf 9297996769550045495326) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 945853789087875122) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792233005) (lf 8707773020082839044132) (lf 68726792233005) (lf 68726792233005)) (lf 3539313)) (node (node (lf 1360121175547961382) (lf 9371765739143089799212) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 114912858300615) (lf 6125057697579801018376) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310421719) (lf 891810589734125618) (lf 140204310421719) (lf 140204310421719)) (lf 8043492064049366286352))) (node (node (node (lf 113811198828687) (lf 7600896311467144855576) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925158) (lf 17247830049) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 909809593067192342) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 101715094462601) (lf 9371864809538799108124) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 141298384551962) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 97863514603546) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 3691372583) (lf 9372026940224896368670) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 108862456528966) (lf 48933166964805) (lf 48933166964805)) (node (lf 17047339182) (lf 7305712385186817523750) (lf 17047339182) (lf 17047339182)) (lf 3375485)) (node (node (lf 3288719405) (lf 8043708253324154880046) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 7231925392399170682888) (lf 7583965261) (lf 7583965261)) (node (lf 136905775325369) (lf 7748542345840383574084) (lf 136905775325369) (lf 136905775325369)) (lf 8043483061248158040088))) (node (node (node (lf 14026940553) (lf 8043708241229526974488) (lf 14026940553) (lf 14026940553)) (node (lf 12416639129) (lf 1157554855733985288) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 7231871356900223533078) (lf 67626072629275) (lf 67626072629275)) (lf 3408153)) (node (node (lf 10478164998020239958042) (lf 7527028273677414498334) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 141303753916442) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 137447141605402) (lf 1810593) (lf 1810593)) (lf 3293515)) (node (node (lf 97318121824393) (lf 7379517376979811090472) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211803272) (lf 1108000967859552338) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727597867093) (lf 7453376409769309945894) (lf 68727597867093) (lf 68727597867093)) (lf 878288799225069596)) (node (node (lf 11879653521) (lf 9150485880549023481910) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 1125974681821446152) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578857147) (lf 9224317901636362715206) (lf 140204578857147) (lf 140204578857147)) (lf 9371657641756916432920)))) (node (node (node (node (lf 40134926082057) (lf 6641611576436974796824) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 9372080998813587701818) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003847) (lf 7748380186566983991310) (lf 65426781003847) (lf 65426781003847)) (lf 14093889002893577470014)) (node (node (lf 116560313385106) (lf 7895918118056491204636) (lf 116560313385106) (lf 116560313385106)) (node (lf 1126004373065261234) (lf 1157560353694859278) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853205) (lf 8707773012386257649686) (lf 14832853205) (lf 14832853205)) (lf 3326245)) (node (node (lf 855771900802154638) (lf 7896026205547059920926) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9445588753034933305504) (lf 1157554857747251238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 860199) (lf 7748515306650433257508) (lf 860199) (lf 860199)) (lf 3490145)) (node (node (lf 1450157) (lf 9298059825442386935848) (lf 1450157) (lf 1450157)) (node (lf 13758980293) (lf 7231799291609604079624) (lf 13758980293) (lf 13758980293)) (node (lf 9298262528114529304756) (lf 1107976775717945382) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 981902379597906006))) (node (node (node (lf 13691617436) (lf 9297969744653746339864) (lf 13691617436) (lf 13691617436)) (node (lf 65425170161687) (lf 9372026971011221946454) (lf 65425170161687) (lf 65425170161687)) (node (lf 8191327264458147414166) (lf 8707754993589701623822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 118208171532435) (lf 8043600157037493141532) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 141297311350806) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1125990074983677978) (lf 8523604047) (lf 8523604047)) (lf 3326259)) (node (node (lf 3020234789) (lf 7822320294045380313118) (lf 3020234789) (lf 3020234789)) (node (lf 1026937276964839618) (lf 1157559256599134258) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1135039063399366860) (lf 945846088681275428) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375481)) (node (node (lf 1450159) (lf 9372026947921477763116) (lf 1450159) (lf 1450159)) (node (lf 122609439695047) (lf 738665112659066888) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144050661371822262) (lf 9002920932959310135346) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371765723749927010320))) (node (node (node (lf 927837191354318991) (lf 7600959361861928157208) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653868811560468630) (lf 725162012505718792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 1098960780235325462) (lf 14564384921) (lf 14564384921)) (lf 3293455)) (node (node (lf 7969822190145161576584) (lf 9150566931048665137180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 108862456250394) (lf 8523341855) (lf 8523341855)) (node (lf 1056861) (lf 1107993268392067098) (lf 1056861) (lf 1056861)) (lf 3227973)) (node (node (lf 12215189671) (lf 6641611585233067819048) (lf 12215189671) (lf 12215189671)) (node (lf 57729259970569) (lf 1157554859894734918) (lf 57729259970569) (lf 57729259970569)) (node (lf 111225898279994892218925104) (lf 8707664934791293583398) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539325)) (node (node (lf 3288702993) (lf 9371765743541136310324) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 9002812823478508863496) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 9076743947946906239044) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6641539518842936737816))) (node (node (node (lf 1728659) (lf 7896161310237346398232) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 725162012908371982) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 747680008495218710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522841)) (node (node (lf 1810589) (lf 8043537107742221467678) (lf 1810589) (lf 1810589)) (node (lf 96718788214909369626001440) (lf 801730904430362660) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 7453232293481722200100) (lf 2105553) (lf 2105553)) (lf 3359055)) (node (node (lf 6789194545579406164104) (lf 8043600163634562908200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 141303619682408) (lf 181425459003467) (lf 181425459003467)) (node (lf 1675407238955171892) (lf 9002902911963730853926) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878300893987373086)) (node (node (lf 168228903354419) (lf 9371900852629469298742) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929206032956583854226) (lf 747675606019424270) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135045111048782010) (lf 1126008766681907270) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 303113) (lf 7822176175558769311768) (lf 303113) (lf 303113)) (node (lf 102816619585683) (lf 7896107285733515526202) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200349672429731908) (lf 6567779558648170446862) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727732019261) (lf 1107996566927245386) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12147957907) (lf 9372062965723380514840) (lf 12147957907) (lf 12147957907)) (node (lf 33539064487963) (lf 801729253887852558) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967331868874) (lf 7305712376390724501526) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326235)) (node (node (lf 52228882915351) (lf 8043555122140730982430) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 141298250874916) (lf 2105535) (lf 2105535)) (node (lf 1990851) (lf 9076545771971115532324) (lf 1990851) (lf 1990851)) (lf 3293523)) (node (node (lf 828759099802157192) (lf 7822257249148155150376) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119860459299010) (lf 1099008062255956076) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104933028069) (lf 8707773021182350671910) (lf 139104933028069) (lf 139104933028069)) (lf 981891932693938220))) (node (node (node (lf 92369178460297) (lf 7600842268271616311320) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443154611) (lf 9372026963314640552008) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215151126) (lf 7453286324582622838798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114816735)) (node (node (lf 47830836387863) (lf 9371657643955939688476) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 747686058896179222) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 9224434968838395494422) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 1318945) (lf 9371765731446508404766) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1157562554328760358) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 891802893152731172) (lf 66528037642313) (lf 66528037642313)) (lf 3342701)) (node (node (lf 15906349229) (lf 7896161319033439420456) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 9224047651573859532808) (lf 15906480325) (lf 15906480325)) (node (lf 66528440148023) (lf 9076897053841562697766) (lf 66528440148023) (lf 66528440148023)) (lf 1144046259834699888))) (node (node (node (lf 43433863553039) (lf 7822239225953552613400) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669463) (lf 9372063002007264231514) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 945833994053369870) (lf 5973401685) (lf 5973401685)) (lf 3285391)) (node (node (lf 963870386419859607) (lf 7896044218846057807900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 1107974029086474262) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 945847186716147738) (lf 17114587355) (lf 17114587355)) (lf 3522871)) (node (node (lf 125906229469349) (lf 8043708244528061857822) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468220762757857351) (lf 945863684692525124) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114734767) (lf 1098968476817358884) (lf 17114734767) (lf 17114734767)) (lf 3539321)) (node (node (lf 1433767) (lf 7527172397661583638574) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 7453232278088559411208) (lf 14966972615) (lf 14966972615)) (node (lf 66528440393817) (lf 9224317890641246437426) (lf 66528440393817) (lf 66528440393817)) (lf 9372080975723843518480))) (node (node (node (lf 44533509398537) (lf 9150485864056349065240) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639449) (lf 882794046778015752) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 7453223278585886048278) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 1270046982769180699) (lf 9372080982320913285148) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292335) (lf 10805379098) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 1126008766681628698) (lf 1827033) (lf 1827033)) (lf 3424585)) (node (node (lf 57727112241161) (lf 9150368779262130241576) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 111061479784522) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 7453367402570055188518) (lf 16443662515) (lf 16443662515)) (lf 3539327)) (node (node (lf 11879702701) (lf 9371864822732938641460) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 8707773004689676255240) (lf 16174948553) (lf 16174948553)) (node (lf 68727731871803) (lf 1126007667170279492) (lf 68727731871803) (lf 68727731871803)) (lf 7600770210677578252312)))) (node (node (node (node (lf 1677860873) (lf 9150341748868272947224) (lf 1677860873) (lf 1677860873)) (node (lf 1089973376620322962) (lf 9150566947541339553850) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443416787) (lf 738668411193950222) (lf 16443416787) (lf 16443416787)) (node (lf 139105067245789) (lf 1098993765584797778) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14295670931) (lf 6420178592157042720796) (lf 14295670931) (lf 14295670931)) (node (lf 94905178124558541550665754) (lf 909815644944941070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 7305793441184017317910) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 34636696838159) (lf 6862999530218191224862) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 891803996489564198) (lf 2105533) (lf 2105533)) (node (lf 15906676901) (lf 7453286336677250744356) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 1523884) (lf 9371783751342576058408) (lf 1523884) (lf 1523884)) (node (lf 51132458688581) (lf 1157562559026380908) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905641074869) (lf 945847188192903206) (lf 136905641074869) (lf 136905641074869)) (lf 963877534855512118))) (node (node (node (lf 11611119761) (lf 9150368770466037219352) (lf 11611119761) (lf 11611119761)) (node (lf 9002857885867424759972) (lf 9372026965513663807564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 7305793436785970806798) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099733975230)) (node (node (lf 1252047977422454807) (lf 9371702679952213475356) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 1157532866440626198) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 891802890870751258) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157533967831318578) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727060930637) (lf 9224263839749136498724) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 15906218149) (lf 9371927866530652176424) (lf 15906218149) (lf 15906218149)) (node (lf 44535523139599) (lf 74773770223624) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204444672215) (lf 882803390479368242) (lf 140204444672215) (lf 140204444672215)) (lf 6862891436130552741904))) (node (node (node (lf 1216014783430770703) (lf 9297978751853001097240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135802505322663) (lf 9372081032898448162936) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1125977980356329486) (lf 5973385241) (lf 5973385241)) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 9297996768450533867548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 90168610816026) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 1107976775717404698) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 125356406538405) (lf 9150566932148176764958) (lf 125356406538405) (lf 125356406538405)) (node (lf 117661570228418) (lf 1157560357318737988) (lf 117661570228418) (lf 117661570228418)) (node (lf 17047617710) (lf 9224434976534976888868) (lf 17047617710) (lf 17047617710)) (lf 3277179)) (node (node (lf 12819226791) (lf 8043681231726390607918) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 9002758780282980319240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955257345633878072) (lf 7748524331441874059332) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6862891440528599253016))) (node (node (node (lf 10035389090458612408328) (lf 9371864807339775852568) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639513) (lf 945844441561317384) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 9002749780780306956310) (lf 67626072694859) (lf 67626072694859)) (lf 3277079)) (node (node (lf 1286173) (lf 6715371534432717832222) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 134151224066074) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 129749620686874) (lf 1810649) (lf 1810649)) (lf 3195211)) (node (node (lf 97318121824421) (lf 7822230227550390878248) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211819716) (lf 115459526295634) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16846315731) (lf 9002893904764476096550) (lf 16846315731) (lf 16846315731)) (lf 900827138058944536)) (node (node (lf 11879686313) (lf 7379535399074901999670) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 1062924286098735112) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204713140443) (lf 8707773038774536716358) (lf 140204713140443) (lf 140204713140443)) (lf 8855148807692109463576)))) (node (node (node (node (lf 22541666230281) (lf 7379472332187444281368) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 9372026955618059157562) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 7231871352502177021966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872513899808129212) (lf 1108015258624950376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14295670941) (lf 7379409283991684235292) (lf 14295670941) (lf 14295670941)) (node (lf 12819325107) (lf 141296774479886) (lf 12819325107) (lf 12819325107)) (node (lf 8389369933) (lf 8707754997987748134934) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 105014031999119) (lf 7379517371482252951582) (lf 105014031999119) (lf 105014031999119)) (node (lf 1450145) (lf 945847192018108454) (lf 1450145) (lf 1450145)) (node (lf 1099008066820014244) (lf 9002812838871671652388) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408225)) (node (node (lf 1351139265865949220) (lf 7896107275837910876200) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 114912724082885) (lf 675614712641273864) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298276040563618513076) (lf 9224317884044176670758) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 981894683016511560))) (node (node (node (lf 11544002704) (lf 7379508360984463310872) (lf 11544002704) (lf 11544002704)) (node (lf 30239992635415) (lf 9372081009808703979598) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 9002893891570336563214) (lf 135804653068439) (lf 135804653068439)) (lf 1056889)) (node (node (lf 100615582834835) (lf 8043591149838238384156) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107373) (lf 1157536164975558678) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 1062939679260966938) (lf 6376087583) (lf 6376087583)) (lf 3227955)) (node (node (lf 1319057) (lf 9371783745845017919518) (lf 1319057) (lf 1319057)) (node (lf 954875284611965122) (lf 141299190399026) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1639378441399271468) (lf 9002920925262728740900) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3277173)) (node (node (lf 11142112670088899641358) (lf 9371783753541599313964) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 6567779555349635563528) (lf 14027448523) (lf 14027448523)) (node (lf 140204310421687) (lf 9076689894855773044786) (lf 140204310421687) (lf 140204310421687)) (lf 6715371526736136437776))) (node (node (node (lf 95668115996815) (lf 7896044216647034552344) (lf 95668115996815) (lf 95668115996815)) (node (lf 9076653869361651925142) (lf 141303082745889) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 945838390623027222) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 119307280507017) (lf 8043735265026314502172) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341879) (lf 97867339808794) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 1098976173398310938) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 1324087980348211239) (lf 9372080983420424912926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 108860309045318) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722695761) (lf 7453286337776762372134) (lf 62129722695761) (lf 62129722695761)) (lf 3391869)) (node (node (lf 3288719377) (lf 9372026949020989390894) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 7305712368694143107080) (lf 7583965257) (lf 7583965257)) (node (lf 136905641107641) (lf 909834883848290372) (lf 136905641107641) (lf 136905641107641)) (lf 6198817661073102192664))) (node (node (node (lf 7674638256168252850312) (lf 9150512885654113337368) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 1098966828892192776) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 7305658333195195957270) (lf 138003542139083) (lf 138003542139083)) (lf 3424537)) (node (node (lf 10478164998020239958042) (lf 7600815249972386922526) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516145) (lf 137449758998554) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 6567788577942053109796) (lf 1777873) (lf 1777873)) (lf 3342667)) (node (node (lf 101716168335497) (lf 7600878305864728363048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1157560358258262098) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 7748524314949199642662) (lf 68727597867061) (lf 68727597867061)) (lf 878304192388087836)) (node (node (lf 16174686377) (lf 9371846809433940754486) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056162730178) (lf 9003074032256896827400) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144052860663513306) (lf 1062958370959196230) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 6346436649659320827928)))) (node (node (node (node (lf 92919001391241) (lf 6715398552731947221016) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622771) (lf 9371864833728054919240) (lf 12416622771) (lf 12416622771)) (node (lf 47834326425623) (lf 747675610448707598) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186634616894)) (node (node (lf 116560313417874) (lf 8043492070646436053020) (lf 116560313417874) (lf 116560313417874)) (node (lf 1548349) (lf 88520752578582) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 945838392099880982) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 999887088878010510) (lf 8043600158137004769310) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1614019) (lf 1098969579348983846) (lf 1614019) (lf 1614019)) (node (lf 974919) (lf 882795693897973796) (lf 974919) (lf 974919)) (lf 3514795)) (node (node (lf 12684992677) (lf 9371846801737359360040) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 7305586267904576503816) (lf 14832738507) (lf 14832738507)) (node (lf 9298276040562678857908) (lf 1125991174495862822) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1144031966183538774))) (node (node (node (lf 112161730035856) (lf 6863008534118911098904) (lf 112161730035856) (lf 112161730035856)) (node (lf 65424633159703) (lf 9372081014206750490710) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 9002902898769591320590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105593)) (node (node (lf 118209782145171) (lf 9371765730346996776988) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 1062938032812687382) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 801731996492808218) (lf 6375989279) (lf 6375989279)) (lf 3391797)) (node (node (lf 3557105701) (lf 7896107270340352737310) (lf 3557105701) (lf 3557105701)) (node (lf 1630279) (lf 1107983375673507890) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366828) (lf 8707809048879858073636) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408249)) (node (node (lf 11879702695) (lf 9372062976718496792620) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9002749773083725561864) (lf 13893198023) (lf 13893198023)) (node (lf 1117028513516011702) (lf 9224281861844227407922) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043618164838932889616))) (node (node (node (lf 113261375897743) (lf 7822320290746845429784) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515577) (lf 1157507576733286408) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 6125057705276382412822) (lf 14564368585) (lf 14564368585)) (lf 3326223)) (node (node (lf 32437673631771) (lf 9298140883638609985564) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 111061479538714) (lf 12819325111) (lf 12819325111)) (node (lf 729169) (lf 909835981346619418) (lf 729169) (lf 729169)) (lf 3211591)) (node (node (lf 12215238823) (lf 6715398561528040243240) (lf 12215238823) (lf 12215238823)) (node (lf 99135754527527676485877768) (lf 1098987171535028294) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153054011597390000) (lf 9002812839971183280166) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3359103)) (node (node (lf 7583703085) (lf 8043618184630142189620) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 9076599799773481287688) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 9224317900536851087428) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 6715326495137909162008))) (node (node (node (lf 12013723795) (lf 8043744270026546003992) (lf 12013723795) (lf 12013723795)) (node (lf 12416524441) (lf 1157507577135939598) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867210) (lf 8707610882799672016918) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163)) (node (node (lf 14832607389) (lf 9150341752166807830558) (lf 14832607389) (lf 14832607389)) (node (lf 1564861) (lf 882795697723179044) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 7748380198661611896868) (lf 1712289) (lf 1712289)) (lf 3162451)) (node (node (lf 828759099802173604) (lf 9150404808059149271080) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 181425459019851) (lf 135250735710312) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905641320629) (lf 9076689888258703278118) (lf 136905641320629) (lf 136905641320629)) (lf 963877533244899358)) (node (node (lf 168229171789875) (lf 8043744286519220420662) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206034056095482002) (lf 801718802353176590) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144052310303523002) (lf 9076861042636729712710) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 565257) (lf 7895963151853741735960) (lf 565257) (lf 565257)) (node (lf 1089973376620331187) (lf 8043735281518988918842) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12544308438262711230532) (lf 7305649321597894688782) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329366109) (lf 9003074068540780544074) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295441555) (lf 9372080980121890029592) (lf 14295441555) (lf 14295441555)) (node (lf 67624059232283) (lf 882794047180668942) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810525) (lf 7748434234160559046678) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 34636696870927) (lf 9371720695450234617886) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 1062939682818326564) (lf 1548473) (lf 1548473)) (node (lf 16242213058) (lf 9224119724561060380708) (lf 16242213058) (lf 16242213058)) (lf 3342675)) (node (node (lf 12550791341) (lf 7896044225443127574568) (lf 12550791341) (lf 12550791341)) (node (lf 119860593516738) (lf 1157559260491448428) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104933028053) (lf 9002920926362240368678) (lf 139104933028053) (lf 139104933028053)) (lf 900827139535339566))) (node (node (node (lf 109961364504713) (lf 7822203197156533583896) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622757) (lf 9372062992111659581512) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215052822) (lf 7748434229762512535566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17114816703)) (node (node (lf 47832447000599) (lf 6420223628153316507676) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 1157516373765963798) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 747687700647411738) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 270367) (lf 7600896314765679738910) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 882803394304573490) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 8707755005684329529380) (lf 66528037642281) (lf 66528037642281)) (lf 3285391)) (node (node (lf 1941677) (lf 8043744278822639026216) (lf 1941677) (lf 1941677)) (node (lf 15906611405) (lf 738665108095582216) (lf 15906611405) (lf 15906611405)) (node (lf 69826975031351) (lf 9224471006431507546150) (lf 69826975031351) (lf 69826975031351)) (lf 1144052856904466556))) (node (node (node (lf 43433863667727) (lf 7896026202248525037592) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617327796375) (lf 9372081016405773746266) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 1062927584633618446) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 963870386419851410) (lf 8043618171436002656284) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 1157560354231730198) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 91266444738586) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 125906229502117) (lf 8043735266125826129950) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 107762944901188) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174932143) (lf 1107975676206317604) (lf 16174932143) (lf 16174932143)) (lf 3187075)) (node (node (lf 12819226767) (lf 7600959373956556062766) (lf 12819226767) (lf 12819226767)) (node (lf 122609439662223) (lf 7748380183268449107976) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440393785) (lf 1062947375842918450) (lf 66528440393785) (lf 66528440393785)) (lf 5829873772398985314328))) (node (node (node (lf 10035244966473436872712) (lf 9298059816646293913624) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8120639541) (lf 1157532865501102088) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7748371183765775745046) (lf 1794139) (lf 1794139)) (lf 3522833)) (node (node (lf 1270064574955225115) (lf 6346436652957855711262) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292319) (lf 17247830042) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 111057654333466) (lf 1827025) (lf 1827025)) (lf 3457353)) (node (node (lf 57727112224777) (lf 6715425583125804515368) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 141300801011786) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846348531) (lf 7748515307749944885286) (lf 16846348531) (lf 16846348531)) (lf 878288798956634136)) (node (node (lf 11879702697) (lf 9298140896832749518900) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 945830695518486536) (lf 14027399313) (lf 14027399313)) (node (lf 69827243499579) (lf 9076897070334237114436) (lf 69827243499579) (lf 69827243499579)) (lf 7822131139562495524888)))) (node (node (node (node (lf 2751602697) (lf 9297915701458217795608) (lf 2751602697) (lf 2751602697)) (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 8707601871202370748430) (lf 14564368581) (lf 14564368581)) (node (lf 139105067180253) (lf 1108000964973756498) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12147990681) (lf 6641539521041959993372) (lf 12147990681) (lf 12147990681)) (node (lf 12685107379) (lf 945844441963970574) (lf 12685107379) (lf 12685107379)) (node (lf 6241820749) (lf 7748515298953851863062) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 52228882882575) (lf 7379508364282998194206) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 1157533967026012198) (lf 1515697) (lf 1515697)) (node (lf 16443547845) (lf 7748434241857140441124) (lf 16443547845) (lf 16443547845)) (lf 3539287)) (node (node (lf 1523886) (lf 7527172394363048755240) (lf 1523886) (lf 1523886)) (node (lf 59928551710789) (lf 6124958618387998687240) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461525) (lf 8707809049979369701414) (lf 139104664461525) (lf 139104664461525)) (lf 981891933365026870))) (node (node (node (lf 13758603409) (lf 9297942723055982067736) (lf 13758603409) (lf 13758603409)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7748515294555805351950) (lf 118211661586583) (lf 118211661586583)) (lf 2105473)) (node (node (lf 1252047979033067543) (lf 9371720694350722990108) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107757) (lf 891801246972297238) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 909817289648668698) (lf 6376087639) (lf 6376087639)) (lf 3506479)) (node (node (lf 1319071) (lf 8855274911780210950174) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 909824992068845618) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727060930605) (lf 7748542328248197529636) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 15906349229) (lf 9372026945722454507560) (lf 15906349229) (lf 15906349229)) (node (lf 43435743043599) (lf 1062924286098096136) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 9076680887656518287410) (lf 140204444672183) (lf 140204444672183)) (lf 8043483056850111528976))) (node (node (node (lf 96217938927759) (lf 9371765728147973521432) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 88520216551438) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 738672804676976662) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 10330573028833030774792) (lf 9371783744745506291740) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 141298250317850) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 1125991174495322138) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 125356406571173) (lf 9298140884738121613342) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 945864784204152902) (lf 1646665) (lf 1646665)) (node (lf 16107815086) (lf 9076897052742051069988) (lf 16107815086) (lf 16107815086)) (lf 3309947)) (node (node (lf 11745419407) (lf 9150485876150976970798) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9076545756577952743432) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554777) (lf 891820485338775620) (lf 136905775554777) (lf 136905775554777)) (lf 7379400274593406222360))) (node (node (node (lf 9731956873) (lf 7822347312344609701912) (lf 9731956873) (lf 9731956873)) (node (lf 12416639157) (lf 1157540562082611208) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 9224110709665224228886) (lf 50033349713947) (lf 50033349713947)) (lf 3326231)) (node (node (lf 1279055281669775386) (lf 6862945487022662680606) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 17114325151) (lf 141303619682330) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 134148204068890) (lf 1810641) (lf 1810641)) (lf 3244363)) (node (node (lf 101716168335525) (lf 7896017203845363302440) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 141301337882706) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846315699) (lf 9076680881059448520742) (lf 16846315699) (lf 16846315699)) (lf 963877532842246168)) (node (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 1098953083654569992) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067229371) (lf 9224281872839343685702) (lf 139105067229371) (lf 139105067229371)) (lf 9150296712871999160344)))) (node (node (node (node (lf 40133852274697) (lf 7600833261072361553944) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 9298276008120105762874) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1761367) (lf 7305658328797149446158) (lf 1761367) (lf 1761367)) (node (lf 9445872510601273245884) (lf 1108019656671527016) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 98966516727954) (lf 7600770212876601507868) (lf 98966516727954) (lf 98966516727954)) (node (lf 16845889723) (lf 1098966829294845966) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 9076689879462610255894) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 122606218043535) (lf 7527091324072197799966) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 1157540564095877158) (lf 2105521) (lf 2105521)) (node (lf 974953) (lf 9076599815166644076580) (lf 974953) (lf 974953)) (lf 3440993)) (node (node (lf 11068532865974057410596) (lf 8043681228427855724584) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027432139) (lf 6051207670890045292552) (lf 14027432139) (lf 14027432139)) (node (lf 9298276040563618382004) (lf 1062940778773151782) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1144026468625399884))) (node (node (node (lf 13691486352) (lf 7600869289869380583448) (lf 13691486352) (lf 13691486352)) (node (lf 65424633258023) (lf 9372026969911710318676) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 9224254820455253835790) (lf 135804116066455) (lf 135804116066455)) (lf 1056881)) (node (node (lf 118207768879251) (lf 9297969746852769595420) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107357) (lf 945844442500841494) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 1098968476816801818) (lf 8523604055) (lf 8523604055)) (lf 3277107)) (node (node (lf 1351717) (lf 7527172388865490616350) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 1062947379399721010) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104396091565) (lf 9076707901557701165092) (lf 139104396091565) (lf 139104396091565)) (lf 3309941)) (node (node (lf 11879702695) (lf 9371864818334892130348) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 7453223270889304653832) (lf 14027448519) (lf 14027448519)) (node (lf 135805995245751) (lf 7748542335944778924082) (lf 135805995245751) (lf 135805995245751)) (lf 8043564121643404345360))) (node (node (node (lf 113260302041231) (lf 8043618169236979400728) (lf 113260302041231) (lf 113260302041231)) (node (lf 9076626847213796245654) (lf 141303619682337) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 82470351618070) (lf 14564384969) (lf 14564384969)) (lf 3211535)) (node (node (lf 12416393353) (lf 8043744272225569259548) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 107762944606234) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 909834881834975258) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 100617059377319) (lf 7379472340983537303592) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 141300532576326) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132188794928) (lf 7748434242956652068902) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3416479)) (node (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 7748434226463977652232) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284696) (lf 9224281871739832057924) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 6346391613663047041048))) (node (node (node (lf 1237139) (lf 9298086838244058185752) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 1157559253780561928) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 7453232285785140805654) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 1279072875734892573) (lf 7822176178857304195102) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1056831) (lf 141304022384666) (lf 1056831) (lf 1056831)) (node (lf 2105561) (lf 7231871364596804927524) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 97318121808009) (lf 7822239234749645635624) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486237360290627659) (lf 141303082745960) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528305913909) (lf 891803992664358950) (lf 66528305913909) (lf 66528305913909)) (lf 981891931620196380)) (node (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 675618016410648590) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144052860663513274) (lf 1098987168515031110) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 6420223625954293252120)))) (node (node (node (node (lf 110511187435657) (lf 6862972505321892069400) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058227) (lf 9150539933640156676168) (lf 12685058227) (lf 12685058227)) (node (lf 65426781003799) (lf 8707610878401625505806) (lf 65426781003799) (lf 65426781003799)) (lf 14093889002893577273406)) (node (node (lf 116560313417880) (lf 8855148809891132719132) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 141297310711830) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 1062931982680129558) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 999903581619609750) (lf 8855256897381701435422) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630403) (lf 1157559255793827878) (lf 1630403) (lf 1630403)) (node (lf 974887) (lf 9076680879959936892964) (lf 974887) (lf 974887)) (lf 3539297)) (node (node (lf 1417381) (lf 9371864816135868874792) (lf 1417381) (lf 1417381)) (node (lf 15906480331) (lf 7748308125674411048968) (lf 15906480331) (lf 15906480331)) (node (lf 2023543) (lf 9003074048749571244070) (lf 2023543) (lf 2023543)) (lf 1117012567442522202))) (node (node (node (lf 1171471) (lf 7379517368183718068248) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9298239996915272777818) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 9076689875064563744782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105585)) (node (node (lf 819742003801809042) (lf 7379535384781250838556) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 1157554856673509398) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 882796790993436698) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 1315079681447624741) (lf 9150485867354883948574) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5302198343) (lf 1157560356110778418) (lf 5302198343) (lf 5302198343)) (node (lf 1135039063399170220) (lf 9076743930354720194596) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3424633)) (node (node (lf 11879702671) (lf 9372080991117006307372) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 6567788562548890320904) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371592886) (lf 945853785262669874) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371864802941729341456))) (node (node (node (lf 1187857) (lf 7896107267041817853976) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 88519813054472) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 6567779563046216957974) (lf 14564368537) (lf 14564368537)) (lf 3408145)) (node (node (lf 50029859676187) (lf 9371927859933582409756) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 115459526115354) (lf 12819325103) (lf 12819325103)) (node (lf 1056857) (lf 945864778902454298) (lf 1056857) (lf 1056857)) (lf 3227975)) (node (node (lf 1384489) (lf 7379481348182792060968) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 1107994370789785670) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577896691) (lf 9076599816266155704358) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 3288670225) (lf 9297996781644673400884) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 891787499989942280) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 1062957271447568452) (lf 2056315) (lf 2056315)) (lf 6862900447727854010392))) (node (node (node (lf 14161207443) (lf 9150548914451132366872) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 88520215707662) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051474) (lf 9002758787979561713686) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244315)) (node (node (lf 1302559) (lf 6715389548831227346974) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 909817295487451172) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 747687705076613156) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195219)) (node (node (lf 792726454291169416) (lf 9371765736944066543656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410416455883) (lf 141303753916520) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664576213) (lf 9224263840848648126502) (lf 139104664576213) (lf 139104664576213)) (lf 981891931754414110)) (node (node (lf 168229171806259) (lf 9372026953419035902006) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 882783596853805070) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 945866979402203210) (lf 2072701) (lf 2072701)) (lf 7379454317788934766616))))))
set_option maxRecDepth 524288 in
private def p23875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14003812d00c60184007801109b61a9c08d87c71d831d9c75fc08b00053af616382e505da1f743f98ebb8c62243a37cc101001a002c0028007025a018c030800f0022136c353811b0f8e1be475cc7671d6b02240014197891e14c40cb490389ca0f3237cc101001a002c0028007025a018c030800f0022136c353811b0fb61f843ea87c712060a7418482c1058a1f5c3f886ab0fc60f8437c83730662053c0c246f98886115c230845d0fd21fbc3f382670aee124421046ab892a14cc0cbc19707261aac38e86f8920704b4030800d0202136c0058005000e018c00780110d4e046c3ed89030f8e04c43f087d50142017c18d81ed03ea079c3eb87ed1cf601143f286a38d4624fe09880fb127d1a8e31b82a7000a12b426184cf09921fac3f987e905b23ad405586690c8219f407285e70326187c4a086a29d6b097c2d38e8985f6394c6a0c6cb12831d7c3ae493f87ba1f6c27f844308ae118422e87e90fde026c3f3826700f615dc210803909121fac49bc37f08f9240e002862f0c7218ec31e87f30fe21fbc155857504ce086c35e864b0d9a0bec16782d501ca02ac33e87498e9219a244ac62f0c7218ec31e87f30fe21fbc16c87d18556099c3e5c5751d6d046e0058005000e04b40318061001e0034008810109b61a9c050803f025e046c08e82e705d60bbc74482c709ca139c26684d10f9622544818631121e1f4449b8821008a216a49ec5a30b4e21fa49dcd4108de34e249bc089001639ac1a6836e921f0a7c12f81f905f63ad410b49039062011443c4895903a011442147d19036011441b47cb8f9601143e846a7814200fc0998e730886139427b845f08c6119422d811d11e224f449d893f112a18d4047890f0aee099c3538421091e124449b8941058a0c6c163803312060a9c75bc21b05f63ad635e87570d99108631a84070e12192c38a873d09c210842e446a783da240c153821b0d7e193435381929d67061c3eb4eb1830e239a757c4610bb53ab616e82df02b93a962388e9d87e21ce607587010cff1ce433f4e8b9d1600da74dc3011d330614748c14100693a061f2855c9cdf104c11646a99cde19a2346c68d0c9e1aa40c948ef8a26053a26dc0ed02020284008800d001e0184096805f007e00140058e99006a00dc740825d05fe0c1c1898e8f11de1f5413b82710fb61f741548e911d0e061c0d387d905a2398c26d87f1043615c47414e9185523a6a477c25d04f209f413982811d3a23bc47e88ed11d6061c15488e905a2021c26d88f70aee086a740c05f01da00d4096803f1d223a041808ea50faa067c0bd81c102ba3aae16e818e9d4b39cc752808508c60aa44874e818336068c0cf81851d013aa60998e7309ee0c6a753c14103093a2e1f0809f08ba3a2a752ce73010a021c2318465121e24ec49f8267092615dc750c0f704361a2c3a086be9d3303b408080a100220034007803f00163a6417f8e8f1d421f5413b80969d47159c2834ea184fa1de40014e9980be3a4475080ed006a067c0cd8e7308c63a62750c76700053a4601f812f02363a240708e909d3f050415d822c9d3b0a8c12e827904fa09cc47588ed1d3707e416484db042d3a660c288f09d2f0aec0f6831a9d2b14340a74e9382ba060a748c303007e047417584e5098e1344739882b008a21ca747c12f02353a3622e83e11d170cbc1b94e89860600fc08e82e105d613942688e7310a6011440f4e8791de09f43ef4e858d1e0bec32886d29d0712a430b499b901e39d44cd4e819d02046c18d87d509ee39ca740c12f02661f5273fc31f000539f6113816f029939ee4848e750fb139e61f986ef8dde19a273bc50b0a0d39d6099846301b539ce09980da9ce304bc170811a8caf0de432b8e6f8e921bb2736c6011cc939ae18e80029cd30dec733c69b0e01399607585e90d061c443a74e6385623942730c3210005397e39c8658870f0c841c34e5d8646000a72dc07b000539662b785069caf0a640c74e558c461702310c6230a9512ee31884bb0c41394e31886209ca318cc24c82fb01ee1b34727c7570d11393631b855905f61cb439786d08c8b03ac34086450de20df2725c7010e971ce43a54e49833e00d2723c5110a0d39162b585069c8701e400147478ebe1c2a37dc75f0df50d3618f834c8e6f0fc4382857b0c8e1cda390c7470e4138f6115814e89b71af435f864b0c9a1b3434582fb09b603da336c7270cd9274631f863b0c72275c4ea852d13a12cb631d8639165a38ae2b782990bed2d4607f80ea965b054431f863d0c7618e427884e91c7a159c2fa85f71c56152c2dc85bb08ce0a0c23e8417045e0ef45968e2f0a422d42596c521165938f628f8e3c9c830404075804d0cfa38fe3a486569c7b146c5bf447989f613a423c807f079a10bc0634e3b869e0d5419b8b4c8dbb1b74377c7490dfd1a6e39c86ee8c93192434d4e338c7e18ec7194e398aea15cc71bc1fd1c5a0fc271ac7110e091c0e39387029c67068429e4e3180ee000a717c3f303fe38b638287110d7138ae31e863906260c142dc85bb08620942714c235158d389e11b81fe8d2b1d1c34a4e25842a07f235bc7270d6d088e31e863b04461652379c7110de5388e1c7837a8db31d1c36c4e218c7a18e421685b89c3f01bc02c4e1d8e921b7234ec7490d39386e31f8639038a153270cc34706d9) (ReplayFast.packedGroup 6 0x85e3188549102103be12e812d00be00fc231827904e60a0416880ef021a010c33e82168d47144c0a6467d86260c4474a803707ba0dcc1ee8331065e0e8c0a68ad9013a13fc566807b099e132465885bf0d4619f465c890f083e25e210bc96b1346190445540ef911223ac47e88ed055218d407786890d16192c32686cd0d7e0bec119821685a304b41688041021a256c453864112c90b4644488eb11fa23b447482a90c6a0b44178468d821a1906154863505e1117e02280430fb10a3601e827d04ee1a3201ec11d01ca0284008800d001e018c096800b007a0a343ff88f1115239cc087844308be11944c98999092618d4320428d807a047407280a1001a003c096805f000e00140058e750faa0104086810f00861fdc14688029d170b7c18d49878ac2141a146c0a11cea1f540508e75051a0f7417287fb0152201c22b880b868e0dc2146c0a11cea1f247458e950ffa0a8c07786870caa1d74748807b006a00dc0f2828d05760e8c1cd898708fa20242a385491016204431b85e70c3d3a460508e751d213a560c380349d23026422e83dd1cfe00dc197836e9d17027c01a803703ca0cbc1464e81898613fa473c8e70fc92b6618e83dd098614dc4f084ff06fe117419d4acf8c7e3a024c3c4e909d60c6a49cc56704a9157631f855c91cf01140218e7a8a6f126c24e833a858f18f423085dc807b24e408e80e5014200440068061025a017c0038005001600f416387e10082043441081e71d3200d441288350f9e01e429b809e904b0bb416f82e511cd14de15480ef0d12192c36681e7051a1fb42088413107e097c73182fb10ce18bc31b82c30c2e14dc43142c7930e0b1c02f800b1d351f963f280411049271e36682fa930f24e4346c05f00163a2a163c0e500be0014163868d138e00d2346ce91159d0b1e002800701ca017c01a81ed051a24e404f832f006d0a3656c8cab15ae261a01ec939023a0394008800d00c204b4002868d058e0bf4182803d0fc2010441082ed05be0b9414688e69d0b10741a2403d92723a1434680e5000e0014005809900be00f47488caa807b0c041978ea700793a4e0e681829d0b24e404b4d418152210a346c93901ca00440068061025a00146a087cf012e1a3440a8141159e271a346c2ad0d1a03ba6a0c93901ca001c002800b1a82025a4f0c3dd13c213fa6a0c05f1a82026240ec7dd008220726a0ce851a822b3a742c9c71d1a00f26a0cad902820cbc01e49c782822b2c74b498783560c6a49cc00b130e24e21fbc3f707f215b424049878602061402f8e489273002c050805f130d242649c80450086242249cc9390082271a4c3c03503da3aa40d581848df30c7419c411d814200fc37c811c8d8f1874202cd4105f50476202812f01420034007803f130e0bac36387f7008a04744014cdb9d4e205250fce6b19b51b1e4c382eb05ce002c1808e92823b134408e428d8f9e21a4428883f0c620a8c07786870d12195432586c70d9a0bec131823110ca0a342ef85e70bc621844338589093e184a473c8e710d127c6097811c93c30d841e64987814200fc747498584b225c62b5820a8afb17742ed857d0b8125b64a08686910b18c431a888491e7194c38f48e78c621c6a3f6c15704a11c6e41f883505f22142202c0a1007e002c20286f985fe3a3a351c9871312046c4c2467d92e225b408d896e8cd3193439f464181e2136e27086890eae1c52202c12f014239cc272811c87fb287c4f089f10c6a243a08dc48902350bc674280ee85d3121c25084a70fd61f9c08dc4af08090396096806300c2003c00680110202136c08d803f01420bfc74782e90faa09fc3f7800504ee1f6c13887dd0c6a0be4072867d0c8219a40568447082e3a1c3f087670f8e0c4c183825d00be0bc411d85710aee15d43f387f1094e117404586170c2617bc2f883fd082a069c197803885f30b2448742f1825a018c030800f001a040426d811b007e028417f8e8f05d21f5413f87ef04ee1f6c3e3825d000e0a9c14f87d701ca00cc33e87e30c8219a405684471d821f9c2bb848f08410ba612e8007000a09e413e82730502222447688eb11fa024447b8577089608ec153829f11ce0394019867d11e619042478669084202b211dc63504361af432586cd0e7a0bec11d85c882370404006800b000a001c096806300c2003c00884db0d4e046c3e38eb900160014003812d00c60184007800d0022040426d86a702361f8405086f90fb60e4473d80450fca0f7418283010f8e1f5402f82e90fae0bc435187ec85e3061474a855c85d30404006811b00160014003812d00c60184007801109b61a9c76187e70fc2028437c83911cf601143f283dd060a1f1c09880fb00661f8c24782f90e360a0c17487f305e218c411780ab0cd2190433e80e7096610143f48457099213fa202c44507d613842028ebd8e2a1c263ab870885d30f7418282c705d2133c3ee84ff121e118431a87ee8e370b1c3ef80e505ba0b8c33e87dd0fe6190412f86310cd20bec05686d3088a12dc2d3c6510e3613821c8c2df1d7a1f7a17cc48f0df20b1c08d800b000a001c096806300c2003c00680110202136c35380a105f20a7c3ef80e505ba0b8c16f867d0fba1fcc73d8641008a19a40568445096e169c27087130e2a1954325875d0dee18741c884730c893b0e080800d0016)) (q (ReplayFast.packedGroup 6 0x203c40082c506fe0c6c4f083a9037a14e428382590ad60942146c80507ba0bc41fa88090236201a0cbc7ff08ba1fe43ff83dd0262028425384ff099e132440888070c6202a43fd82e5032e0c6c0f281490fea0a9c146880d04ce1684744428d9956104c2ee41978ffe0a7416082c502921fd44cd86ab10020cbc6554145814204b47398e75011e0244041844309ca13b4232845b11e21e044b489931332265402185770c6a099c08d89910842265c247828d131d03b601e8131023a0394008800d001e0184031812d000e001400580ed05a21db43f08041021a043c021882110b6079c16c82bd05420c6c0cb82e5107e02a442f845503ce06140a282210672334411a81cd197d0a86317863b0c7a219c43280950cd621720cbc2bd03ce04c418d82ed05be0b944348851107e101443285a3012a217422583f710c20bc41ef83db10c6216466d82a1032d10160c2822b0bb90b660f38131106a209416c831b0c5e18ec31e88670fa2219216cc2b705820632168c00b000a001c0318061001e0034008811d007a03b409880e505a20af475c82d909ee10140f38642880b01043b58eb485b3010c087810d025a12ec16c862f0c7618f404a840507ea21d443b886f0cd7112c3354405895a18f431c85bf080a211c440893d15e5101631e86390152213c42580890b42287a1fec845015221ea16cc1e7057a04c418d82ed05be0b9416c888507fa0fd443c8853108621d42d1809510de112c1fb88730942130427f83e1080a21aa1fec2bd0262079c18d82ed05be0b9416c888507fa0f7417880950afa211c43f888110aa21ec43e844b127a0fda2bec0a9108a046c42442d98bba16342be85db0ae216241fa859f10ee21e4429886f0c660b6225dc10f0082028409688e707ea20a404a8827088a12ec317863b0c7a20bc416866b8ae6124432cc4e11d7a101a25dc3dd05e220ac08d86330c6a20bc41685890bb90fde31884890bce13841fb861c85b30a942f1849105b1101624784e11ca60fde4a0871285e304c432c42d180160014003806300c2003c0068011023a00f407680e5025a0b44086810f00860bc41fb844309ee115c230845d080a12b40f381310976211c43f887b04be18d42bb82f90476215414e8e8a8977079c09880a9109612ec321ce9306350ff643884ad1a810fde0f3864307fa0f741fb83f5095a04c4335884710fe18d417c8855056e0b7c18d86390b7e22042d18af28cd702a442584bb0cd618e442785bf0b422bca335c13106360bb416f884f107a16841c888490cb3128474044bb84ce18d414e82c505f6213436685750c961af410d43fd83ce04c4256884304be19641fe88750c6a0be442982b7063618ec25d88768cb30bb416f88791d76214a321c83707ea101641c80a9095a20ca1fbc1e70c7a17741fe83f50bb6157c17682e50b810bc60208131014204b401f88e710360f74178844309ca13b427b845708c21174414882d104e18d41338577023610844158491091e20bc411837f13c20ea40198539029e32aa178c3dd0082043c086812d05e220b431a826707ea20a4054881d080a0fdc31d882f09770aac3e543f782620fdc27f44058942129c415811b104d0fde13386350986133c41588310b420e4440f864103da0fdc409439184ce18d433e42f187ba0104087810d026204b401f863d0bba0fd42ed83730ae220a42cf850f01522b6440e882b0b5e20c4318811b104e161c178882e85a3002c002800700c60184007800d0022047401e80ed01ca04b43ed82d10362079c1c884ad0fba10143f7846107f9101601e8131023a0034030812d000a18d413382f9080a1f7c02682b70cb20c6c321863b0cd61fc405682ab0aea111c11d44ad83ce055c0c1440584ce18d409882f90fbe0adc18d86390c761fcc3f882d50b460aac20284ba87fb04c431e85dd0636061428882c1029d0b46050812d00be00fc47382d11cf50bc6155848b0bc20b6630e86090eba1d7c3a942d18fb6225409882d10fde099c16c844309ca115c22e87e90fce15dc210893f05d3123c01987e285b304c43ed889505a21fbc31a83dd07ea1fa417882d905d213fa16cc2670c6a12b426184cf0fd61fcc2d082d907fa19043ef867d853e179c363464182620adc16e831a87fb0b64133863503da1f5c1fbc2a71d110fd61ee880a85e31f6c098889505a21fbc31a826707ba1fa422382f10fce15dc210811b090e3a043f542f18fde1f743f485a507ba04c425384ff099e16fc0458a1e85a30f743b384610bba0dcc1b885db0a1e104c1a3855f15b21f9c3f483f50fd60fac570811a81db02840968e731cea023c048808308861394276846508b603b4020810d05a2079c32083fd05e20fdc12f826713e50ff61728157130a1fb21fbc2f107ee0ff431a8a21015227ca320c2b705be3aa21fec90f07fa0a7c4f985771d6d0fde4f680a914090bc64ec80a913c50b4609689091392272c3c389c1139e15dc13386350842046c24789cd138a0a361bf80ef87ee11f2076c0ed0d4d00f608e80e5002200340078061025a00f412e80ef051a1ffc47888a904f20a0408689690c822662146c25d04ee09f413f88350fc21f3c346886481df00f412e811d01ca0034007806100c604b4003800500160a3407787d50f92010408680430fee200c10b82f105460ab43fe81870fe9) (q (ReplayFast.packedGroup 6 0x13c4fa85250c76280c3c889fb0ae60b64084439193660c9e2978b7685b30ce42878b7a821318e44fd82230c7218ec501863f13fe013c4fa82d913ee18f450085250f222ddc29789b3006200cc3dd88bd021209b4133884f13b60be6042800285b314b41938b4a809f088c31c863d140218fc4ff863b14061e4427d84f705b2002c17c89f70a5a013c4fd8573170e0dcc11dc50f0675013e1c88325044618e431f89ff0c76280c17c89f70a5a29541e9849505b2002c31e8a010c5e0c5c1898b770a4e25fc0c1815d0726110c37b864b0e2a1ca4270804f0f76078c2ab404f8c7213ec18c831700ea0144027823a87230b6400584f709f60dca17cc6390c7e27fc17c897f05b2002c31d8a030f2213dc18983910a5e26cc01887bb002a0fd21c8c6390c7a280431f89ff05f225fc293839088bf023400144438c7218f4500879108a6213c210c087000503d631d863914060ac424c863f13fe0f640f1812d0c7a2804317831901e9042631d863914060ac424c863f13fe0f640f1812d0c7a280431783190ae6112c07ac5cd0e7a1cfc325864d0d12198438b80f500d21384084803f007a249217cc2d900160c5c189818305db07140ae42d9844618e431e8a010c7e27fc31d8a0309f613dc18b831305b2149c4bf82ed14e60dcc0c2852f0a5a144c4d989f702820cbc4ed859d0aea29da176c6390c7e27fc31e8a0105b2149c4bf80210f76008c42782f905da18e431f89ff07b218f4500840588a60ff6095806d07ef19843268675019d0446050863b0c72280c31784e906320c1424c82b109c20bec088811f12490b6631c863f13fe18ec50183910a5e14b44d989f7006200cc3dd88bd025a078c24c82b104ba0b6432f43f5909e38c4739425d80621eec096825c8723088c5bb42f984d609b44bf8023109d0bb60f081e312fe00843dd429d93ee14b45bb425d87b201b2111c6390c7a280431d8a0304ba0a7428085090b76294c5bf8b7b0b8e15cc2ba85c513f6276c04a8093117a213c24c82b104460ba6067867305b3192c34480f6844718e431d8a030c7a280414e825d0a122dec2b989fb0aea276c28584f70126213c28684fb062e0c4c005822285a3182c3ac86510d1e03da160c2b109321734305873d057b1d5c3aa42a780621eea150c00916910a7631f863b034e14f2146c6530cf5097631c863d140218fc29189fe84b3179457b423b93f212f4492422386e606144fa801b12fd085e24c80f6832f01dc08f4145861a0c14596829a823b14442b2822281df18fc31c854a81db145c5bb40e58c7e18ec29d406385c20482030c4db01ed00f618284e902410046008800d001e0184031812d007e001c002800b01ca047401e813101da097418980ef028a1f543ff804100861fdc4018217032e2014146844309ca13b422b8461100e2034054811b0ff6202413787f90aee1084247880106fe278401981491955065e3b48ebe828b03bc12e812d00be00fc13b827104fe0514150810d021e010c0cb883f10b620d443280a90c6a217c38d829d10ba112c2bb823b054e20540198258853b13241898131094e115412c83db09fd065e13f827104ee0c4c12e829d057a0b040cb83fd108e20e443f844b0aee08ec1538819053e061c42a42c184fe09c413b825d106e210c43a886f0c6a112c2bb82f90476214c1538187102d0af6098841701520ff442188331096112c2bb842107ba18d42438491091e15f4426884109860dfc4f083a90a9200cc29c85bf109e053c2d08cb8853b09fc138827708ba0af416083f5108e20e443f863505f20a7442a42c184fe09c413b8837108621d431a82f9053a214a15ec45d094e09fc1388277062604c405488431066212c1ee82f109fe2124267884f0b420e4414e883c854309fc138827704ba04b43f087db0fba1fbc31a82f91d0e0a843f3844b0aee08ec1538eb28543017c14ece8d04b3061c01c414584e203bc22f881d0fca051402080a9104220a40cbc45707e90516077845f0fca09c440e827f04ee0c4c12e812d0fc21f6c3f786351d821f9c225857704760a9c3eb814508ae1fa41748420828b0f741fa82f10fd2046c3f540ef86260974096827904fa09cc14080ef028a043c021819712d225cc4cc863505f226040488993089615dc11d82a7030e255a0cbc28104e609f413c831304ba118c048819707ba0bc412c83f512de26a44d289a70c6a112c2bb84890cb10966054897b12ce25dc4be8489089615dc210419784ba268c4b58975134218d4225857705f208ec4c182a7030e25620a2c28104e609f413c825d11d623b447e863505f2024474388f7089615dc11d82a71d6103be07788f10082257a077c0ef025a118c04881450082257405483f512c505161ee82f111fa23dc47d83f50c6a046c47c40ef81de0104021896081df23a402288f481db00f408e80e501420044006800f00c2018c096805f007e001c002800b01da05143ea87ff0082043408780430fee200c0cb80ef0c5e18ec31e899b101a0254335880481df0af43b48131042e0254402828d09ca13b422b88070152046c3fd880905ca022418d81e501de0dfc01c419781421fe40cb862f0c7618f44cd87d11019065e3fc87ff07ba1da409880a1042e065c402828d08861394276845708c2201c40680a90236099c2bb87fb101210841728491091e) (ReplayFast.packedGroup 6 0x13c0ee85010abe14ec1c88e3109ee13a421e836f0b39077608e8533009e103401e84f709d20774718843d0b3a0dbc16083908b4718f431d822b0a221652299c63d0c720c4c182825104a6157c294c4370b7104761ac84fb09ee0db408e435b81a201dc061411d881a0d64088803d0c7a18ec27b84e906260c14160845f06b6144408e867d0b2a05c42af825308721afc1c8804f06de2dfc71d8b6086df18fc31e86390c850d6e01e83590582117c206863f0c7a18e427b84e9062e0c4c1b7850106b614c45a58b5b16ee0d545128a270d7e149c2dc85bb133a10ec127817c86b710341ac8111058200f422f836f0a0218f431d863909ee13a418b8313060a000c03c8077010e10ec01585b902fa1afc12a804f02ba061c2fb85290a660e3c1ad436f86b200f431e863b06260c1433585950abe158435f836f0ab7000c03b8255009e14a41c78533965214cc5a6452989e213a423f83850d162cc21b7cb4b06b72d6c1aa8b7686b30c742ad4111807a168c1ac8111058213dc27d836f0d4e18f431d8317062614a40c2822b0a2204242ca840d0abe1afa088c11106b6182a35fc4e909ee10e431c86a714461aae5ad8b7108362e221acc5a309ee13ec1b7803d14ce2d0c5a483590d4e0b045a546a78c7e18ec31c8a290a5a2892299c239155914c631f863b0c7214cc2988a4a8d1b11c4575468b89e213a41898305000601dc23f8255070a013c5b58239156919ae31e863b0aca08942ca439196722e2418983050721168e18f803d062e0c4c18683050582168c7188ea88a5313ec27b83730c7e18f431c866b16ee29245128529135d19f6288814c8cf701dc73f45a389f613dc1b9831f0c7a18ec27483170626168c0c2822b0a2204242ca834b081a157c718843c8b4713ec27b83730c7a18ec31c85c70cd614b45268a29110e26c429285a28cd713ec27b83730c7a18e45bb8b4b14e60d6c51385271339199e31d86390c7a293431f8a4b09f613dc1b98a290a4a005c53846438c8614b452486598b4a28ea321c63d0c7618e452685a5147914c629889be8a6718fc31c85328c170d5c5ab45c78c7e18f431c8a49110626bc51285290b47006c538459d967e38a459045338a5a14cc4dd457d8c7a18ec04580890211156e209823a8a73093c2df44db86260c3473744bb846a013a193c1c302b10a9e3298666807b18e401e8797000502460b18b18807b18f431c8a2f0c7e28b401e899f0a4e294c0f0826b012218ec51884e906320c1403b8ae71576047c4a181031cc6234c01680830f7e00944368217802a29c201ec63d0c7228bc31f8a2d007a0c5c1898185064e28742928a5307aa113c3cb80030c7628c431784e906320c1410b8085011a022403b80271456234c55d811f00de124c15880611286043c54a4217807a0c5c189818500160a9c31e8639145e18fc5168327143a14945bd8a53089e1e5c001863b146218bc4f281090556099c2e6873d0116192c4698689042d0c9e31c800b0c7a28bc31f8a2d0042008c3df886d025a078c1ec806d08a6097613683f6812300f412e86390c7a28bc31d8a310c7e28b418b8313136e14bc5bb85250a4e28744cf8185004200e201ec25d0c7218f4517863b146218fc516803d133e149c0cf8327136d00f631c863d145e18ec518803d0aea15cc4f28a2b0282025401d403d826e18f431c8a2f0c7628c401e87bf0122234c01d8499056205044f28267090f04a475043f58e821a2a048c25d0c7218ec518863f145a00b41fa403d84ba18e431d8a310c7e28b401e8141136e14bc1158b86807b18fc31c8a2d07b2078c09681370c7a28bc31d8a310c5e27941558267090e21b410d86bd0d7e192c326865f0d9a1a2c03482fb007a085c469403d807e18f431d86390632024401e81091286041c57744878c7a18e4517845304ce18ec51882ab0c7e28b41ec81e3025a04dc31784e906320c1410d86bd0c96197c33986cd00d2032c17d803f0142043409189428887114c06743f5936e14bc5c383938a2238f21c8cb1b04a608dc02742d996fe147c70d8b188583142407242a78c7a18e4517863b146215d42b989e51456025404988d310da04a424c82b101ee114c13680cf053b1a243ab867284bb18ec31f81a70a7d088e31f863d0c7618e45268a49137a14b40188a2e83bb18f431c85ba822329a4533835514e104262ce85010b2d03d62b585ba809f18e431f89ff009e27d41ea863d1402149431d8a0304ba26cc297862f03ba156c396864f0e321b44395864d0cea0e4c1118b870aea276c07a884f04da04ac084844f012a032c08888bc84bb18e431f89ff0c7a280402789f50a4a088c31d8a03053a18e431e8a0101ea213c136812b009e27d4227863f13fe0f541538033006222f43dd81e304ba1984331864d0c9e19d4368871902220332153c63901ea213c02789f5002e0a9a07ac1090c7218f450082c105b2024c04889db117a099c07a42d9821218e431e8a010c76280c2ba82d8858318e431f89ff0c7a280402789f50a4a088c31d8391140503d631c863f13fe18f4500804f13ea1494227863b140618bc16080f50a5a1eec01889f6872715c408486390c7e27fc31e8a01009e27d4292844f044618ec5018b770a5e14b44d989f7006200cc3dd88bd01ea09b4133884f05b3024c4ed41098c7218fc4ff863d1402)))) (q (q (ReplayFast.packedGroup 6 0x2bbc51b84910c12177c14581da80cf18fc31c80b31106065c4a980a51476028403387a509ee13a404a843d0102000a07ac0df04b1025631e8639049203d201ec03d0c7218fc3d28e42807b18e431f8161032e254c05988830c7a2924189830d03a600f411681950a26052c04a860a807b019c31f863902c213ec0a384f703260dc40ac815b03a626bc0cb89530c7a2924059888304da114c095863b149618bc18983050ae2143c174813702d209542cf855f0b7217242c983470e7e0cbc519864d007a12f41e78717021905a603381510c7218f431f8a490166220c136845302561e94050823b0f8600540ef80cd02d2136e33b872f0d3d08ee2988003017a0d320c9c1d302c202cc0058025032608ec174c19509b508ee28781610c7218fc3d2814b006208ec2c186390c7e1e9428341d382c2051c03384fb09ee0dcc005815b032615c40e941d982560ba20e9c6390c7a18fc52480b31106114c095862f06260c140ca85290b3e09520c9c6390c7e05844d7819712a6019c0a8863d149202cc441826d08a604ac189830d045a065409b80cf0c1619dc04a864f13761a7c0ec8168828f02cc01585c6812b019c31f863902b6065c4a980b311061e940d68147012a029451d85b70a0d025631d86390c7e292c56180950c0e2afa0b0c6390c7e065c4a980670c7a2924059888304da114c095863b149618bc189859d1d3e26ec1578161014201dc06580bf0cea055c32689d50d9e0b5c0e982fa82c318e431f83130b3a3a7c4dd830d045a04dc0cb89530166220c31d8a4b0c8628dc248809503260582321c6390c7e1e9422f460b86260c1412a804f01462b0c55d85c3158d167631c863f032e254c31e8a490166220c229812b0c5e0c5c18983050ae208ac0ca84db0b3a028c02782550b3e14a400581848b3b2a8c0048aac89b718e431f819712a602cc441863d0c760c4c182850f09b610242c9855f04aa013c051859c832b18e431f81948b3b18e431e863f149213dc2748ac7087a1962204c63d0c7610242b18592832718ec31c863f14960abc0cb895300ce18f452480b3110609b4095862f02ae275416b81d305f61b3432586a5032515ce3a086748a6313ec18c831700a201d20cbc6390c7e1e940cb8002892b238424c8497053a032a131c6cf05f5065e2748319060a065a0edc29b1429019e31c863f00ce06563d28e3080cf18e431f80b311061e9403380030c7e18e4274831906260c1403c811f04a2254c0b0c0a3009d019e24a855b062e0c1403382630c7e18e42a583bd156a0eac5538a7d09d20c640918953036218f452480b3110609b4229812b0f4a18bc189800b019a000c33986750c96193435286cf032a2a8c298857305f605840ed45738c7618e431f8a4b05620aac470808913d114c60838a9e83b705f44d741958c7e18e431d8a4b026e067c4dd82af032606540ed85310cae012a033c6390c7a18fc52480b3110609b4229812b062e0c4c01f8495001601bc06687c3004a19d4326817d0cc2067c03381db1375125652e8aa70c7e18e418b83131576060c24a455b8c7e18e42a6449582ca26ba131caa70a422ac2086c49509c102de33a87410cc102d6095873f0e86193432886610d9e19e403482fb021a032a04ac6390c7a18fc52480b3110609b4229812b0c76292c56180cb0ae615d43398a3713d2192c04a8689092e2382059c55b0b3a028431f86390c76292c31e8a490c5e02cc04180b7016a01f403f895311c228ec02785bf088e169413182d315e62dd459f80df01ba38e450a85c9028a1d1411f86530d89167631f86390f4a000a2adc63f0c721e9400183190c7618e431f8a4b0c7a292431784f109d20c1403d8087010a020c08f8a3713d204244708953092215cc1558a57092e2bbc34780df0ca229043ac847f0bbe182229dc1850cbe002c036452984da1724067874309771c7433c4497856203da1fccb3b163e0c4c1828ac304a212ea1fac63f0c76142429e42178a4e085a0d9c1b30e250dbe33a87410e2d088e327866283671d7c348411d89ee13a403d80770875044618e850b067503b6076850902222ddc08e851916b5047608880ed0a12140408e85290c7618f4084822506de01ec1fc8e21085e0772088c11d0a5218ec31e8109044a0d64088800b007a18e42748319060a14c40c8800300ee15f40428037023e088c29d81270ab614b40d9888711ca28e4226826d019e125c33a83f501e1156e31f863b0c72292c51b88e11106125422582b104da0ba20d9c127007a14c431d86390a5a221c4728a39089a09b406780dd0ce2286c32a8145030e1ab44e881d705ae06ca29dc63f0c7618e44aa852d12a50dbe07685090a02047431d863d02120894107863916e22ce45bb836f0b7216ec20b822f03f61ae4323870507e6119c2fa868d171903b608e863b0c7a18fc2c9855f0a7603b431d811d0c7a164c2b185610abe14a4084822506b200f418983050ab514a631e863b0a0614142c9411d807a18fc31d863909ee13a41ff840d023a0c7c28187a50f4e19ac29d852d16b62dc459c852908722e2420d879c823b386c08e45298c7a18ec31c855f0b7216ec2ca8417045e083c1c8c3ef1c5a07ea1b7c51717110b0631e86390a51077655f8b3906260c1412a8b890472013a076c0ed17110476721811d081a00f431f863b0a66) (q (ReplayFast.packedGroup 6 0x2aec12c8954812703d4005802f012503d600b863b0c7218f4526803d063213ec18b831300ea061407a40938c7618e431e8a4d04da294c01e862f14e2033c0f080f70cf10066150833d0c7618e431e8a4d007a28a41ea8525089e00641ae86e70e5e19dc5298093110e09b406740938c7218ec0b589eb007a18f45268a290a4a00645298a7107aa113c150833d06ba1b943a087170c5e0c64274830501a2024c0478123157628e44728955021e124c270416b803200f431d86390c7a2934514852514a602145bd83d5089e0a8419e835d0dce1cbc33b87a704ce15dc0678a390842221a00cc63b0c7228a400b831909f60c5c189800b00ea1f1400c81851361005e31d86390f4e38c400b408195322a542e18a9a802f05ac31c863b09f60c5c18c808100ea1f1409682a1067a1e9c27b84e906260c1406d8123110e255400b8015145226c40528347146a07740218a7d0146280c72187ec814b18ec31c863d149a114c1368085147a029425c8ac3019619c43af870b084e170c55d416b81020a8431d86390c7a293418c84f7062609ac06d888708a609b40b5442f94ce021453b863b0c7213dc2788a6f07eb10542018a3884d7021453b863b0c7218f4526803d062e0c4c53885270b8626c453c8183086e14e20b5c03d0c7218ec27d83170632020403a87c507b2078c1fe4081826e18ec31c863d149a00f4005808103c20fd4010801f1362221c293826b02d604ac22984db019d0fd6040802f03c2002c31d86390c7a293401e87c507ea149c4d884058046221c13684048813143471943f58c7218ec3e2812d010200bc0f0800b026e18f4526803d0c5e156439687330e5e1b5c33b86a102d626c4011888704da110a0b5c26b02d5020600582a1067a021431d86390c7a293401e862f14520f54292844f06ba2dec374871d0e6202043e281e30ab1020631d863914521e9c20483f50a26020419b803108be053a1fac03d0c7618e431e8a4d0a4a021427b84f1169210541fa8a38881318ec31c87a71cb50fd601e863b0c7218f452685250f4e100c72d8b6e879f15a471042e9873600da150c63b0c721e9c00182e9007a18ec31c863d149a28a4292807705410ba627d82e909ee0dc2174c63b0c7218f4526803d00160ba42928527145226c40f080230042221c3e2826d08a60ce61ec83fc855b124c0ec402f801618ec31c863d149a00f426e84d907b20f4c3e28a310042007c018802f1362221c4df88e504d60ab40ec41e1807a18ec31c81e103c626c401087c485d30a8431d86390f4e38c2168c2510ad616e2150c63b0c7213a418283190246255454a8abb04b3040457341dd8c7218fc2a8411b8e3a1992034c1e307b201a207ac7c5042e26c2078c2d7036902d60118886810b18ec31c863d149a1e9c01e84fb09ee021407a80b50a1e0db451480030a4a01ec03b811d16ae03b65b78abb083a28f205ac63b0c72021405a839301ea18f4526803d09f613dc1b68a290a4a0a8458240b5810a03d431d8639007a18f431784f709e213a41928259082628e41fa85930ac2157c23f8439148e28f41f586ab14a22dbc2aa811a810b03b42b8863b0c7218f452687a7007a0c642748305006200cc3e288e503c60f64078839b000601ec03c8077023e2554027855f016a28e42cb844b010a221c136866700160ff205ac07700f201ec027859f007a0f640f1863b0c7218f4526862f011a021c4f5888704ce0aa422980b50b9103c631c863b01da00c43e2803311ca03c431e863b09f613c40d6822b0752104c08440f78e3a1cc42ac40f1807a0f640f1812d0c7618e431e8a4d0f4e0c6427884e9062e0c4c182800300f601dc23e811f148e255424680df01e22b9c34485270eae14ec4d840f5863e15c431d86390c5e13c42748319061a0c14001857d00f601e403b8035023e0fd40ee89bf115e0ac4094849901ee1a3c32887590c12177c14d847f01e9077618284e90632047c01e863b0c7207742978955009e157c168404f8c7618e431e8a4d09ee13a41898305087a095451e804f0b4a02a456342d18c7218f42dd8e1b0a650abe0e1805c83bb0c142748319023e18f431d863903ba2bac59c8b710abe16ec2dc822f082e0abc472895501be037471742af855e15c431781dd14aa157c2d182d10c7a18e4471803d062e0c4c5bb85270a4a22b4468802103090b4624c82d0853b10bc06042598a1e102211dc71d0d1d08662af850683b70d8c01541d38a1e141a0b0c16111be233c07188a482c3058449a80df1421065e18f8506832b18ec31c85f88327194c34940f58c7618e44df8907137203d44da4169807a18f431c8a190a4e26320b0c0e101ba25420a3c28b1c5d04361b1802681e7112c094826d019e0a7407940b385621264045c12901ed0206289833880cf0a6c0c6403d8c7618e431f8a4b0c7a292405988830256114c1368067092a019c31d86390c7e292c31e8a49007a27a42ba87a5000601dc2be8ac280cf18ec31c863f149618f4524803d13d215d40cb89530166220c13684530c5e0c4c18280a10146013c03382550b3e172439e864b0d12022c04088e0811704ac24c8496810318e431e863f149202cc441826d08a618bc31d8a4b007a27a42ba80a1032e254c051804f06260c1403382550b3e172439e864b0eaa1af415587a5061a0864001857d0116) (ReplayFast.packedGroup 6 0xea401b462f88720302312c38f080614ee31286db0d360de41d5853b0699173620f85cc8c5b0f7c1a446078a3e181a312c32d069e0d2c29dc4170a75187e1a78417069518760038bb28c3709c431382548c2f0edc2e546158bfa17d415c832e857f0afc1974613847207fa308c5171a7517661a485d90695096e1b1834a84af096c17f82568c170a0c71346098a2e33fa303c51d0a2e35da2f5c5171ad114ee1f787010dfa1a6c36c83790a760cb22eec37d0bb7399c1f845d9878a10f22a8c46f0aa1175e11c85c28b9b08f405845cb86be0d222e4c46707e5171e38184fa8b8b00240028bc08b8708540fd45a580de00a22d1c17102910f8e1f180748b3b08a40a745978c4a152a0dec1bd02da05622c9c3a30675163e5cb800718c1160e20d841f18c515fe1ef81f50ab915f6117815c8ab3105c2abc3ab06991556237834906960eac20b855186fa399c27d453b869e0eac1a441d3863a15840e94539863e14c229bc5a70ec514ce289833a8a631584723452983fe110c37a44fb88de0fca094c49d08fd01860948060803304ac00c44878552121a270c6350a5113760948e50855b113415640f3892603ca049c44d0125136e13b8e9689b309c43f644bd8c6a173224bc6310c391256318861e88bf18c430d412d8c6a1722036c12d00d9033e09580ce819704ac06540cd82560332227c6330c11112e31b855688871b2435d442f8d921a12213c6c90cdd10863888682881b1d0438644058e4e1cd21fdc7270d010fe638f84e087ef1c5c27043f58e2a13821eac71309c10bee36982fa824f1b4417d406b825a01aa089c12702250f4e31e8eae811b18ec0464069825a01a21c2c31d0a6d018e0978062870718ec741438184ee3a7a03ac13500e90cde18e833686e70c841c1411f825e047a19ac31d06690cee18e833a86970c7c1a54349863e0d221b7c32107010d761908384865f18ec30b43198c7a177217cc63d0bb50b1631e85d8855f18f42eb4121825e0482150c6390c5909ae31d861484bb18ec30942598c761842123c2fb09c223cc36a42178d960bea0f0c2fb0dae1b520eec3c90699075e0378038836701bc02a416b834e06320a2c1c302b9048e10a813e821f386c0878b0f0a322c6208ec6c90cb9043e290851b16ad03de388865a81eb18ec31c8e2a81e31c9c3a6403d8c7a18e401e8a450a4e26b2076c4f109d2120206dc63f0c7600f451f85e3141502f60c3853c816b17ac72583f2802f179c2f28016814b02543d980470f6d025602180451215024e0948269019d02462bf858f0a0d02361628614810b0f8424e84fe809f18dc2ac402f89c206cc089401b8ac60c8c03d840d07f50066136845309c20dbc06540178c7218ec00d8887002e0064042863d149a1e9c18c84e9060a034417c800313d6021c03c8a39023e15dc1fc81c302b2007402a401b802e0064005803f0c7618e431e8a4d0f4e00f4317831909d20c14095826d08a6033c33c86750e3a1d043a18661000601dc03d8079023e2554027859f0b9614942938a291362078401087c507b201aa00cc0190c7618e43d3831909f613dc2748313060a000c03c807700f6036c08f842f110e2554027859f00360dcc514401b8c7618e431e8a4d08a609b40958017007e00f43178313060a149400d85cb13621cec3a1875f0e3a1ab433c80cb0146280c3f6825113ae05440eb80f08033005c01f863b0c7218f4526803d09f613dc00c808d1472112c01785250a4e28a44d883710042008c00581e10f8a221c09683d904ba01aa017c019005d023600c808d005f00bc5ab863b0c7201dc03d811d01d9023600c8017007e18ec31c863d149a00f427d84f70a4a149c51489b106e20cbc010800b03c2008c51887c5110e0f4c096826d08a60fdc03540198c7618e43d3800300f200f431d86390c7a293400c8a290a4a1e9c07b8513000600f431d86390c7a29345148525002e1e9c189830d060a02340a2829b1632070c1a5850702ba02f449c408d95ce2cd400b863b0c72286c1458b83165a2c64040c1c3031d006631d86390c7a29343d3803d06c6006429389b100060c4c18b8183002e0cf431d8639063213dc274830500ee047c06d8955110e049c0528347055d00be31c863b0f4e000a00cc3630c7618e43d380191362390c1898a530c7618e43d3831909ee13a4182800300ee047c55d802f01b6221a017c63b0c72255400b833d06260c1405180a514060d1c3f6805c80330064289863b0c7218f452687a7007a057c0a6814b005e221c10b87c50062000c046833a805f18ec31c87a705f1006631d86390c7a29343d3803d062e0c4c0c289b10a4e390c07b40178c7618e431e8a4d007a0c5c18982a1002e00640178a950a4a149c51489b106c60612017c0190542021431d86390c7a293401783cf010100be00c8a89010a2a6431d863909ee13c41fa8a908033006431d86390c7a293401e80910a4e26c400b83170626061431c863b00421f140f0802f001618f42028a4c8123006400b863b0c720c6427b831706262c14049888701ea29c406d8185012a02444d840938c7618e431e8a4d08a6024a04ac01701ee02145bd863b0c7218f45268317062602541238b7f02b617140c28093016903de0428b7b160a18ec31c8313061a08b459a821513d503d631d8639063213a418280d10246))) (q (ReplayFast.packedGroup 6 0x4d4097813109fa0c540b0810f0bc21ef422281e30bc5111609888c709e60c2c2ef826b141e1264158812f125a12fc16d8631024a13f418a844503c21d94729859f0a6e178e2ae8a0a8a6f04940998857026a1ef427c831107b2091c22982f914191116097892d097e0b6c0998857026a1ef431884f906220494130826d04ca27bc50689dd0446282c1ec82f904f6167c2d88a071ca628242228536844713f418a855c824f01ac1118126821f04bc09885e70bc6043a2f0c12f02621784076c0ed12651d7e09a8131006d06ae0d5831a8ebb32d40808c0e8eaf0a3c0c64755898210ea3a9c4cd023d09ee13d858d06311d360e5818e81570404055403d8abe00f23a0c5670bf91ce638684710e711cfe289840b06751ad607081fc838f1ad438081fd07e2083c1ff809c8373071c0dc83168e7b0d8437c473b87e2392c2f442c1862204bc1818133017e0b040604735838a153a397c1350266009a396c41f1c5d1cae20e82351c5d1ca609a812f00ad1c9e2908b148e3f04d409783bf00ad1c762ae854e8e37072c02a429d825e04cc03f829c8e332b442908ada8e2f15cc13147158562113a29fc39f0a7e17c41ae471384ee09bc0ad4711835a053a386c47107e51c2e015802508ae0f9c18d470583e6079c02c444183c60f6402740b784da114c06680b700d510fe22084e5087d1bde27e84f906d91ba6191831f08ae10e2373c31d063e139c272836c895b09c425646e586560fba36dc47107e106ae22e8455069506a60d481ab062d1b5e1df83728c5b2b3c316855c8dab0f0c1b946d3883a0fba368c3e700e91b3e0cf818c8d9b0bbc26981208d9706340c7819d0332070418b46c9833e1982363c275062d1b1628882188d7f0b9475545f98bf217f42b0832e8d7b0ae40c646ab8d560dca35dc54b0d5b154c0f5c1eb0ab91aae289853306ba0cdc22e84c309360f7418d46a786e602161c38349069a1304042464f899a193a2eec46d0bb9195e32b844e8d4b06c40c54661831a062c0a5814f0cc20acc16f81e7062d19863308277029d1a7e0b8869e8d43128c18d469f82960aec0a6469188da1a42345c1c30d160202349c18f056a062a0fac1b703ea0562042c45701091a461be8e6707e506960d2868f85260632344c1590d12063a346c39906c20c6a345c1590d13062c16e82710d051a160c7818b0d0707b415a83168d030d1c1e646799542296c33bc135026605c40124675826a04bc338c1c300a919be2908b2a8cbb04c409980790131192e26689f08c83188c2dc457f8a9a154c2bf81588c7f15bc105463d85c2131c08f40518a9601442a6463b84ea0c6231cc27f0631099e13385750259187e22b8463018516fe21b834c8b03119418c456d8b02141a2adc0d906d6009a2acc1c50cb513fe1d2833689ef062c16f818c83df00ec01b81ef00e913c671f8749009a15640584017802e192a042c017010913a600b8ad885e3005c17844db802e136a23cc0170c810f3e00b89e08637005c27f4317802e0c6a077c0d505a1005e0778016821f03d44a740ed81be233206dc20f0af502f622181fc802f02f432e80db021e0c7c00b85070ace01dc5638e1b0a3e2a9a06dc10f063e005c06d80bd817a2e0c05e80ec832b15b428340db8a0e15b42b38e1b021e028427484f7087a0d341d580db165a2b4c58b819516410c4e445890501c2240216cc21513cd0b460378026832b107c2a841698ade065a05ec10f017a0f3c0ca810f017a0f3c16c40bd81b602f45b7846d0c7218fc2a583ab06fa1bc4381810f063e386c00183f3082e0b6403b82d0817b02f427885df09d211ec087831f0626146c0ca81690c02005c70d8219163d05a631f863d0c7605a2189c0db08da386c28d8b16861b0df41d5830d06990c1611a81fa85a318f431c8313060a0b442df42c1886e094a07aca0f01ba237206dce1b01b62d9a076ce1b0cdd005e00b8e1b01ea156a00bc5df002e067c23c818c802f386c08786390a06140431e8313060a005c2dd82c11c86094200bc5df08f2386c18b831302fa0b642ef80ed002d11e6281861f000505a65218523147d03b607780ec81eb13c431c863b0a0217d407784e908fa2cb42fb828308ce18fc2a681b10a960eac18983051c36072c07a816915a62a0c09082531c8211e4553455b8cde2e0a05ec0bd1c36156a337c51b164919ae23783f08ccf140c718414788e2051a332c92b1226029c3ef466387360dca330c19f0295156e28d8b1a8a7b159c21e440982e200aa186c41707e503960b8814a817b02f428583a501c902f605e8b490812002458240bd82d603bc0ca8169017a156c31f863d0c7618e41868305030e14f428085bb0536081432ece7f021d05a608783cf09e213a423e40db8a362c4a01ec5090a0d005e06d8169002e00f230fc30d060a01e414d40db8c7e18f431d80db002e17845098a170a4e262a06dc63b01b6187c29389ab0bc6262230fc63d0c76290c2f18a0c832b145c28d8e1b164103be07783bd021d02f62ad863f0c7618e42fa81950a0202f21f6c61f07d9196e0d3818a8cb314342834657857a0fd232ac38907fe14ca1bbc3ab06ed194e0b881588ca30e7c1b9464f85d604822bec1b10af919361ef855c87a709fc1e9464b8576079418d42bf8bfa17dc24f82be8c8f2b8c56f831a8c8713cc27e8131026a) (q (ReplayFast.packedGroup 6 0xf640f1863709f2049427e85a707aa0fe439886fb054e013c1d8806b0a4a0cf40058371117d016e09a81310032037c3d682f7025e0bd416d810702060b5c1698161116222e42a2810f1192179c1ec800d016d006602d84fd062a178c099805b10ae024c506845304da02543c98131118e04d43de812f125a049418584f303c60f6400c80f504d60cbc2b080a700d20aa409689dc814f04cc42b81350f7a04bc496810702060b5c16980b7138627bc0058015095a2622034c1e305f6046c25d80690202032a00cc1e308a609b415880190216041417d84bb01950066158849907b2078c229826d048e040c00c4093812a016c0998857026204d43de812f125a019427c8127012609a41308265131227bc4ee8223021e282c0b083d9097e18e409988570262231c097892d024a15c42c68589140e03d4249844d0cad025602d84fd062a18dc2f1409380b6055c09380950266215c09888c7026a1ef4097892d00ca13e4188812505f6271c25d82bd01ba262400a8093140e029c18c40dd80b6055c0938095026a1ef4032822301ba0f645054157825e24b409882db05a6058408789ee824f04c402d88c7025e24b418584f305520ac44ee82a101e9037609988570262231c097892d09f2049417d89c709760af431c80a7140e124c2268247020a032a053c5710b0e03d424c844e812b04d43de81e30446282a02dc065026a04bc0928131088a029c06e82a30f66016c26a84df09ae11342248453128e25244a68095019a05840938157042e07820abc4f9025e09a413288fb1222163431c412789f20c4409787650eb6125c2cf82c50ae2161c13140cd89f20c442d682f8812b04bc09882c9059e2474087816080b704bc05380dd026a1ecc15184450262033447d801503be09a40ab816100b60ce44a5405b826a04bc3d981250a8615144a2805b12160f4404a82cb149e049a0abc44504d204d409780dd0f660a8c0928631059e081a066c12f014e037409a87b3088a01940928131061613cc14380cd05e609841368265123a2534488822312960f64087816102ae167c2d88949096e125c3b185a70a6e0a862c4832e82af13e418882f8821f13e418885af05f1033605380dd025e1dfc0328131021e0b2c16482cf121624740b081570a8a252c06682cd09d60c4418182a104a615bc2fd42cd825e188c2d7894d0a462e02066c15706220c2c279831504d60334197410f814e037409a812f0f66043c10bc1e3042d098e227894e821f049405380dd050e0a8c1318573088a043c0674289801a033a143c12f0c6e085e111894a821f029c09780dd088a04d400687b2814f04c418584f30266029c46e832f021e16242c3809e840f00540ef8717019d043e279830b0262029c46e826b065e1584097889d059a1ddc22284fd062a236c2ae88d9021e0a7c45a812d8b22141a087c131026a1ebc0f1845304da18d42b8812503c21d1429184bc819b14c40be40a7825e04c444e82cd088a0a9405388db04da04c409a87af024a13f418a855d11b2078c1ec8e4d02620c5427e855d0a462362053c2a50c6604bc098889d059a04d43d7844500ca13e4188812509fa0c5405381610aba0be418c88d90b3e15c40f1845f0ec21d9415e81e1089e099424888b50b1a2352053c5ff09f213ac1888303014e0a8416285610bf5029e0978131113a111403281330b5e16b445d80c50146188c564406589d604bc098830b09e60c0c09985df04d6043c150812d0b5216bc2d680c500ca03341458445014e037407a877711ae22ec0548206814f04bc09980c509e60c2c2ef826b0efe253c48e8949014e081e55e8aa90c02081c560858b0a0d0336097813309e60c2c2ef826b026a049409884fd062a24b43de8a0f118e215c50489ef0c661264158844909720984169855d1416078c1ec824680cb177c27583030542167c279830b04d604bc092813308d211c4235828705ee03b4319806501be112c332892b08920fdc206842480cb18cc0978133018a04d4092813111261eb445c88c5014609841698449084a2af438787470c0a0a3410b83d500ca0332143c12f02620a22096c10f09e60c2c2ef826b025e04c4143812d0513038c07085e5114504b62ef84eb06060a842cf81350262179c144812d0896037c3d683d907a223242a188c0825b0bdc229826d09e60c2c2ef826b01da18cc2358469026a049409884fd062a169c3a1855d025a180c12385e101be1eb40f188c88bc304d409787b103c624ba144c4f30616177c13580ed05ee13ac18182a10b3e178414445e7825e04c449880df119503b6097813101d9178609a81310896037c16b87ad11620f642a288c8889704d409787b107b20f444978543124d0bde097813102661f3406f87de85130bd417982f708d611a40978125026213f418a84530b4e1d0c398855d025a1804225892f01be2322143c5df09d60c0c08782a10b3e13cc185826b026a04bc09284fd062a04cc2ae8733050e24b43de8a0f10ae28345058633056209b422981e307b2178414681e10206032a143c135025e04941438289088a03744a6894f0f66179c4a54733826a04940988133118e237446d87af0fa6236414382890bcf18cc136845303c60f640f085e18e8a1ccc0968601089514de06e8499129d1116097813102661fac06e87d2821f13cc18585df04d6) (ReplayFast.packedGroup 6 0x506331814085d701bc70f805705d6047a226c1cb1c3d112e28c8c30888b068c3ab444189c613b421d442588761d54264838687eb0fd415d82b3031910360da831b07660dca07dc0fb03dd101e2808295041a0b940c74405870e0dcc260812887f30eec0da43e3806a0f8c01d42bd857a04aa1fbc131026a00d21fac0790e2608b21eac6010bd10f4628082c88257046c0958c16876b38b41f743a785ca005a1d0c08900750e061d0807300710dc61d380fb00750d9e2ab837c867303e40d1803486330d741b9846707560c4e1f986dd06890c16613840318550bee16a81c5024e05740c782dd062d06d61cb81b485f30a2418d42f786ce0d2a179c2f3062d0bd631185f485e7090c0ba815a85b704cc098809685b3308c28c8c2885ab071434942cf859e30fc28b8c38859f147428c8c4a859b071408542cb8a323112164c6230b750b16237837a84d709ac15ec3250ab21452158cc3d0a3231220abc62302ad0a9e1b28348854b0a640b542a18936128c1ae429f88de0df2146c28d0a3e145c60e428d9842146c6254289876a0e5c1b94287875617241c3427b8a06000a136c1910d4909ae004826684d315545fd42679806146c606426381da077c36380e0848f08541824217826604c404f420789ee0a6a0abc04f02ad046e290811a82af14040ab835c83c308bc30c85c083bf068c34741b5873a0c6a0c0c47f002905fe14584711c6d05861cf851482af0e7430a41418ca21452096c3bd0d4d04ae28d8c38824f066c0dd818a824b305c08dc5191839024e2268092821f0d7c346410b8d120572083c12b09c1040e28784130df103d60c0830f02fd03ce345814481db159c72a40e18ace190206fc2e509b10256286809481bb143438840db85021602067c50b09fd0236255808c819b0b0c252826a8197146460640b7890a138c24140a7849e057204ac1ad0295024e06784070e1219ca035c437069501a60d0818880cb0db4013405b8c461d02020c135025e25143e0804113a500560b58014809f0e7c1ae402f89fa13cc190831d0751005600a875e803307140ac401589e6013c27e83a9002a143c18e802f0a0d005609884f3026a00d40c8801915d239240178043061604cc1978aed0bf62bd430085350e4a1c8c3248405002a197403c83ff01b6025a00acaed15960c4409a8131061604cc56a822d042a22dc4ef883b0f720a8c091857b0af20054079402f826200640278add15d20c4409a830b09e60c54181802f0ace157c2b5856904d62bd45768ad50c8e18042368e49159608b416c402f80322bc400c802e809f063c1c38019077a071438c404387121d7a017c18f038a147c568401989f20c4409a812f024a04c418584f30266019400c802f01c603843e387ab0446227c31b83d90086013c0b08069059e09ac24a88a30ec2250424582a5057a0f5422784530ae20c64450404f808604c400c802f01c604d409780e10f56088c44f83d90c6e1dcc092830b09e6013c02d84410e62169c2458489114601ac44c405b803200bc07180e1009e010c0988135025e1eac111889f07b2078c31b81330f8e019427c8311024a0c2c279831500b6167c311826b1716228c24582a50a5e0fd41fb85a706260af4334844f0ae20c64450826d0a4e099c17d8889111e0b240a08381112209240be405b826204bc27c831105f2148c450404f826204bc09987c70892114c44d80cd1141010e0988019005e0384071812f0ee60c2c2798043054a0a7c451888f065e16442b64043805e006407180e1025e04c425981610962225c2a4888d059604cc3e384af11360334450826d026a1eac111889f07b2078c09285231c9900be09a812f09fa0c5401787b10126088c00c82f70086179c2298125025e04c40178893091a016c02781610966169c39881350f6224bc220812f005e006402185e70a4624ba027c4fd062a1574097802f00b6006417b80430bce114c0988893091a049404a85a70e6224bc2f08523009d025600c812f005e12c44938549031d010e02d812f005e00640988095014e010c25784b3125603340b0405b825e00bc27e83150c6e016a053c12f005e04c4449801905ee13e4188844d089224a449580cd02c2088c2f082f9063209ec2d88587121a244c07682ab04ca0b5426e4095825e04d43d884fd062a024e1ec805a808700640978131005e224c24681250b4e0fe43ac828d0085016e2ae892e808700640978131005e224c24682f700ca13e418880430ae20c62021c12f026a1ec40988893061613cc38a8933065e16244868265051100be09a81310032037c3d6822311920f64097802f02c218c402d84b505ee019427c8311024a0c2c27984950ec601a413580ed0916169c22985e700860c62034c30b09e617e2021c5710ec20af43b181250262122c22785a705561134459858d118500be098801901be13f418a802f0aba2322017c05b0262006406f82f700ca13e4188812f026600bc02185e7021e033445c80c501462b2431182f8808704d409880df0f5a22c402083d903c618dc25a82f7024a114c04985a70d5e1cc40da851b009d00be02d8019026a04c406f87ad07b218dc25a82f7024a15244608043012601a42f3810f019a22e446280a3089200ba034c45300d1024e0988775061613cc2458489119a230c035c091065d01a609a81310f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec67543e38a560c941ebc5710a290f0628c8cec873b050c6b443978a3234421b9ccfd0906302a1abce0d0a2234ea1aac07719390d4e03c8d5686a301dc62a432b8a360caa1a7c4d1023d0d16706850f1bb10cfe28c8dad0a263442195ccbd09062ff2194c1f10ab90c9e0e28652857b0af428685131bbd07860f08d44814f36640538e16828707140c5814302b10bee0fd8283045e06340ad819102be048a167cc7b09062fda165c623038a15fa079cb7901e63662158c5190a3a14846638ae505f633c2079c0f31891029e0e280a6854701ec03c8daa850f03ac21086b884c30f0c2358386839f0e5c17c8372836b148428c8d988283194402781a702d6196c2618547028214fc23f40f9833e0fdc041806f067206e2044c19f07ee06f40b083e3011203e40a4816f062d058604185a304520c5a032c1270a220b340e28133026a13e40328318803f007c03d81578a4214646c68b6d059905061ce835d094200ea00fc077003d04a629080ad8a3235a200fc519003d014611a81fe809701e462f401f80960fa4056801f0a1a144c618828907860e1c1b980510252117c28e8de281df0d5c1c3401f815a0cf4165801f01de15c40b040ef8a420e6c02583e91bc235a41e180ef039e0c9c02c81f3063102b602581b50ae2050428685131922012c66c841d00f236b408081d51bca0a24290851d1bc6117c0ab83ab07820dfc05641d585161ce20a0c1b50ae2148428e814102c20eac1ae84c3097a02b61ae846700f2012c20e83f30dfe387471f8749068a0d3c1308101096a013402480b1015a356400883d703aa08c422883fc84c33364572833505120a84207831a836b012c0da851103c3144c6f041b583c20ffc29081b51942107436986ff0282366467783ab020212d20f0c1b51942012c20e8de102c212c20dac51d0a42012c08ec50f168e35a417d8de281b301bc01a404b8a32012a041c179044e0522025c04b0a42147426a404b8096107405081e107d20cf4290851d0a32047420183ef0dfe38740038083070e0dcc1cb850d0d7613140948623059e0bac5f840838a320cf41d58e85069e0f0c1e0812b15262e4c204865301ae036404181cd035206d401d411d8a2214341588d99039e06f41e182890e39012e20e81e10a42146419586ff1c3a012c1c4832906e60eac1a2404b8a42146419586fd0db21bfc70e8287085e109c08e8007083a012c08080b1015a09841a883ab067e0e1c196846705450d460038e85009a01241a9835106a9012e00385190a421444025833f065a100c677404b9d0a0d3c6638bad02e2194c01481b100be012a195c41d0a220fcc1f7846708060cac1c38d99075612dc0808cee850f107437187070dca0a1a0f0c00903c20d02212c07718bd0d0628c831380ee31a20f0c00903c20dcc1d5835d08ce0cf4212841d06820c4a26bc0771941135603b84bd98f6328c55c82fa83c307840b044bb819202ba1aac1d507f9078619e842503c200241a042fb85f60714121815c86830d0419f8355091201dc6598c69020212d437f86e4896b38fc3a484b4855b002468842a381ce03ac15182ac83c300240f04287850e0d1225cc07718ad078628c851d067a10942448d47072e0e741cf83e900ee32cc6348101083a12dc1d5838708d2078225bc3450dbe1b8472f866d096b01342be80b0896710ac07044af80ee3162255c077193d129603b8c88890719d4079445380ee31f2212c2cb072e007c21283c308a503be0378397073a0e7c1e183870e52387c02881eb039e06fc0da84a508fe152c07780d50bda117423080250212112e13b817c884b058416543578e9a072c31e805c863305640ae827103090596688816519e90b2e36a801e857b34742858d42819701dc5d1408780ee31b200fc087180e032c00f41e186fe11fc26284830afd032e28780091859007e0438c07003e00145c8408780f60b2c065850f089601e4065807700f6021c25581e10a32001c5c941e18a322a4c1cb8077059e11a41e081b501b21092043c077010e14645c98bf706ae107418c40cb80f60b2c15e801f00f2032c16c8161095e01dc1ae8373098611d428c81e117ee30c4207841d09630cd41a78318895f12bc1cd839f186a30dc5ff8c33051611c4712849707a912be03d835d06e6130c23f84ef01f512ae1658519185231346008bf708e20a2c20e872b1c5e307424dc22f05d9021e03d82cb06e60d74261807700f6007c03c808709da036423f842589f213b428482cf0256173c31180e107a215fc06f870a810f01e400f835d08ce0dcc03b82d905f201ec261850f084a0db4043872f08ea0c6a17cc0730962020c01b41e18a322a4c17c408780ee140428c82cf18022fdc626841d051602d40f08e2e803f007c0b086d4803f021c54582bd185a198c1cd8495003e0d7425884c30955021e0b0849b095e007e041808705d2007c19a44af86e6126c24a84b1095d12562078494896301cc1ee8026895f0dcc1ae84c309361d7c255c31b05e2104404f83f5025512961bf846a89370af4225449788861d4224ac36b0669124614c818c891b146464c448b8a3232ca244c5210a3233fa242c41d0aa1120e0f5854a88d701bc17584c700ad014626384c500ba015c0f5805088d3142422fc6230d5a1882229c5090396049c38e416187360582227c1cf1c3d) (q (ReplayFast.packedGroup 6 0x5840d482430a2e36d2156c07900120f8c27882ac85d707741e4843305d513c60ab832509e2150e28d8cf489e30dd429584fe85f30f6c17c44bd8a363552234c3e90a5611a2206c06f006d0fe628d8d52872f0e5c23b847508190ab60ab807905590a1603c8db2839f146c6654157839e0e3c0508157050a146c1fc84bd09e211bc16286f107f61adc38184fb0d9e0a0c07580a903fd13c60a18544897b0fe40e7838f02ae0a1428d85110a76100c0a18ccb08de0b14246c1010d9e1bc414183fb01d50fe60e7838f02ae0a1428d848d08d60fe2246c511003e050c6bd43f9803e050c66042858a22028400f828507f212f42358c49000e2fbc07cc0f9091912f6050833f18010fe6288803f0a76100c0448cef033e36641628101031608d437681b109e10a166fb846b19c1055e0e7838f03ee14ac19280a1097a146c28a854300120fe46538af908de0b14378851707f61c0c19f8d0509f6099c20b810102ae03ac1458d0680c30a140304545867e2fea2a1c52b064a12f40e7851b06ea007c00484ff19f112f60e7838f0a560c941fc83d7001212f416286f10e0613ec20f84170d6e07dc19280a10a2a14c45818d47046a07fc14581571a9114c60048cfe87f30c9429581cf06ea13fa17bc51b1985073e17b840307c6073c00381430a620fe428d80a116222f140cf86cf024e13dc661833f01060a0c60c831702020a4c74e84711b150fe600f83f88a63028400f8deb19ce360c11a819f0d9e0cfc0c58283188206c40ff81010a5f13c435944c582b6073412181a902c10fe628d8d72872f0e1c1fc835c839f0f8c29f83e3098a0bdc05080ef0a62001c0e7851b003e2c3460b8bc30202067c367812709ee020c141831705260e5c6bf41cf814203bc0fb852b003e35dc5a98c3917be08d4080819f0d9e049c0e784f7010639c42ae831704a20ae447f891f0a5e248a298c01f19c2146c66044c582860f8e1f182f785ee14c42888137098a050c28d8d86810b1c7c04245318a6214fe0968537826204d472445318a22007c6fb81430a3635ea044c19f09ee02221e1c3c31a49148e1458e6c872f11c473642f785ee0e5c00485230a3633ea291c52b064a13fe32182cc872f0bdc00483970a5602841f48469864a14541de812d069a13f427584f9080a11a421e4397803e0e5c1e1c51b19f10efe16683bd062a18b439a4397864a019217bc2f70012131219fc3c90e9a07740e5805d05c21d4a17bc009003e3494581812c81df0f0c0774065803e0b3427e806516b90a86214834a83570a840d542d988520bda042c6d7077e021200fc079072e01e400f404d88de388a00fc2d90a22143409b804d003e0cfc27f85191b8d13fe28c84de89c736ec1c782c519a9137e6e48db9071e11ac6694397809a137a16cc07905b201341cb44e1871e11aa16cc07905b2013428c84a485b301e402682d909bf14641ce448d80de387c02a818f09a2113e170811e873b01ec6df42d9873a013419e841d091a15441d583af05b20014290851917b2113c6ac43558a360d52246c04d003e14646dc439d8a3201346694355890635520f8c1f10c990b3e14b818e842f140430a41578a020b3431180e101da16142e885f7052e0942053c1cb042d013605385130a4214640268b03059a33fa053c5210a3201340ab839d1a390136053804d0a320472158c07700f631e208ec07b06a9029e03b82b1091a11bc28c80a7009a04742908c7a823b01340a8811d059e1bcc1d7837c891b01dc026801f0919137628c8cc68813146463d43f580ee31421a1c4fb06860df2053c0a707ea143c0da43f5814e055c09440a787ea143c0a8804d0a3a14640538ca087eb055c28c8b4705990de628c8d96868b01ec6c742fb80f6376210bc18f00ba0a0c5a8404d8a32013207bc41d09f503ce03d8cc4809b148410b804d00f63632026c21707fa03cc2048483023a03dc379804d00f63112026c3af02020de4024804d0712017c0d8818b031e05740ac81ed04e211e401b421781e6102420e821709f615443838e35075e110c08e8e2505061d3408d42178a42331c0798571026e0fd408e8e350da60ffc10b82cc823b085434c86b905f63892079c51902ae01ec1a2841d003e1374290811d19de03cc1d78550823b1474290811c89bb380c2878dd489b3136428685111c0d136669985091a691356189850d095512d625a850d0a123512243cc690a22328212fc25f090d131669885111c0512f6659851119dd0d4603d8350878301dc64c435780ee314a1a0c07b00ee319a0abc00906ae14340ab851904d701ec69d415786ae14341e0800902ae007c1a085190a12143425884850cb60ebc0e5826a86af0f04003800902ae0d5c28c84b780f6382a226c07b1a790d5e1ab844d0a3212aa226c48507560ebc28c8bed089a311a245c07718d50d5e00f83571a650f0600481570782143424544b59a86144470944b19c021434698437380ee31921abc01f0a1a146470041578a3201ec1588409071e0d5c288815708de11ac1bd84d70de210742e343578a320024204838f056212c41ab846b00f60dca235c46f1cd211fa1abc38f08d601ec1ab846f06f61bc41a185c6896314ac19283af07ae11aa23fc4030cd511ae03d83570aa210741a043738a420dca213c5191b05102600f85210a32360c5b282cc87fb) (ReplayFast.packedGroup 6 0x1bc420083fb0d6e0924145898709a90926237825f06ed064e1e9852b064a064c27f8ca6832700fc079819307a60fa400084e1009a1bc438184fb083e121c28380b70a120b3417682d506062c2400a824905351426682855f1a05064e1e98aff059a33ea089ce530226064c3b24405877a04b41a68507080a13ac27c853c89e3146c25c448b8abe166a1e9c4e3091504261158393029a064429a85ff0b3604242af83d289c700fc19f44df833e0e4a26cc19f029d06c603b81b089ab01dc637448b81e6122c1f484d5077a10141a644d5807e122c00085070ace147c584812c8917122c28d83128917122c25a437783fe38bc35c84170de60ddc1a6448b8916146c257c0791a21122e079803f000208d423484e1009a1bc428d851f0d6e07fc1458d49090f3a8c28385611a9d11a628d8d30887b01dc627435780f232a21a9c0791a1903ce03d80f306ae0d4a1dfc47306f50d5e01f8b6d0d910d4e079826a82e3147c70740cd8b3203342ca40e58d3e194c0b880e502b605340f282e50e260c5a0d2c30306220952085c713002d03ce28b807b01e614ac01f82ed038a042c0cb40f3807e000428d851701e60d4c1588b151b2602840968ea31b0236541c7847305160dec37883fb01d604040d2433f8a6e1b22085c57f021616d45b940bb81760cfa07cc51719d1022601f806580023a8a028cd071d46341201fc077003e014401f850100020efc00f8051007e324c192852b011214542b8801f00c9022600f803f00a2324c0038b9d01f202241ab43bf992a19640048c6280cb00fc028806486af146c63a40658a36019463a4351886e0772025c04b00fa109201fc6670012014401f8c4f0a1a12bc028803f189e00fc028851118b60d4429f862506ad050e28084370b7900fe0048051077e10f40a184e10cce140400084d5091611a401f848689ab146c26a44cb8a360ac2245c6590ab23172243cc6b0112114a0a1c0510682047428d8143056110f6004843c88d30cfc5fc443d80a2001c33384870a3610f433c82cc84bf03a412f81fc887b31742888c7e877f199c004850100020efc32c843d00a206c21dfc3bf00a211a4004848a88d314fc21ec3bf00a21404000843d0cb200241b9443d8cce326a1dfc43d077e14fc3338468877f132c21e852b00a20efc15844cb887a14ac19284cb0ae214fc28a44cb80a2146c0048667090d131614181fe887b01442958325087a13fc25ec07718ed10f6028851b078102ee1e481cb03ba02ec02e41b1954204b2041c51b193101460d88051003e10f428d807b010510f603d8df0873b2c1c1668d00836301ec0048051010610f40288083073a08d4050851b07fa0cfc6228101033e1b3c0c58283036214bc0ff439d810601441ce44b180f236c221ec51b04d50e7628d807907390fe628d8d3a878f1aec22f84cb0879020e25883f9097a01441e380a1034a01440048cfd0a1a363c58a8375014200fc00380f3178e067c36784f7024e04040418e71062e1a3c15c80b71b2a11cc300894e897b050c004805109790fe6004805107f2050c028800907f212f658082cc89630f1c0048051096200240288143160204b469744b199fa14fc6c043f999fa14446c843c780a2007c6ba8051003e00240a18d2285d7146c6ff42878a3636fa0d2c33f1835055e21983c70699050628d8df080a301e40ab800909620a1c0d2850d0282001c1fc847f0e0e110c175851b1a22123402842eb8142007c67c8c0319fe2ecc28b82eb1a0912d628d8cb28963055c2018141034a0fe423781011d3a1236141816a87f3002414381a50a1a0f8e659851b194d0f5e28d8d2482af002414381a50a1214340ab84b50a36340a0e7c1cf19dd0d9e24f847c850f15640d24261850e07fa0d2c157034a09841b380a1067e311c28d8089183d0d9e01f815702820d9c13083d708de04041218e9c87af33b428d80891991098619283d704c10d9e201826182ae002425a800701420d9c2888bf501f20224130436782ae00240a084b506ea0c9427f851b1a010696003800902ae007c5ac8d2717c237d428b8dfd02c20692195c46f0e0e1bd427d841706cd0bce18d81b788660f141a6414182ae028400f8141026e14340db8ded0962001c5f285171c120bcc1758c4285e7143409b84b1007e02241fc41b78a7e06da130c51b1b3d06de003850d02ae028400f8be1036e098461d41b7807e007c2868df50112069628d8d788283055c050832b0012001c0a084d91a6612c45db8403195e145c69b81a505d630220d2c10115fe0fa432d816b05063a7428d8471127633ec0d281b705e50506004815707d205041f143f98a3636121f6c133061604c4188822d013d0f8e583812c86ab100c74e432d846a35e2195c15707d2007c0048d210282349a179c1c105e50c166aa851b1b710ab628d8dea839b0b0c2fb41618ca606f40b884c482af0ab40ab80790a22073426f816107c60c14196832b09c20d54612432d9b760cb466a430587c601e4156851102ae0fa40508403060a001c07c8bda87c70ab40ab80790a22073426f816107c618940a184bc87c7073403c82ad0a22055c6dd8cd509c611bc246432d871e11bc16286eb0de21b6438183ed0659090e14186ce839b0ab429f816180f20ab40ab801f000e2f5400f8db307f2007c5958db302e2194c0de815b039a))) (q (ReplayFast.packedGroup 6 0x19428f832c81130224033c03f009e019c00481c30a320cfc65941c395b61b2465641a198c62abc2a24105829a053c0b781a881e7338c28b8ce081d314646ce40b58a3637ea033c079034202d4033803f001214846838b230d9102d6033804f001234b45b1803f0d91019e05a8067038601e4004803f0a422c2c3648486816b01e40d0406780f2068407481c300ce02d401f80010a3a086407940e98a42070a05ac28b08e210741f981470e021c1c118867f0e96110c0fe80090ae211c42f482ab04361b0411d80b301d1019e14581c308e2002405a810508061b6c380874b00f200fc1ea852108a6019c1aa4105838602d42908534816b11c420e83f30e021d2c33f814704660a2c17980b50bd207540748105016625b472942d59b6a145c6d941c380f2013c01f81c303420b5459580090d92342a16ac00900ee0a2c238804f007e000417582d504320cb41798aaf0d92318a196cd2b16be1b22175c28b08e2013c20186db0e021c1c3a5844303fe0f541968c9485ab00fc108cd2916ba1b220e1c079009e00fc000852b00ce0024685828b00ee318c19c8211007a34a420186db0e0e110c0ff822f046a0bb417541a185da0b540e281a1031d05160e1869302890ce62c18239028d0bce11c872c828b02040a281a185ba0a6a033c5450342019a175cd79161a151467c421196be37f42a28d2a82ff11c46f7404f87d201e40bf80510012001c175821109c62ed41ab8425034e05ac27b841f0506013c68c829b0e720ce4080806f1809013e0b58283084a0d5c01f8001130e013c68a8353080611bc74e8101017630120bfc03f00023914003800900a20bac1088afb02fe2ed2175c009009600fc6898b370d910b4e0f98074834b01dc55441618a2e364a043c6111a7d013e0d3816b009e0e7c2f8854080a300240b0803f00960144043851f05a5058600481610142021c02881f7009606946c7821119f90b4e69f8b730a8a38420e7c27104a5021e00480870a3e021c02881cf0197146c6a340878196021c0e780510012012c01f8001194e34146808239083e051c2838d070ac2340c20183ef0e0e110c24686128197021c02880cb0801097e00089868487182468241cf8a7e073a109c3d31cfa0c5a108c03f0485073e1088051007e090c28d851f039d084604380510422362428b8d82842305840438051009600fc1088213048715140d083f6847f17bc2a0421388de368411c841f048638ba108c03f19922b442a241cf809638520c9c193198e147c67841938a36097a0b0c051010e032c0d8851f0801032e28d851701e5019e181830b00cd021e02880770a5d014604380a1007e00042028051007e002400380cb00ca05845808bb902ff069c16c837107020bca0b0c0b703ee05fa0abc2eb1b01041e08080ea8197001c0048051009600fc2268be901ca382c28d8d8e811711bc2ed82c480a3021c050803f000210140658161007e00042838567010e07dc05b808b05b20024083840300a212340bf8d3915fe11c40d38e9d07020dc4080831b02ae30220bfc545060605fa028c03f0002141c2b3859f08de11fc380869b06fa0eac1a685b7086616cc01f80010a0e02840fb80bb05da154c4f881c902fe099c0808051046a24720bfc54507a6064a083c009007e0004283855f039e0024005803f08de0004283855f0142167c0db80bb13e215640bf82350422040448e85ab0b6e25341a68949088e0eac083837d0d5202aa108cc11152e15120bfc509163a1512045c03f0002141c2af833d0012001c0bf8211091a11bc23f87010d360df438384430cfe11ac1c5838d080607f474e80e904260404082808b0d0e1bec1d84211976e29ac36441cf96d2151469a417f977a29d42a24161801200fc00085070abe159c043804b01760584145817f08063a9419f875c82ff352c5c286c882c32e2c3648d4c8197001c004803f0002021c0508405007e0004283855f0196073c0bf81b705b2032c01f80010a0e159c0b0821107560edc2ee8add195e0c6c0d68370842306dc16c834906ca069c1b883f70635058657a8cbb19e6058428d8cce839f00fc2018cb7176203940e7417f97562e9c29d81ad01ba0e241d040cb809600fc65a8baf01ca33b428d8cc8810f00240038087068201dc01f8b9f01ca132c64e408780ee032c0048007007e000428385670abe021c0bf854b0012146c63484d701ba100c1b9417f807e000428385670096135427f85451949032e0048007007e000428385670abe13c4043c59f007e0ddc0438403019601dc2a340cb851611c40bf86db1d3a084438087070cfe110c07481ff05a608fc361823b01661cea043c535010e03940654377887a0ddc07283f48a97012c28d8c9e8a8f135464180e5174915160d0866083030c0c279830b0536060229ec46f1b15129603c84a48a6b01dc63f452f83ee069616681a505d913fe03b8ac880970024025448780f233d21aac07718b906c603b8ca281e701dc6404051807e0004028850908e20a2c1aa404b8096121c0d880f289c701e468b41b187d200fc00081b101421012243c53f0095100603b8c7a87a706742ce43b580ee2e821bbc0771729012e271804a86e7083c0bf425f8a2e3332124c41f076a184a0c9c29b0029039633b80e4809703cc01f80010326012c1b9843d071e1384026853b010e) (q (ReplayFast.packedGroup 6 0x1452c810d1516107409882e9151a1d7c1c482d514fd00de1018506802300dc3af8041026a04c47248afd000a29940088467070e04cc01383bd0ded00460088b45008701ec72e401180221d7c020c3a707ed004619080030022010c00a82830ebe0e7c0078135025e04c418584f30266088c02087eb0f6622744a583d903c601b432f8e4f01662b5c4a7832f0ae201f403c8b2680fb098474e82310125010603e8a870082003a008c07d00862a1c0078135025e2b5c08080110f6501f6021801505060c841f4800f002613e4275812f02661c7c5a0843b083a21f44a480a313fa38bc59382050005010e3af837f073e0c4409a8131062a04cc7248afd000a299401282230e6a05f2020c10115ad003e0218013001e2acc09a813105d22aac29b8009154100de071875e80370c7473b400f86ea004c27584fd09e6003c53d80a5079a006c56480990902010400a401b803600541ba84eb09e600dc23e401b8026003c53d80a506ea13ac27e83cd09e62a7400d803708fa0106020818707ed00de03e81448037004c01b8ac108ce006a052c013006e2b040528467153a006e237801b156d029618f8013006e2b041bd86f10d6e01f44c380a480fb004c01b8ac10a22143c03e8aa0814b0dd418f8013006e2b04275831109e60c0c10c8ac50a0e15942b18aa904aa11ec17680150c162a92007c0a5002604d40978671001d02660098473153901f60048aaa806f004c188813502620c2c2b8807d1c9200dc1fb822d07120c9432e8aab153a0ffc03f82e9156e022c559407f80f6026203ec07f0ae201f2071c32507ed01fe29b807e801f003c552407f80260b6c03c8aa9026604c404f840b156e2a741ff8aa1042a01fc071813f03220fda071c12f02621a6434b8e350d6e0fc41b381fd01c6223a03fc013154204d4099815f004a296c0b38ab880fb13e409884f30266027c20a807b05b500be2b782990419004e009807d026a04c401b83f7034e00bc001401380260c847184013802602840d2807f09d613cc23e812f026603da03fc013165e04d4097813315aa0604585867101822a1420b807f053a2ccc23784fb0e021a6c0e2804107560a7a03fc133025e004c0c08b0b017e093c03f42c1826a04bc38d418180260544160866e81ef0304009829d086201fe1fa8b2a80270ea407b829d00fe04bc0998181017e093c009418181ee01fc0fb8311025e0c0c099818101810ea607b807f025e04cc06084310a3214745be4099826204cc2058098830302fc218825281ef03dc0fb83ef084a1c9c1d4818081ef10941f781f701ee000400f83919d46060207bc39101ed0ea609781330752093c05f801f1d4510961f7833d00ee13e4275812f026618ba202c1d303010fbe1f78131026601dc04c839185b60ffc107812f026602fc060822f082e0e421f7cb4f080a0fba0c0c4eb0301103e2b38658880b04bc0998077086e03021fac51d16790fbe5b9851716d9004e5af851716a5003e2908aae801b04d4099800f0f6a00343fd400f826a04cc009800f0f51029609a812f0792015a020c135025e029402043b1862204d418a813302fa00921d4c4f909d604bc099831f00020c8c05f80c1049e10e2192c19f064a013c004807b16010c967308325074f13f427983a685eb159c17a43a7834e0ea2186ce350de60c321d0c38d0b261cf418d438d881e104418d438b8ad608221c0c4571c310df617380c313e10a46148863e82ff0df466e817f1bd10df61be8df308e6337a1bec46f08da33920a5c5130295073e17381ce86ef09bc24883a71cad0906120821d04110dce05d800286e3159410543678d6a0fc20ddc1c903750d5e1ab846f08e2375a1abcddd08e6374a1a9c353197632c42368cae86a724ec23984711a5d0d3e1a78d95198a11cc6c0434f869e11c42368cc2869f14f46674341883e0ce673c80b080b301541a78058811b05ac04642af88c20aba196c3c50b2d0bce070863b01d90bae2ea846501860304173825285ab13ec73382c485971be419b84550d410aae31485ba84930e6c19b421b845619f2049c493012506562868544828b0c8c0ca40f7826604c404c4067828a019c28c824900ce086c0048d3101ee1c0434d804d0ab2350a10dc0670a4214c2033c06703870c7c0d0406780ce05160d08503067d019e0338249001202840fb804f07d234842378003028a1564165821a828b02840fb80b7028a34b4603828b02021e4c738877e80cf00240d0850300ce070a124c321034106ee0dd83168477146c5ef423386ce17da10dc1c505da056430d857e8427146c70242119aee145c6be41d58a3637e20e1cb530d9234920e0c3af090906f628e8bce8343013c001410582021dfa079c101046a0982040c4970bd1019e28d81d4809f041401f804f010200240d080670002070c07981c50afe063c2f98506834301dc0d040f380ee31d2044c07719250206079851d011214640408cf081e7022402780f301030204082c519000200fc0338ea3001214746a38b7d0d910206000803f00ce3a8c040804f1cb20b52040c1c300ce013c01f80010012075475181bd0102100c4c38210810308e420f824907de0a0c37f8707031e02043a48443038202c40fd8101041e2a2c0828c0683ab33e458686c8837b2d7c6958e7d037a1b2c14b821283870024033804f007e) (ReplayFast.packedGroup 6 0x37ac1b98c41020200140588be3082e096a024c0f70112091c3598e3f014204ec04f801f023a0404059800517be198c17c839b075612541ae804905e2017c174411d8166007c0778c38811304ec04f811d011204fc20b8005076a0d8c1a483ab0aa20f040598089803e022209fc09f04b600141da413b8972007c67083fd01ee091c3598749046a028404f850f0a0204ec06480db015e105c20f834b04b639d413985bd19e104ee07b82470d621a54359869d046a085404f8005027604fc0af81db175904ee0c8813b0d4a055207bc09f0a1e03dc6cc81a919dd07ee12d81db082e12ea0d4c01f013e143c6fb81a90166380a0d4c09f0a1e135c00f809f0a1e37dc28981a900f638320d4c23503ee0cac2aa844306c607ec00281a881ef027c287801f0a3635ec03d8ccb1b2203dc6c3855506c60d160028bcc81ef027c287851b003e02cc6bd4085813e143c2858085071a367a042c34507d2027c285838b0a36332422980850bae38946d082830516368c04f850b003e35e40028bcb05b203dc1194085868a0e2c28d809f0a16114c664801f1af21acc35c87491c6a00145e5836304b60d2420b83f309f6119c6c2808506ba307c17b8101072e36821c5c345013e142c6cb84ab013e142c00f8df5048e08d435986b90e9238d4676800517da096c20b80b109f604041c54345813e142c1a2851b096d0e2e1c58e00871b027c287850b0a36384a1a2c09f0a160d1207cc0f919cd02f6195828b01790e2e04f850b003e37d40428c4686ff00145e4409f80f6027c1bf807907150dfe28d812d007e32fc01f812d003e358c0598d6507220dfc1c6846f0656145c2178d6f0732041c03b8c7287330a0c14582331ae10e46096803f07210e5e20f823901610dfe1bf803f003e02ec2418d62872b00145cd43918a36359a1c6c09f007e04b428d8c14871700fc04f812d070f146c6a84381853208ce280823286ff146c04f437d80de0c4417dc2e100a9027e01f809f00f236b204fc03f19b200fc03d8dd90002007c6e78373186202cc6ea809f05061404145846f1bca199c64881010596378c119c1b70c4608cc02d409f807e0bec01f8cd9007e007c6e780b31baa01dc648846f065610bc08380bb186100ce019809e840f081c0c6437789921a021b3c18f03be024a161c20b05860e2a071c12701c5042e23b810a85b701e416d424180f20902169c3dd0701087e03c821e829711740a541098a220422010c3e700420b4a1a1c12d1ac90d066698235198d06162e085bb08820c2c2668459002505760c280f504e2057211ecd7d0a32366a11bcdb5083a370a116c22d046e35f420e8d92846f107c2118d7482cb08dc11e816480c7131c031433385be005a192c51b19b10c6e24e84c3126d04d61b1813482ef102463a40a5802202940bb8148862f31ec18d82b1062d0c6e02783178a3239fc63a431598f60c7c28c8c74852f0a5c008431180de016216bc31f00a2000a08cc0d1004d031609080c480bb0f2c08c81d100b907e63c5879303f21e3a023c2d7008d0c2e27384f508750a461d985ca843f087c148430380f2144c11082c304110bde1cc8395077601b4150801285df034405f41e3878a078a09ac25b026a0d2216dc22112e10b5623786f31c6a0d0a166c4f512050b2e11c834080ff079c187830100fd0b0e16e814f029a09c403e42c18a323302106c20b041a09bc0c7818d0d7e005a14ec4a905e9060e13e818285130344131c02b004a0f9c1b641e983d21b420adc2ef02b5044e311854c808f12fc023811284b3096416186bc84ab0ae4008424f8002134426480c082b7134c08f414b89460f84009411585660b7c008400d82b2056c351814b05ca0032029c11500a6063c349829a846310cc1a641678a3e2f720b2cc850836321a0b1c16502c6059c6ac422d98ea320420d8c78844717ac6b74205899a02fc21f42038a36372a0f1c3b7002506ee2908c9683730df409041ab88ea0d720bfc52102fd05d603b80d1018105ce0b98175002106a65f78bbb042a2f6209ac4c9066e0f6c09a41a588aa10e20cac2f719cd061e1d7869083030f741f2862082170a2423a8012801b0034085417b801a06ea09ac00d059504ce006838c826300341d0412f801a0dda096c00d0599043e0068194821b00340d540f7801a0e5a071c00d04c502ce006812c814b00340d44099801a1c2a049c00d037101fe006868480fb0034341406d801a043a022c00d0d55005e0068016808300342744037801a136a00ac00d079d004e006831a8023003418b400f863a143c10c400d8606004c0078311001a095429b80110ebe0c7403f8391080a0ccc1f6400d85da0032007c00d001e00541fb818702ba003c0228014801f0044098813505d213ac279807f08f900361fb8041002204c409a82e909d613cc03f847d002a061c006806d001d003627584f3002204c409a82e900fe11f400a807d0a6e0c4418a800b02f600dc006407d80260c441818251008b080403c82da801f13ac2798011026204d4174847d002a0a0c007812f14d629b452f810108de242c3d980450c8900de04984eb09e60044098813505d201fc23e80150ebe0c74007823500fa01e432e82db066600da049c53715f20014530407d8a6e2bec0028a6280db14dc1d840418582004429b807f151e003c09981351502)))) (q (q (ReplayFast.packedGroup 6 0xa64097820a81f3069c11f816a80bf02fc32780c2801b065402f821701f2040c126800d021a08940ce88ee844b017c07c8195020609340068229021900360ca805f001a085e66b819500be001c1938baa80bf32bc10b80f919ce146466e80c5036e185c009800517560d8c02f4217995e002466b410385da0652011c22b0726040c011803283df15ac18182da8067104c019853280b3142c02c41e38026078c153416f86d605ba0ddc235037507ae22c85cf05d5078616e827104a106e60dc80c08097013c02580511b81076e2dc863b0b8106a621b80c683230a2c0fe4173802a0cda0b8c3e106d905be1b48012829f00cc0a7416d8012001c5cb41678a3634720b1cde50a3635c20b0cc730a3632420afcc150a3630c20acc1590a3605820acc1711b19055628b8bc88287145c6ec413f8012001c5dc413b870e36b2099c51b17cd048e28d8de2823b146c6ec410d82da05bc00840fd844a0dc204ec09d01fa11f2085c31f0d8903ee307860d0a2902e605c805481ef126c2e140f5802a09ea076c2df04a901d600e827d00ea13d473940df8346063206dc457087500c61808030813f05cc0ac406d852a090400840598a1e117c27a82f2807f031400a8349046201b4009838506dd007e28d8c5c802b007c00a809f0a260c4c28d812d06a9007e04f8513003e005425780790a3604b467a401f802a027c289801f007e0164053c12d19f1016600a801f007e027c28983d6807f02ec03d803e80930fe467e403f825a00fc00a809f0a26012400a809f0a260f8a024c10104cd00fe04f86170a1604b401f81eb0652062a01fc0590142029c059809f0c2e012400a850f0a2600fc06d854d0a9e133c09980df022603b40fb80a104ae005404f85130c2e04cc1d580b30092246407d80f701ea0d2c2ec8915082e1164490852504d634c42a88cb281eb005404f850f0a260d8c157834701ea248448d88ed0a4e0fac13540fb863611f424f89170a5a248a06fc1f7014202dc1a9810b01ee251c11a862b123a094413a826f04e2253448888fb0a4e15dc0f040db814207dc05380b3013e185c02480150a1e144c06d80b706a603dc06281b70026042c11a891d01be0b94128827303b60e8c07d410b86a6340c65385231a0d03de0fb80a104ae03b448e40db8142029c059809f0c2e0054287850b0a26140406d832d0a9204cc07b810b063611f4250833506c607ba085c1f70142095c2fa85fd05720e0c19a82af068e042c11c891b124a1684490410b9a8e146c68240f7813e185c28780c505e6004c1a3833506360a7202cc0a1014e02cc04f8617002a143c285851300b2036c1968133025a03dc06282f304660d1c149833507060c6c17a40f783ee028412b891f01db08d411c8d0480b302dc1a9894a8093027c28580150a2600fc15e851b0739005603c8015003e0124142851b025a354a018c1f300b1005603d809f0a16143c00a825900f202cc09680490a260c14018851b1b7e334c2aa8363000a2f62018c0b71aae32f46b0834f1ab635742aa860106c603d45df81631355005603d80770166027c30b800106e6036c1e280310696096c19880fb002900c604f861701b60f1409980b300020dcc1bb8335063600c42ec829d002500c604f80db0c2e01e41e2813300020dcc0598377066a0c6c024812d0a1e142c2768429042e15240c580310ab603b40028bbe81db0124002816681b7185c285834d06920d841e340c586c20a82057c45b05a102a628d8d56814f192c4f884d1069902260448dc508e636da044c46f08e236f2024c12d009102161e4845e80c3140421b81b702860d442e080db0c560312024c0610a360122030c01f00c2012403b8c7500f635d407b80851ae6145c6be8cc108de085404f850b01120eac05481fd0d7210840538107182d02a6141828b031e35fc0e4845f0616038a044c551053e105c37886b71c4a170c145822f01da35fa042c061003e021407b8cc100ee31d404f839b06ba119c0778c17020200145e184950216148c6bf40618112027c024800517520d8c28b8ccd04b610cc16c861700c1017e099805e811301dc04f8089056202cc25e8555000a0d8c5cc40898092022405980a88113145c04440a981ee02a42e186b90092027c07380b104b6105c28b80ae81cf11bc18640a9813e08bc11c8089015e105c054825b016602c4237832b000a10bc5e780eb01da039a044c07b1b2601ec04f8005178e0d8c12d82d9069210cc04440af81ee027c28580b3015e02c42a8832b0aaa00141d5844306be2f3c22f8e2501cf0a2c5e840b1800a2f12057c09f06c6096c1a483ab099215446c482d901130be4030c1330026017e1d183348093027c00f80491aee01ec2008cc71b1a017c11c8d9b000a2f241b1825b0692105c21983ab0aa2360c148810d05ee0cd202fc049013e331c200801f1aee03dc2e186b30e9200145e4836304b6105c05880af020203241688c1c809303dc04482470d621a5435c8e350de61084359869d0e92110c11a80a10276027c024805f000a0184073832b027e105c05780c90246057c0ed811c82470554136812281cf007c61c8bdf01571d340e5837c80c308d400f8101015602c42248417027e2d5403d8df108de0a7c162841907e2098407383ad091e018209fc09f0656096c08ec07b17cd017e04f801f0002) (q (ReplayFast.packedGroup 6 0x10743864095842a0642040c0811c49010673080150cc60e6c020835c811701bc01240878336062a041c3a5019e069c32d81e9007101ae1458106803301ac00c800506ea07dc00f821680d7147c00cc00506ea07dc00f815500d20dd40fb801f038a0064176800d02ba08bc19581ed088613140c4406984be019c1fc806706ea07dc00f806b04be01a467e406b84be021c033c067000a097c1ba81f7003e04ca033c37503ee007c12f8067000a2f1a033c06706ea07dc00f8069838a00641768319049a0c240fa81ed02260652033c00506ea07dc00f825f17ce145c5f5404d863e103a00fc01f063e0a8c006401f863e007c04f8134803f013400f8067038636a2033c06b00d219ec0268067003e020a034c06900d7096c026801f0116019c04a867b00d50256004808b803e0d0a035cc7701ca3192034c01f03550136081825f003e055c00f825f1ba600241938d2e803f040c00f404b815236fa01ec49d0942103200fc247003e0134025806b0a1a039403480dd041e022c18f803d01d61434237851b012a3722075c50d0a5611bc07b8095880611ac39b83890bfe06b42a0408b8a1a0394101406b8096013400f806900d60c9c085808b0a36371c2708dc88117356c2708d5c80d70c9c1014069809a36b409d83868097013400f825f1b5636fc025850d01ca02a2025c25f063e012c001404d803e047402680dd041e1434195844303fa0a0c04a806902f20f4c0bd404d823a04ec00f806b028603ac033851b0aaa03ec270838f009a022c37583ff0e42042433d8ca081f719ec64f40eb823a007c09d806b0286019c12f805105b211bc2aa832b06ca10bc221812301f60a2c07581ff01fe08bc0d483168287057c16c8143036e078c27785550246146c6f280630cf632420a1c2d908de15541958365085e048c6b8828b020e19ec63941238ace14e4311845f04a2076a035c13b00d6048c111411d80d604ec12f8d6704be047209dc327003d03de6ae803d1ab5007e07b801f063e068412f80091a1d03ee33d8c8281ef007c035c25f05ad007e12f801f06ae04b409d806b02be0cac21781630516041c33d816080d7097c6ee8c2f1b56359c031867b191d018e11a8260803f050c031806b01ee007c2a18d10803f019c33d801f18d103de035806302ce33da031c00900d602ec0a180f71aa202ec60a846f05b2097c18f8ea3036e078c00a823301f60a0c17a84a100c6071c63985bf03520eac1178529053d071e083867f038d01ae07b825f063e01aa0a1c0f704be0c7c0a18d3b0a3633f4035cea300d608ca0a1c0f704be0c7c751823300d60024142406b9d5a071403540f781ee050a11fc0cb048503de0e1826d04d602ec111832b088608fc156851701ee3782156c0f71bcd050e12f80870012050a135c26b1a3d08fe11f8e7e8287097c0a18dda850b359c05d8d1a84070a141018d5e850b147c14242a78d9a3a3c17385c08547027c19f42a18a3e085a0aac155179d0a761ca858e852b0a54004800717690a56684800517a509ee2e2827a851f0c5c63942858a2e356213dc61d19ed09d628d8bf284c30404145826084db36bc28b8dac84d7145c68e426188e6098212fc31f1cb5096e00a8e7e8197147c065406d851e01b2018c1e7006107ce2b582c281c30054070403380660e4a0cec5210339008e011821a80eb07cc03a425580ee0bba128c3dd06ed03f603c80fc848315ac12040bb826e02ea124c28b0019091e18f8372832f0ee42e5414581aa05c205dc521032e051428d851f017600540008ea31bf108fe00a825e839b077c14b8366828b05bc0a2800c8363148415641698ace188c0e68230828b065c0a2852102d200140048197002a146c61c8249186105a6002800902de065c11f801502d206c428d8df11bb204d45f341b18a3611bc0028009002a00040d8810105963a8c5f88de3026a37e20d8c01500023a8c0d84169800a00240cb8015048e0a8c2588169026a2f5a123c51b048d019600a8064848f05bc0cb823f094a0404123841f0b9a1bbc27d4249826a2e4a0d8c51f0361091e0cb801500023a8c6fc81691b9508fe2908009000a0054156851b17c604d46ea4145802a051211dc5211b99065e290819680b30c74751800f05e60b3402c41979cfe39ac0cb423982f60b3c00842318c46159c02d82298bee127c19742258a36147c6e541978012065a10bc51b17e1048e28f81228427147c10941fb83360042017c56f005d03e607c801a83c3159c00d41ab8a363752020c041049105be290816f01660f5a0b7c52102dd05ce33f870107e505be0598005047600240cb839b06ba06ac23b816f02e639820cec51f03a9065e28d8dce832b0a6c0c44193832e027e00a800280d70a4c04f400d825a0034653806b198e0b040028ba9020704d400a8e6a80d7003465f8009194d00be081802e801b064c006806b033a146c0868cb303c233cc0fd8195196507ee12d8363082e0d241d5869083c30fa418e81d31d4633bc0308c57042e334c1a08247000a1acc5d6874905b207ec119863903c20f4210bc31d1d460fa41c0420b863a390a088c3a50221067603581930a3604346598ceb085a096c0cac005175904be03b8e6a81c3049c2228407002101ae19280090969018621b806b00c2038412282c6821b146c2908ce081f3142c1d280f88207) (ReplayFast.packedGroup 6 0xc7c2de82ab088210ec22d8455013209dc04d40758646141418f805d029216f4155843b01b602ba02ec27f0502022a023c51f063e14840ea403d80620c8c023803d025a095c18f843f064202dc047878f0f3605940dd8323063e08dc645403d827600f40498310807b04ec03783230a0a0c840e8805d0c4e015422785fd007a11f2023c075011204ec02340898646141418f806f06220154095815b0309011e018807501121414089831f06420c8c05b859f00fa063c349829b05c616ec2e08459087613240bf87890efe1e3c3d18799046a011a044c321064602dc00680890f1201f407240758062024c09d80748127024c06cc1a301fa063203ac075034605ea03ac18d040e0adc159803500360c8419180b700ea003205cc17d006d023e191831f064205fa03ac32300020c74190809700ea00dc0048356806300c418f80fa80fb063c349818b05ba07ea01bc78b0f0604e43c24031864204b418e8031003600dc0048d64806f0c8400681410062006c0968033006e01f4141831d063e11bc0048d63075e14743228d6f01fe092c12a407d864604b418e807c806f00cc191831d006e01f60048d66806f0c8418f831d062a04940e080091ac500c60a08115060200dc10080b9061e0c0403780010062079c03e870501a201540eb84d105a2052c04d4037828204541808001063a141410480d9006e00c4382808f06b60b4c16840d9861e0c7418f808b0b4a023c23183331c3e0f741b6408f811e036205cc08b037e01bc05c8310822b000428281150412050c0a4c27304e2022a0a1c2dd08f2004415a80d8822b01bc1598143022a0bec008414384f209dc04541418a0a0004106412b85ca0b9c02a4125884e35ca08dc2a903b100ce0198c150236050c60b4033825600cc0a08125183630640a4836304d105066098033028230620a4cb8f051a00140f7801a828307dc0a08c1500a22e3c04180050035050e09281c3183505060288007171d049612f8124827703ac05d801a826709e413e814c825f0a4c14b4123848a017a08ec5191aa502ae71880aa820731d4147811d02062e6208ec28f023a00142898c5c823b0cfc0028c5c821b02cc0bb410b9aea042628c8d8c820f2f1405e8bd080d3097c0348d8081030a2c238808080cf14746bd4017824e0904033818d031e25c40e4801681f703ec28d8521001201046e740fd856e036207dc0eb021103de28d8521192503d619f80151cc103be28f85211ba1029603c80a481d703d419f40a5844213640cf84450a02052427b818b041209c405284ac81cb054c3c740e182f60a6c00881990311033e0bd862b00da07c42a640cb80f208840f940b58166374a042c2290bf9010602080bb0106006c08480cb032e078404240a9858a1954335406d82f6154a020c04301060c7403680411c6203ba020c04100db146c06780a900da06c400f800517c501b605480e500d902a629080cf063a02a4287820b04320382054c0cf016a02a40a08063050d02a605a831d02a202a40ac40b58076033c07580f7003e02d4236851b1bea37dc6d9860101020a2c08640f780f2039473f819c81d700ec0754013818a06dc30b801281d703dc06780eb04ea11b428d8bef17da2f643008249010103de07282a101d7001406740e5863a02a2070c19d00320892017c4c7005d00ce059812a8047008c01940cf8212091c00d40338726086c01981ed030502d629080b48107144c19f406d842602cc0ce406b82da0a72033c56b00d900fe148803e803304dc00c4063826e019a019c22b006501860968cfc80a30dd400f404984be0142017c4c102e9006e00d812d04cd006e07b801b025a012200dc0eb025a00bc67c8063005e04b4035801b00c203ac67c8375003e09ec03581d3003703ac096802f19f2018c017812d01d633e407080eb06ea00bc096806b003633d467c800d08de077c041867b18ba04041658d05024e08e411882ff0506038c083841702e5006e2b78079043e0a6431f821d02f6062400d8169047d01ae075812d005e33e4031812d005e033c68380eb19f211b4070837519f20d641c4837b0de20fec33d800d041631740358cf4819f04b401780eb19f2018c017812d01d633e406780e1838633da067c12d005e03ac67c8d031a0e11b41ba80cf19ea00ec33d8d0118ba1804072800c819f33e418f80a9047d018e0598cfa805f03ac01783d680c30a6407e402f816600bc030801f00c6146c68e80071775018e017800f0195018618f8565032500be07583d700c603ec031816f01c200bc006846f02de007c14a80cf03be049c11c82ff063e3a8c03080e30b1e105c0808235067100be18f802e819f147c06740e180c6038407dc16f08d1020e152801f01050386031816f025e003423781df063e00bc08180830a36032c6348d1101f608c2031c0eb0a3634940858063063e147c28d8375019e34740548007003e2eea054c0e11c89018e07b810b0a360dd401d812f04b2032c6a480a91a8a350c6348601001a02dc03181011a22253c2b581138c960a9a085c51b1a6202cc084c51b01d63492072c28b01c900ee28583a502d6069c19d803b0a82129c15b825c81f70a0c07940e18482038207bc25f025a0f0c075c12d091103960808e6481bb319c12f8c62819f0c7c0d08d1e815335242368d30805f396400a802e813f))) (q (ReplayFast.packedGroup 6 0xe46cd8047007e0bdc0224047808200ac0968cff002a009c0278d69026a0dfa01cc027008200d42cf8051025a33fc00cc019008d00de05980278096009c020812d1aed009e096803700a601040258015000200e40138d7e8073177c020804b007100de01b8041009604b402b8d7f00ba0084303804880bb00ac0968041009600d430080811981015e0968041009600540008026806f0104025802b009e04b46b180371af1014e020804b014d01060208035003e08d4025802b009e014c05d851b1bca373c66c84710516051c079841703ba30c2029c0eb0056013c0b3404b825a1484015804f025200ac00f84dd006a00540008519005a3a8c6ce809f051611c438087070e96110c2f481fd0bfe083c02580210c0238946cb810f0911012e209848a806b04b401a802b009e01e46ac80411b5900d609680350a3601e408e4035806a04b402540358a3600ac1f48079025a00d2025c51b00f2005428b8d5f036e185c098402b80f600aa024c015000208646be402b80920104015823b00120124075800100a6006c055813e809300ac096810a8057012c024802b00a60144030405381d6010468d402b8096012409680790056018c02080b4809701e4096804a80a3005419f404d802a000410c401f80ee03ac0288053009a01e402b8c8d003e01aa02bc051009e002406e4055802a053c19d405380a204b4020810280a304b42908408809b0134096810c809b02cc07b4029805233dc1528d51003201340948d6300a209ea026c04d005100f601e80478166007201ec03d19ee354402980470041014e145847107aa039c3a740478a2202f410784d8807b354401dc0b303ee007c2e240399afe33040878d79007203d46b94039807635ec115803909b100ee239803b07aa1d3c3798e3506f60e241c78d630e7e02a46ba403b80720a2c6a980cb042100e623985130a22358c010838f0c020efc30386f11afa03c42f4828305160b6c6a94007809e001c0088bc2806f00e401b802080730e942858111063a02440d38540806f15c407c803a806b355c0278d50804f145c013403181d235fa016c5190a3a366a015c1371aae02cc03440298252358a013cea31af900960998e72804300940148027003a00ac0168bcd00a20082016c007010635b2015c0291aba009c00e8d03006e00c46d3802b05fe340c014802d0066009c00e80e31996105c2a883af006900de6d2801900cd00c66818029004e007401880359af601441a24031804e00740168033030e001420e8bcd18fe01dc008402d848e0082014c0a51a06082c0048d6c804b00946c8402781660082012c25f004306d46bd401d803a33ec01280831ac9007600e8020804b360c28c8d73003a007c0124021804202c2012c0071789008600f8124803b01e473f81248023000c281833f00220c1c17f8027005200c4191812d00020c8400680b7069e0a6c3a6818f0042034c3b8805f003a09bc3c5402180660c547478104803b00a401380110062083c00080c9012e083c183820705fe0a6c1908323025a0d3c05b85050a0600b404680250f4209fc13885950f3e07e42ba8d5c8023049c191812d0052009c190834f016e0034005801103461a4c06c818d01da006c15b82b30f4200d43bb878b006e1264010801d0f2a1dc4228826502350046008817b031e01f401c82e30efe01b42a683df036604b4000831f064200cc1e681010992031c18a4027804e00ae0ef81270471009e01e8047007a00ac01340478a0a091404c82c8807b077c01e812701ae08e201ec1df007a08e4038807f004900f60148323025a0c5401580330036141418f832105fe3a3c0068101007a10fc04c86230b7609c41378779027a1dea01ec323063e038c116877c805700a4191812d063e00f417f814900560c5403a843f045a1e3406b82d10ede028c373811f0ef900ae01e80d3005500f60498087039900ae018800101160b44015807f039a091430f8046805300c401e802900a61d34093812f01a6017401584b3008d014e0e5806f1c3e014c02a404785a20c7418f818106d900ae037812d0002022c16880470dd2030c015812b04a5011e08b824f00ad00a600d800900520c7418f80ee80731a4c0c782e1002100ae00080d304e2030a013c031064604b4000831f01a200ac01c8047040a1b9c138802700e205f2023c323025a000418f86e9034a009c04d8071089500e61ad81cf02e900ae0688001063a0c7c144802b09ca115c0dc4029807200a417f82fd019e13da01cc029034e13da014c029031600e401e804700e610d421581210112034c0d18010811304b4000831d063e098c05f824502f901ce000850501a206e406084e509a6076a023c039007a00042828073008e0042039c03d007204ec018812d00020c74282831f0a060c1c15d81af02fa03340f58288808f091406980990556048405f4039807a01c401c81ed01a2009201cc03d0072000427280d5085606e201cc071007200f418e831f02e20462014c03d063a0c7c023807103ca079c0128029028a00e2023c0470276006c191812d064200440d180df016e0acc05c813b011d011e01e800101a6048a01ec03d008e0224137827304e200ac039800108ba026a039c08904e609c4012807300560c7418f836c8113022404cc31d063e09fc14085d304c5022619180010a0a) (q (ReplayFast.packedGroup 4 0x426f80050002001c008827b001e06f2002c00b000a005413d400589be000602180010212001a000c001000a122400340058042005419f80070026007428684dd015a13841bc4001804204dc009800d000a00640038013026e003400e833d0a320b5400d86b9012a00046ac4005800e004c00e802108de0cf400b8551053e105c20e86f10d6e1c0c33583ff0046006c2b38005001204dc003833d0086004c00e874d00b2188c02d8bc118e600a415f8085005e007a011c0050026007414182990c8a389407f8bbf02ea31c200bc013003a001c1d583af0066072c2a98623005a001e00180431aea00540038d628003000400b401f8002027200dc607047900660018030802300040084015800239aa009c0011cc1000e18f8003000301e4015804f006a0104013812d0002004c6b78cbf0076019467b8d71021e00f46b54013804e0064009801f0142031400a813500360094087806500f20f4c208820700aa089c06780e08037009c00c8065002a04d409680410046008401a802b006e091c00d8215000a041c5d44019800204b40138041006a014400c4023825a008c000812d004e010401a804d0033006468240018a2e04b4020803f003a0054013802b0072366c023803500023a8c6ce84d9041e02f4663403f8082009c015804f1ad2) (ReplayFast.packedGroup 0 0x180fb025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23875 : (runProg 6 (evenMask 217) (s23875,get4 s23875 0) p23875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h57 h67 h70 h74 h77 h85 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s23875 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1281,Z5706,Z1281,Z1281⟩,⟨Z2141,(R (R Z7076 u77 77) u116 116),Z2141,Z2141⟩,⟨Z3163,(R Z7803 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R u65 Z452 65),Z5046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1458 96),Z6114,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u77 77),Z7330,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3446⟩,⟨⟨Z735,Z5211,Z735,Z735⟩,⟨(R u96 Z1645 96),Z6374,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2508 113),Z7496,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3701⟩,⟨⟨(R Z1039 u116 116),Z5363,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1919 u69 69),(R Z6670 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2979,Z7605,Z2979,Z2979⟩,Z4276⟩⟩,⟨⟨⟨Z186,Z4969,Z186,Z186⟩,⟨(R u74 Z1341 74),Z5776,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2208,Z7105,Z2208,Z2208⟩,(R Z3236 u55 55)⟩,⟨⟨Z512,Z5070,Z512,Z512⟩,⟨(R u32 Z1521 32),Z6238,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),(R Z7385 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3515⟩,⟨⟨(R Z774 u77 77),Z5255,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7531,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3810⟩,⟨⟨(R u85 Z1128 85),Z5390,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u70 Z1966 70),(R Z6773 u116 116),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z3005,Z7625,Z3005,Z3005⟩,Z4704⟩⟩,⟨⟨⟨Z308,Z4993,Z308,Z308⟩,⟨Z1390,Z5865,Z1390,Z1390⟩,⟨Z2241,(R Z7146 u116 116),Z2241,Z2241⟩,Z3320⟩,⟨⟨(R Z560 u67 67),Z5140,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z6282,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7414 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3569⟩,⟨⟨Z920,Z5275,Z920,Z920⟩,⟨(R u51 Z1773 51),Z6534,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R Z2785 u117 117),Z7551,(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3861⟩,⟨⟨(R u85 Z1185 85),Z5511,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2017 119),Z6808,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3051 u115 115),Z7713,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4878⟩⟩,⟨⟨⟨Z359,Z5016,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5978,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),Z7310,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨Z628,Z5189,Z628,Z628⟩,⟨(R u96 Z1601 96),(R Z6323 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R (R Z7455 u77 77) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3647⟩,⟨⟨Z990,Z5332,Z990,Z990⟩,⟨Z1846,Z6596,Z1846,Z1846⟩,⟨(R u113 Z2924 113),Z7587,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3882⟩,⟨⟨(R u32 Z1219 32),Z5610,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6851,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7756 u116 116),Z3108,Z3108⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4947,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1304 u81 81),Z5738,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2170,Z7087,Z2170,Z2170⟩,⟨Z3181,Z7810,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z491 74),Z5057,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨(R u48 Z2349 48),(R Z7347 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨Z739,Z5225,Z739,Z739⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2553 113),Z7512,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5368,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1924,Z6684,Z1924,Z1924⟩,⟨Z2985,Z7610,Z2985,Z2985⟩,Z4404⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4973,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5788,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2223,(R Z7122 u116 116),Z2223,Z2223⟩,(R u119 Z3254 119)⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨(R u32 Z1531 32),Z6250,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),(R Z7400 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5261,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u2 Z1725 2),Z6496,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2648,Z7536,Z2648,Z2648⟩,Z3827⟩,⟨⟨(R u70 Z1133 70),Z5405,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1971,(R Z6780 u77 77),Z1971,Z1971⟩,⟨Z3026,Z7689,Z3026,Z3026⟩,Z4739⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4997,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1401,Z5870,Z1401,Z1401⟩,⟨(R u48 Z2249 48),(R Z7160 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3328⟩,⟨⟨Z565,Z5144,Z565,Z565⟩,⟨(R u32 Z1573 32),Z6290,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R Z7418 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5298,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6548 u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u119 Z2833 119),(R Z7556 u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3868⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5544,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2022 119),(R Z6812 u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3075,(R Z7720 u116 116),Z3075,Z3075⟩,Z4905⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5020,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1430 32),Z5996,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z7314 u116 116),Z2305,Z2305⟩,Z3424⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5194,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6330 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R Z7466 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3658⟩,⟨⟨Z1010,Z5342,Z1010,Z1010⟩,⟨Z1857,Z6618,Z1857,Z1857⟩,⟨(R u113 Z2933 113),(R Z7591 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4060⟩,⟨⟨(R u96 Z1235 96),Z5649,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,⟨(R (R Z3130 u53 53) u57 57),Z7769,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4951,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1311,Z5746,Z1311,Z1311⟩,⟨(R u74 Z2180 74),Z7092,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3206,Z7825,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z498 74),Z5061,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1499,Z6144,Z1499,Z1499⟩,⟨(R u48 Z2360 48),(R Z7356 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨Z743,Z5242,Z743,Z743⟩,⟨(R u96 Z1653 96),Z6418,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2557 113),(R Z7516 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨Z1095,Z5374,Z1095,Z1095⟩,⟨(R Z1946 u6 6),Z6739,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2990,Z7615,Z2990,Z2990⟩,Z4512⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4978,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1363,Z5816,Z1363,Z1363⟩,⟨Z2231,(R Z7131 u116 116),Z2231,Z2231⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5104,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z6260,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R Z7404 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5265,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z6504,Z1750,Z1750⟩,⟨Z2750,(R Z7540 u116 116),Z2750,Z2750⟩,Z3831⟩,⟨⟨Z1148,Z5417,Z1148,Z1148⟩,⟨(R Z2002 u55 55),(R Z6790 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3035,Z7698,Z3035,Z3035⟩,Z4773⟩⟩,⟨⟨⟨Z336,Z5002,Z336,Z336⟩,⟨Z1407,Z5926,Z1407,Z1407⟩,⟨(R u48 Z2260 48),(R Z7294 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3337⟩,⟨⟨(R u74 Z593 74),Z5156,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1577 32),(R Z6298 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R Z7434 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩,⟨⟨Z936,Z5306,Z936,Z936⟩,⟨Z1819,Z6576,Z1819,Z1819⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7578,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3872⟩,⟨⟨(R u119 Z1194 119),Z5558,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2039 48),Z6817,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3082,Z7739,Z3082,Z3082⟩,Z4913⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5030,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1444 96),(R Z6008 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z7321,Z2314,Z2314⟩,Z3432⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z5198,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨Z1624,(R Z6342 u77 77),Z1624,Z1624⟩,⟨(R u112 Z2479 112),(R (R Z7477 u77 77) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3666⟩,⟨⟨Z1018,Z5347,Z1018,Z1018⟩,⟨(R Z1869 u116 116),Z6636,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2946,Z7596,Z2946,Z2946⟩,Z4104⟩,⟨⟨(R u96 Z1242 96),Z5665,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6872 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R Z7776 u116 116),Z3141,Z3141⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨Z160,Z4960,Z160,Z160⟩,⟨(R Z1330 u10 10),Z5751,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2202,Z7099,Z2202,Z2202⟩,Z3211⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5066,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u85 Z1510 85),Z6160,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2364 48),(R Z7371 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495⟩,⟨⟨Z770,Z5251,Z770,Z770⟩,⟨(R u96 Z1657 96),(R Z6428 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7521,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3761⟩,⟨⟨(R u85 Z1122 85),Z5379,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1955,Z6766,Z1955,Z1955⟩,⟨Z2996,(R Z7620 u116 116),Z2996,Z2996⟩,Z4632⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4985,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1376,Z5852,Z1376,Z1376⟩,⟨Z2236,(R Z7139 u116 116),Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z544,Z5127,Z544,Z544⟩,⟨(R u96 Z1549 96),(R Z6270 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R Z7409 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3560⟩,⟨⟨Z894,Z5269,Z894,Z894⟩,⟨(R Z1762 u66 66),Z6516,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2777,Z7545,Z2777,Z2777⟩,Z3854⟩,⟨⟨(R u85 Z1177 85),Z5502,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2010,Z6799,Z2010,Z2010⟩,⟨(R Z3046 u115 115),(R Z7706 u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4836⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5012,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1411,Z5958,Z1411,Z1411⟩,⟨(R u112 Z2274 112),(R Z7302 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3385⟩,⟨⟨(R u74 Z606 74),Z5183,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1581 32),(R Z6312 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R (R Z7447 u77 77) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3632⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5319,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1828,Z6582,Z1828,Z1828⟩,⟨(R Z2865 u55 55),(R Z7582 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3878⟩,⟨⟨(R u32 Z1212 32),Z5588,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R Z6833 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,(R Z7748 u116 116),Z3101,Z3101⟩,Z4923⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5035,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1451 96),Z6024,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,Z7325,Z2338,Z2338⟩,Z3437⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5202,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1635 32),Z6350,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2483 112),Z7492,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3677⟩,⟨⟨Z1029,Z5357,Z1029,Z1029⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6662 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7600,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4192⟩,⟨⟨Z1255,Z5686,Z1255,Z1255⟩,⟨Z2133,Z7063,Z2133,Z2133⟩,⟨(R Z3155 u117 117),(R Z7785 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z4944,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨Z1287,Z5707,Z1287,Z1287⟩,⟨Z2144,Z7082,Z2144,Z2144⟩,⟨Z3165,(R Z7805 u116 116),Z3165,Z3165⟩⟩,⟨⟨(R u74 Z486 74),Z5053,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1466,Z6120,Z1466,Z1466⟩,⟨(R Z2346 u77 77),Z7331,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3447⟩,⟨⟨Z736,Z5212,Z736,Z736⟩,⟨(R u96 Z1646 96),(R Z6378 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2509 113),Z7498,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3703⟩,⟨⟨(R Z1040 u116 116),Z5365,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6672 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2982,(R Z7606 u116 116),Z2982,Z2982⟩,Z4296⟩⟩,⟨⟨⟨Z187,Z4970,Z187,Z187⟩,⟨Z1342,Z5778,Z1342,Z1342⟩,⟨Z2209,Z7119,Z2209,Z2209⟩,(R u119 Z3248 119)⟩,⟨⟨Z518,Z5071,Z518,Z518⟩,⟨(R u32 Z1522 32),Z6240,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z7386 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3527⟩,⟨⟨Z775,Z5256,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6446,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u51 Z2633 51),Z7532,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3814⟩,⟨⟨(R u85 (R u70 Z1129 70) 85),Z5394,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u70 Z1968 70),Z6776,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z3006,Z7626,Z3006,Z3006⟩,Z4708⟩⟩,⟨⟨⟨Z309,Z4994,Z309,Z309⟩,⟨Z1395,Z5866,Z1395,Z1395⟩,⟨Z2242,Z7147,Z2242,Z2242⟩,Z3322⟩,⟨⟨(R Z562 u67 67),Z5141,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z6284,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z7415 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3578⟩,⟨⟨Z922,Z5284,Z922,Z922⟩,⟨(R u51 Z1782 51),Z6536,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u119 Z2821 119),(R Z7552 u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3863⟩,⟨⟨(R u85 Z1186 85),Z5537,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2019 119),Z6809,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3054,Z7716,Z3054,Z3054⟩,Z4900⟩⟩,⟨⟨⟨Z360,Z5017,Z360,Z360⟩,⟨(R u32 Z1420 32),Z5986,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),Z7311,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨Z634,Z5191,Z634,Z634⟩,⟨(R u96 Z1602 96),(R Z6324 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R Z7459 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3651⟩,⟨⟨Z992,Z5334,Z992,Z992⟩,⟨Z1848,Z6598,Z1848,Z1848⟩,⟨(R u113 Z2927 113),Z7588,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3885⟩,⟨⟨(R u32 Z1221 32),Z5611,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R Z6857 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,(R Z7757 u116 116),Z3109,Z3109⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨Z141,Z4948,Z141,Z141⟩,⟨(R Z1305 u81 81),Z5743,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u74 Z2171 74),Z7088,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3184,(R Z7818 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z492 74),Z5058,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1485,Z6134,Z1485,Z1485⟩,⟨(R u48 Z2351 48),Z7351,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨Z740,Z5230,Z740,Z740⟩,⟨(R u96 Z1650 96),Z6406,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2554 113),Z7513,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5371,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1925,Z6686,Z1925,Z1925⟩,⟨Z2987,Z7611,Z2987,Z2987⟩,Z4452⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4974,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5801,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2225,Z7125,Z2225,Z2225⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5080,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z6254,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R Z7401 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5262,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u2 Z1727 2),Z6498,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2734,Z7537,Z2734,Z2734⟩,Z3828⟩,⟨⟨(R u70 Z1138 70),Z5410,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1977,(R Z6785 u77 77),Z1977,Z1977⟩,⟨Z3029,Z7690,Z3029,Z3029⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4999,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1402,Z5871,Z1402,Z1402⟩,⟨(R u48 Z2254 48),(R Z7161 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331⟩,⟨⟨(R Z588 u10 10),Z5145,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1574 32),(R Z6294 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R Z7420 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5303,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6552,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7558,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3869⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5545,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2023 119),Z6813,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3077,(R Z7721 u116 116),Z3077,Z3077⟩,Z4907⟩⟩,⟨⟨⟨Z378,Z5021,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5998,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,Z7315,Z2311,Z2311⟩,Z3425⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5195,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6332 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R (R Z7468 u77 77) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3661⟩,⟨⟨Z1015,Z5344,Z1015,Z1015⟩,⟨Z1859,Z6624,Z1859,Z1859⟩,⟨(R u113 Z2934 113),Z7592,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4068⟩,⟨⟨(R u96 Z1236 96),Z5652,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6867,Z2084,Z2084⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7770 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4952,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1314,Z5748,Z1314,Z1314⟩,⟨(R u74 Z2182 74),Z7096,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3207,(R Z7834 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z501 74),Z5062,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1501 85),(R Z6146 u116 116),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2361 48),(R Z7364 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467⟩,⟨⟨Z749,Z5247,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6420,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2558 113),Z7517,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R (R Z1116 u6 6) u21 21),Z5375,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨(R Z1950 u6 6),(R Z6742 u116 116),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2993,Z7616,Z2993,Z2993⟩,Z4536⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4979,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1372,Z5834,Z1372,Z1372⟩,⟨Z2232,Z7132,Z2232,Z2232⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z539,Z5116,Z539,Z539⟩,⟨(R u96 Z1546 96),Z6262,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R (R Z7405 u77 77) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5266,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,Z6506,Z1755,Z1755⟩,⟨Z2754,Z7541,Z2754,Z2754⟩,Z3832⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5453,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2004,Z6793,Z2004,Z2004⟩,⟨Z3037,(R Z7699 u116 116),Z3037,Z3037⟩,Z4779⟩⟩,⟨⟨⟨Z346,Z5004,Z346,Z346⟩,⟨Z1408,(R Z5930 u116 116),Z1408,Z1408⟩,⟨(R u48 Z2261 48),(R Z7299 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨Z599,Z5164,Z599,Z599⟩,⟨(R u32 Z1578 32),(R Z6300 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),(R (R Z7438 u77 77) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩,⟨⟨(R u51 Z954 51),Z5309,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1820,(R Z6578 u116 116),Z1820,Z1820⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7579,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3873⟩,⟨⟨(R u32 Z1203 32),Z5561,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6829,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3088,Z7741,Z3088,Z3088⟩,Z4916⟩⟩,⟨⟨⟨(R u70 Z392 70),Z5031,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1445 96),Z6012,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z7322,Z2315,Z2315⟩,Z3433⟩,⟨⟨(R Z694 u10 10),Z5199,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),(R Z6344 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),(R (R Z7478 u77 77) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3668⟩,⟨⟨Z1021,Z5353,Z1021,Z1021⟩,⟨(R Z1870 u116 116),Z6646,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2958,Z7597,Z2958,Z2958⟩,Z4124⟩,⟨⟨(R u96 Z1244 96),Z5669,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6873 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3144,Z7781,Z3144,Z3144⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨Z161,Z4966,Z161,Z161⟩,⟨(R Z1333 u10 10),Z5752,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2203,Z7100,Z2203,Z2203⟩,(R Z3233 u55 55)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5067,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1515 u77 77),Z6164,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2375 112),Z7372,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3496⟩,⟨⟨(R Z771 u77 77),Z5252,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1658 96),Z6432,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7524,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3762⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),Z5380,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u70 Z1957 70),Z6769,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2997,(R Z7621 u116 116),Z2997,Z2997⟩,Z4676⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4989,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1379,Z5859,Z1379,Z1379⟩,⟨Z2237,Z7140,Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z551,Z5133,Z551,Z551⟩,⟨(R u96 Z1556 96),(R Z6272 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z7410 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3561⟩,⟨⟨(R u2 Z895 2),Z5270,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R Z1763 u66 66),Z6524,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2781 u117 117),(R Z7546 u116 116),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3858⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5505,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2014,(R Z6800 u116 116),Z2014,Z2014⟩,⟨(R Z3047 u115 115),Z7709,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4848⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5013,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1412,Z5966,Z1412,Z1412⟩,⟨(R u112 Z2275 112),(R Z7304 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3388⟩,⟨⟨Z616,Z5184,Z616,Z616⟩,⟨(R u32 Z1582 32),(R Z6314 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2463 48),(R Z7451 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3635⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5327,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1834,Z6584,Z1834,Z1834⟩,⟨Z2866,Z7583,Z2866,Z2866⟩,Z3879⟩,⟨⟨(R u32 Z1215 32),Z5597,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6836,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3103 u116 116),Z7752,(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4924⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5036,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1452 96),Z6106,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2342,(R Z7326 u116 116),Z2342,Z2342⟩,Z3439⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5203,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1642 32),Z6358,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),Z7493,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3680⟩,⟨⟨Z1036,Z5358,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6664 u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7602,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4204⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5692,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2134,(R Z7069 u77 77),Z2134,Z2134⟩,⟨(R Z3156 u117 117),(R Z7786 u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4945,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1292,Z5711,Z1292,Z1292⟩,⟨(R Z2158 u10 10),Z7084,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3167,(R Z7806 u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u74 Z488 74),Z5055,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1472,Z6126,Z1472,Z1472⟩,⟨(R Z2347 u77 77),Z7344,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3449⟩,⟨⟨Z737,Z5217,Z737,Z737⟩,⟨(R u96 Z1647 96),(R Z6380 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2518 113),Z7499,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3704⟩,⟨⟨(R Z1041 u116 116),Z5366,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6678,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2983,Z7607,Z2983,Z2983⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4971,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1343 74),Z5785,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2212,Z7120,Z2212,Z2212⟩,(R u119 Z3251 119)⟩,⟨⟨Z519,Z5072,Z519,Z519⟩,⟨(R u32 Z1523 32),Z6242,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),Z7391,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3528⟩,⟨⟨Z777,Z5257,Z777,Z777⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,⟨Z2645,(R Z7533 u116 116),Z2645,Z2645⟩,Z3817⟩,⟨⟨(R u85 Z1130 85),Z5397,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u70 Z1969 70),Z6778,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z3009,Z7630,Z3009,Z3009⟩,Z4720⟩⟩,⟨⟨⟨Z310,Z4995,Z310,Z310⟩,⟨Z1396,Z5867,Z1396,Z1396⟩,⟨(R u48 Z2243 48),(R Z7152 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3324⟩,⟨⟨(R Z563 u67 67),Z5142,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z6286,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R Z7416 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3579⟩,⟨⟨Z924,Z5287,Z924,Z924⟩,⟨(R (R Z1787 u3 3) u33 33),Z6542,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 Z2822 119),(R Z7554 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3864⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5542,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2020 119),Z6810,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3055,Z7717,Z3055,Z3055⟩,Z4903⟩⟩,⟨⟨⟨Z372,Z5018,Z372,Z372⟩,⟨(R u32 Z1425 32),Z5990,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),Z7312,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5192,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7460 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3654⟩,⟨⟨Z999,Z5337,Z999,Z999⟩,⟨Z1851,(R Z6606 u116 116),Z1851,Z1851⟩,⟨(R u113 Z2928 113),Z7589,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3886⟩,⟨⟨(R u96 Z1229 96),Z5624,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6858,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3115,(R Z7758 u116 116),Z3115,Z3115⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4949,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R Z1306 u81 81),Z5744,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u74 Z2172 74),(R Z7089 u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3190,(R Z7820 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z495 74),Z5059,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1489,Z6138,Z1489,Z1489⟩,⟨(R u48 Z2352 48),Z7353,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z741,Z5236,Z741,Z741⟩,⟨(R u96 Z1651 96),Z6414,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2555 113),Z7514,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5372,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1929,Z6688,Z1929,Z1929⟩,⟨Z2988,(R Z7612 u116 116),Z2988,Z2988⟩,Z4492⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4976,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1355,Z5813,Z1355,Z1355⟩,⟨Z2229,Z7128,Z2229,Z2229⟩,Z3260⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5087,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z6256,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2401,(R Z7402 u77 77),Z2401,Z2401⟩,Z3536⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6500,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2748,Z7538,Z2748,Z2748⟩,Z3829⟩,⟨⟨(R u70 Z1140 70),Z5411,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1981,(R (R Z6787 u77 77) u116 116),Z1981,Z1981⟩,⟨Z3031,(R Z7691 u116 116),Z3031,Z3031⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5000,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨(R u48 Z2255 48),(R Z7162 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3333⟩,⟨⟨Z590,Z5146,Z590,Z590⟩,⟨(R u32 Z1575 32),(R Z6295 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R Z7421 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5304,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6564,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7560,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3870⟩,⟨⟨(R u119 Z1192 119),Z5546,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2025,Z6815,Z2025,Z2025⟩,⟨Z3078,Z7734,Z3078,Z3078⟩,Z4910⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5028,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1432 32),Z6002,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,Z7317,Z2312,Z2312⟩,Z3427⟩,⟨⟨Z671,Z5196,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6338 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R (R Z7474 u77 77) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3663⟩,⟨⟨Z1016,Z5345,Z1016,Z1016⟩,⟨(R Z1865 u116 116),(R Z6630 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2936 113),Z7594,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4084⟩,⟨⟨(R u96 Z1238 96),Z5653,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6869 u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3134,Z7771,Z3134,Z3134⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨Z158,Z4956,Z158,Z158⟩,⟨Z1316,Z5749,Z1316,Z1316⟩,⟨Z2183,Z7097,Z2183,Z2183⟩,⟨Z3208,(R Z7835 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u74 Z504 74),Z5063,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1503 85),(R Z6148 u116 116),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2362 48),Z7365,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3488⟩,⟨⟨Z767,Z5248,Z767,Z767⟩,⟨(R u96 Z1655 96),Z6422,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2574 u116 116),Z7519,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3759⟩,⟨⟨(R (R Z1120 u6 6) u21 21),Z5376,(R (R Z1120 u6 6) u21 21),(R (R Z1120 u6 6) u21 21)⟩,⟨Z1951,(R Z6764 u77 77),Z1951,Z1951⟩,⟨Z2994,Z7617,Z2994,Z2994⟩,Z4572⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z4981,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1374,Z5837,Z1374,Z1374⟩,⟨Z2234,Z7134,Z2234,Z2234⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z541,Z5122,Z541,Z541⟩,⟨(R u96 Z1547 96),Z6264,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R Z7406 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3557⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5267,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1760 u66 66),(R Z6512 u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7543,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3847⟩,⟨⟨(R Z1173 u55 55),Z5463,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2006 119),Z6795,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3038,Z7703,Z3038,Z3038⟩,Z4787⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5006,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1409,Z5934,Z1409,Z1409⟩,⟨(R u112 Z2269 112),(R Z7300 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨Z600,Z5173,Z600,Z600⟩,⟨(R u32 Z1579 32),(R Z6306 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R Z7441 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5312,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1821,(R Z6579 u116 116),Z1821,Z1821⟩,⟨Z2852,Z7580,Z2852,Z2852⟩,Z3874⟩,⟨⟨(R u32 Z1209 32),Z5583,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6830,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3094,(R Z7742 u116 116),Z3094,Z3094⟩,Z4921⟩⟩,⟨⟨⟨Z404,Z5033,Z404,Z404⟩,⟨(R u96 Z1446 96),Z6018,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,Z7323,Z2329,Z2329⟩,Z3434⟩,⟨⟨(R Z695 u6 6),Z5200,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1629 32),(R Z6346 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z7490,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩,⟨⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z1871,Z6648,Z1871,Z1871⟩,⟨Z2959,Z7598,Z2959,Z2959⟩,Z4148⟩,⟨⟨(R u96 Z1245 96),Z5671,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2130,Z6875,Z2130,Z2130⟩,⟨(R Z3152 u117 117),(R Z7782 u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4937⟩⟩⟩,⟨⟨⟨⟨Z184,Z4967,Z184,Z184⟩,⟨(R u74 Z1336 74),Z5760,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2204,(R Z7101 u116 116),Z2204,Z2204⟩,Z3234⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5068,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1519,(R Z6234 u77 77),Z1519,Z1519⟩,⟨(R u112 Z2376 112),(R Z7377 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500⟩,⟨⟨(R Z772 u77 77),Z5253,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7525 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3763⟩,⟨⟨(R u85 Z1126 85),Z5381,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u70 Z1959 70),Z6770,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2998,(R Z7622 u116 116),Z2998,Z2998⟩,Z4692⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4991,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1380,Z5862,Z1380,Z1380⟩,⟨Z2238,Z7142,Z2238,Z2238⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z554,Z5137,Z554,Z554⟩,⟨(R u96 Z1557 96),Z6274,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R Z7412 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3564⟩,⟨⟨(R u2 Z897 2),Z5271,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1765,Z6526,Z1765,Z1765⟩,⟨(R Z2782 u117 117),Z7547,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3859⟩,⟨⟨(R u119 Z1181 119),Z5507,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2015 119),Z6803,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3049 u115 115),Z7711,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5014,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1413,Z5968,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z7307,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3390⟩,⟨⟨Z621,Z5185,Z621,Z621⟩,⟨(R u96 Z1599 96),(R Z6318 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2465 48),(R Z7453 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3644⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5328,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1843,Z6590,Z1843,Z1843⟩,⟨(R Z2892 u116 116),Z7585,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3880⟩,⟨⟨(R u32 Z1216 32),Z5603,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z6837,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3104 u116 116),Z7753,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4925⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1456 96),Z6108,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2343 u77 77),Z7327,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3443⟩,⟨⟨(R u74 Z716 74),Z5205,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1643 96),Z6362,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7494,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3697⟩,⟨⟨(R Z1037 u116 116),Z5360,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6666 u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2976,Z7603,Z2976,Z2976⟩,Z4232⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5693,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R Z7071 u77 77),Z2135,Z2135⟩,⟨(R Z3157 u117 117),Z7789,(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4946,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1302 u81 81),Z5733,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2162 u10 10),Z7086,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3175,Z7809,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z489 74),Z5056,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1476,Z6130,Z1476,Z1476⟩,⟨Z2348,Z7346,Z2348,Z2348⟩,Z3451⟩,⟨⟨Z738,Z5221,Z738,Z738⟩,⟨(R u96 Z1648 96),Z6382,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7500,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3706⟩,⟨⟨(R u85 Z1070 85),Z5367,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6680,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2984,Z7609,Z2984,Z2984⟩,Z4384⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4972,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5787,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2214,Z7121,Z2214,Z2214⟩,(R u119 Z3252 119)⟩,⟨⟨Z522,Z5074,Z522,Z522⟩,⟨(R u32 Z1530 32),Z6244,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2387 112),(R Z7398 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3530⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5260,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z6494,Z1723,Z1723⟩,⟨Z2646,Z7534,Z2646,Z2646⟩,Z3823⟩,⟨⟨(R u85 (R u70 Z1131 70) 85),Z5403,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u70 Z1970 70),(R Z6779 u77 77),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z3018,Z7631,Z3018,Z3018⟩,Z4732⟩⟩,⟨⟨⟨Z320,Z4996,Z320,Z320⟩,⟨Z1400,Z5868,Z1400,Z1400⟩,⟨(R u48 Z2248 48),(R Z7158 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3326⟩,⟨⟨(R Z564 u67 67),Z5143,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1572,Z6288,Z1572,Z1572⟩,⟨(R u112 Z2431 112),(R (R Z7417 u77 77) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨Z927,Z5293,Z927,Z927⟩,⟨Z1796,(R Z6546 u116 116),Z1796,Z1796⟩,⟨(R u119 Z2823 119),(R Z7555 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3866⟩,⟨⟨(R u85 Z1188 85),Z5543,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2021,Z6811,Z2021,Z2021⟩,⟨Z3056,(R Z7718 u116 116),Z3056,Z3056⟩,Z4904⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5019,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1426 32),Z5992,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z7313,Z2295,Z2295⟩,Z3399⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5193,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z6328 u77 77) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),(R (R Z7462 u77 77) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3656⟩,⟨⟨Z1005,Z5340,Z1005,Z1005⟩,⟨Z1853,(R Z6608 u116 116),Z1853,Z1853⟩,⟨(R u113 Z2930 113),Z7590,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4056⟩,⟨⟨(R u96 Z1232 96),Z5645,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R Z6863 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3121,Z7766,Z3121,Z3121⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4950,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,⟨(R u74 Z2177 74),Z7090,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3192,(R Z7821 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z497 74),Z5060,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1497 85),Z6142,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2359 48),Z7355,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3456⟩,⟨⟨Z742,Z5237,Z742,Z742⟩,⟨(R u96 Z1652 96),Z6416,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2556 113),Z7515,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3724⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5373,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,Z6735,Z1930,Z1930⟩,⟨Z2989,Z7613,Z2989,Z2989⟩,Z4496⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4977,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1360,Z5815,Z1360,Z1360⟩,⟨Z2230,Z7130,Z2230,Z2230⟩,Z3264⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5101,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6258,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),(R Z7403 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3542⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5264,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6502,Z1749,Z1749⟩,⟨Z2749,Z7539,Z2749,Z2749⟩,Z3830⟩,⟨⟨(R u70 Z1141 70),Z5414,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1990,(R Z6788 u77 77),Z1990,Z1990⟩,⟨Z3032,Z7695,Z3032,Z3032⟩,Z4763⟩⟩,⟨⟨⟨Z334,Z5001,Z334,Z334⟩,⟨Z1406,Z5883,Z1406,Z1406⟩,⟨(R u48 Z2259 48),(R Z7293 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨(R Z591 u10 10),Z5147,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1576 32),(R Z6296 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R Z7422 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5305,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1818,Z6574,Z1818,Z1818⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7564,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3871⟩,⟨⟨(R u119 Z1193 119),Z5548,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z6816,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3081,(R Z7735 u116 116),Z3081,Z3081⟩,Z4911⟩⟩,⟨⟨⟨(R u70 Z380 70),Z5029,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1440 96),Z6004,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,Z7319,Z2313,Z2313⟩,Z3430⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z5197,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1608 96),(R Z6340 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R (R Z7476 u77 77) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3665⟩,⟨⟨Z1017,Z5346,Z1017,Z1017⟩,⟨Z1866,(R Z6632 u116 116),Z1866,Z1866⟩,⟨(R u113 Z2937 113),Z7595,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4100⟩,⟨⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6871 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3138,Z7775,Z3138,Z3138⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨Z159,Z4958,Z159,Z159⟩,⟨(R Z1328 u10 10),Z5750,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2189,Z7098,Z2189,Z2189⟩,⟨Z3210,(R Z7840 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5065,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u85 Z1507 85),Z6158,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2363 48),Z7368,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3493⟩,⟨⟨Z768,Z5249,Z768,Z768⟩,⟨(R u96 Z1656 96),Z6424,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7520,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3760⟩,⟨⟨(R Z1121 u6 6),Z5377,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1954 70),Z6765,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2995,(R Z7618 u116 116),Z2995,Z2995⟩,Z4620⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4983,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1375,Z5849,Z1375,Z1375⟩,⟨Z2235,Z7136,Z2235,Z2235⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z542,Z5125,Z542,Z542⟩,⟨(R u96 Z1548 96),Z6266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R Z7408 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3559⟩,⟨⟨Z883,Z5268,Z883,Z883⟩,⟨(R Z1761 u66 66),Z6514,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2775,Z7544,Z2775,Z2775⟩,Z3848⟩,⟨⟨(R u85 Z1175 85),Z5480,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2009 119),Z6798,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3041,Z7705,Z3041,Z3041⟩,Z4821⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5007,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1410,Z5942,Z1410,Z1410⟩,⟨(R u112 Z2273 112),(R (R Z7301 u77 77) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3384⟩,⟨⟨(R u74 Z605 74),Z5178,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1580 32),(R Z6310 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z7445 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨Z967,Z5317,Z967,Z967⟩,⟨Z1822,(R Z6580 u116 116),Z1822,Z1822⟩,⟨(R Z2864 u55 55),Z7581,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3875⟩,⟨⟨(R u32 Z1210 32),Z5586,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6832,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3099 u116 116),Z7747,(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4922⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5034,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1450 96),Z6020,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z7324,Z2335,Z2335⟩,Z3436⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5201,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1631 32),(R Z6348 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2482 112),Z7491,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨Z1027,Z5356,Z1027,Z1027⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6656 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2962,(R Z7599 u116 116),Z2962,Z2962⟩,Z4172⟩,⟨⟨Z1254,Z5679,Z1254,Z1254⟩,⟨Z2131,(R Z7062 u116 116),Z2131,Z2131⟩,⟨(R Z3153 u117 117),(R Z7784 u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨Z185,Z4968,Z185,Z185⟩,⟨(R u74 Z1339 74),Z5771,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2205,Z7102,Z2205,Z2205⟩,(R Z3235 u55 55)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5069,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1520 32),(R Z6236 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),(R Z7383 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨(R Z773 u77 77),Z5254,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7529,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3764⟩,⟨⟨(R u85 (R u70 Z1127 70) 85),Z5389,(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R u70 Z1960 70),Z6772,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2999,Z7624,Z2999,Z2999⟩,Z4700⟩⟩,⟨⟨⟨Z300,Z4992,Z300,Z300⟩,⟨Z1385,Z5864,Z1385,Z1385⟩,⟨Z2239,Z7143,Z2239,Z2239⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z559 u67 67),Z5138,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z6276,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z7413 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3566⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5274,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z6528,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R Z2784 u117 117),Z7550,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3860⟩,⟨⟨(R u119 Z1184 119),Z5508,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2016,Z6807,Z2016,Z2016⟩,⟨(R Z3050 u115 115),(R Z7712 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4875⟩⟩,⟨⟨⟨Z353,Z5015,Z353,Z353⟩,⟨(R u32 Z1414 32),(R Z5970 u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),Z7309,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3393⟩,⟨⟨Z622,Z5186,Z622,Z622⟩,⟨(R u96 Z1600 96),(R Z6322 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2466 48),(R Z7454 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3645⟩,⟨⟨Z989,Z5330,Z989,Z989⟩,⟨Z1845,Z6594,Z1845,Z1845⟩,⟨(R u113 Z2921 113),Z7586,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩,⟨⟨(R u32 Z1218 32),Z5606,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6850 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,(R Z7754 u116 116),Z3105,Z3105⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5044,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),(R Z6110 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u77 77),Z7329,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3445⟩,⟨⟨Z724,Z5210,Z724,Z724⟩,⟨(R u96 Z1644 96),Z6370,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R Z7495 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3699⟩,⟨⟨(R Z1038 u116 116),Z5362,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1899,(R Z6668 u116 116),Z1899,Z1899⟩,⟨Z2978,Z7604,Z2978,Z2978⟩,Z4236⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5704,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z7072 u77 77),Z2136,Z2136⟩,⟨Z3158,(R Z7797 u116 116),Z3158,Z3158⟩,Z4942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23875 ok23875)
