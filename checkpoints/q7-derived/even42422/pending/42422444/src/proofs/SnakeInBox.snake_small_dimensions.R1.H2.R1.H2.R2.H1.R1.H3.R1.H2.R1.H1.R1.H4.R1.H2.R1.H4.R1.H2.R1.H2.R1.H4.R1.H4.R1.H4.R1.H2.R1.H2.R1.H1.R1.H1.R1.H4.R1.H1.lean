import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s24190 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9002893888271801679880) (lf 1106053) (lf 1106053)) (node (lf 11879702697) (lf 16509747220) (lf 11879702697) (lf 11879702697)) (lf 119311441748167) (lf 1153061709118619870)) (node (node (lf 1171471) (lf 7748371178268217606156) (lf 1171471) (lf 1171471)) (node (lf 12685107357) (lf 16375513110) (lf 12685107357) (lf 12685107357)) (lf 17114587295) (lf 3473729)) (node (node (lf 119859250970762) (lf 9224479999337111142412) (lf 119859250970762) (lf 119859250970762)) (node (lf 57730333745223) (lf 127554489745446) (lf 57730333745223) (lf 57730333745223)) (lf 8255266859) (lf 3187075)) (node (node (lf 101716168319113) (lf 134149948997646) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 137452107808836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135043461982617780) (lf 7305541231908302716936))) (node (node (node (lf 11208351879) (lf 9224416946743304585224) (lf 11208351879) (lf 11208351879)) (node (lf 12416622757) (lf 891803990382395414) (lf 12416622757) (lf 12416622757)) (lf 14564384969) (lf 3449251)) (node (node (lf 7600842271574581174410) (lf 7231889365801174908940) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 17114325175) (lf 7453250307880231714852) (lf 17114325175) (lf 17114325175)) (lf 1925351) (lf 3244363)) (node (node (lf 1319069) (lf 9529638926) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 9224254835848416624682) (lf 119310502109321) (lf 119310502109321)) (lf 13429734148749316948012) (lf 7822122127965194256400)) (node (node (lf 1053944579064430763) (lf 11006148628) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 999913480378728590) (lf 137452242026566) (lf 999913480378728590) (lf 999913480378728590)) (lf 1117028512710705334) (lf 9224011622776840503304))) (node (node (node (lf 7379454313395251101828) (lf 9002650696090946486284) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 94300641405253634983526424) (lf 909834881834975254) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14967070931) (lf 3522833)) (node (node (lf 114910844559497) (lf 7748524300655548481548) (lf 114910844559497) (lf 114910844559497)) (node (lf 1728707) (lf 115459727441956) (lf 1728707) (lf 1728707)) (lf 7986815079) (lf 3228003)) (node (node (lf 1026919682631049348) (lf 9224137726864941989902) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129206509478091) (lf 9003056036550084984874) (lf 129206509478091) (lf 129206509478091)) (lf 62129722695761) (lf 9150485864056349065240)) (node (node (lf 130303739125901) (lf 1098971775351734292) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855378520966094717072) (lf 9076897073632771997770) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056315) (lf 909801896485765128))) (node (node (node (lf 1207006484530069517) (lf 765688905285681164) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16845873339) (lf 13556596758) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3522857)) (node (node (lf 47832447000599) (lf 9002956940865608237068) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468229559387750471) (lf 9076563787469136674854) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 66527500509225) (lf 3408241)) (node (node (lf 57727112241189) (lf 9076707889463073259534) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 111063828348996) (lf 114912724082885) (lf 114912724082885)) (lf 66528306159669) (lf 630578723279699976)) (node (node (lf 97318524510375) (lf 1062960569982205972) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704738771155) (lf 9224471044914414518380) (lf 134704738771155) (lf 134704738771155)) (lf 1135045110511911098) (lf 91268592222216)))) (node (node (node (node (lf 1597575) (lf 8560199052099731406856) (lf 1597575) (lf 1597575)) (node (lf 11879686289) (lf 1126035154961088532) (lf 11879686289) (lf 11879686289)) (lf 135804653068499) (lf 1056895)) (node (node (lf 43433863667727) (lf 9076536751577721241612) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 1126034055449444374) (lf 16980091061) (lf 16980091061)) (lf 1827025) (lf 3227973)) (node (node (lf 10478164998020239958028) (lf 891790796242714638) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455614661) (lf 135251071254566) (lf 114912455614661) (lf 114912455614661)) (lf 15906726059) (lf 3375485)) (node (node (lf 6789194545579406164104) (lf 9224470993237368012814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534087) (lf 8560199086184591867974) (lf 52232104534087) (lf 52232104534087)) (lf 66528440377431) (lf 76974940848136))) (node (node (node (lf 1122313) (lf 137448081276936) (lf 1122313) (lf 1122313)) (node (lf 16443154597) (lf 1098969576328445974) (lf 16443154597) (lf 16443154597)) (lf 16711885013) (lf 3178761)) (node (node (lf 9346855575561) (lf 8707628891700623392780) (lf 9346855575561) (lf 9346855575561)) (node (lf 9371806279240076607646) (lf 9224137738959569895460) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15906709733) (lf 3490125)) (node (node (lf 1315079681447624741) (lf 7231862345302922264590) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769540) (lf 108863060230186) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127639757) (lf 7527046280379342618640)) (node (node (lf 1417261) (lf 882796790993436692) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 9224317903835385970762) (lf 5436465229) (lf 5436465229)) (lf 66528306077785) (lf 765686706262409224))) (node (node (node (lf 9597722763) (lf 747674506507747340) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 1098986069003108374) (lf 16711622839) (lf 16711622839)) (lf 16846119115) (lf 3522845)) (node (node (lf 679957) (lf 9002902897670079692812) (lf 679957) (lf 679957)) (node (lf 178126521434181) (lf 129753378816036) (lf 178126521434181) (lf 178126521434181)) (lf 7986798631) (lf 3178857)) (node (node (lf 1324114369164148775) (lf 8560172033800502018062) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8634004080183119200394) (lf 134151828045866) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057856689) (lf 7822203200455068467230)) (node (node (lf 103915460010125) (lf 909834881834975252) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380739748034) (lf 9003056058540317540434) (lf 981902380739748034) (lf 981902380739748034)) (lf 68727732068411) (lf 9126985736))) (node (node (node (lf 112709673787525) (lf 945832893064855564) (lf 112709673787525) (lf 112709673787525)) (node (lf 1532075) (lf 14093533206) (lf 1532075) (lf 1532075)) (lf 16980353181) (lf 3309867)) (node (node (lf 101165808427144) (lf 127552744914956) (lf 101165808427144) (lf 101165808427144)) (node (lf 127008023060679) (lf 8707745999584586399782) (lf 127008023060679) (lf 127008023060679)) (lf 132506789159081) (lf 3506545)) (node (node (lf 89464347790445215167578120) (lf 115458251046926) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 112713566560397) (lf 8560235113882099269700) (lf 112713566560397) (lf 112713566560397)) (lf 68727329169461) (lf 882783596853862414)) (node (node (lf 105015105904783) (lf 1062964968028782612) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704738771141) (lf 137455463252086) (lf 134704738771141) (lf 134704738771141)) (lf 68727329366077) (lf 7305676339897124077576)))) (node (node (node (node (lf 13221568645) (lf 9076707886164538376200) (lf 13221568645) (lf 13221568645)) (node (lf 16174686353) (lf 909817289648668694) (lf 16174686353) (lf 16174686353)) (lf 1108004270019068102) (lf 2105599)) (node (node (lf 113809185431687) (lf 7453232280287582666764) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228341807) (lf 7453232293481722200100) (lf 4228341807) (lf 4228341807)) (lf 9445732885817342951584) (lf 3162439)) (node (node (lf 990895282853224588) (lf 1098956382188765198) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128107132035271) (lf 9224480013630762303526) (lf 128107132035271) (lf 128107132035271)) (lf 1126029664986939562) (lf 3359103)) (node (node (lf 8560118009301034107016) (lf 180244) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858267791) (lf 8707908146763358076998) (lf 114912858267791) (lf 114912858267791)) (lf 136905775440087) (lf 639585915219591176))) (node (node (node (lf 40134926082057) (lf 639588114242846732) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633159703) (lf 909820588183601174) (lf 65424633159703) (lf 65424633159703)) (lf 1794139) (lf 3178765)) (node (node (lf 79724190736521) (lf 7453367388276404027404) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564849) (lf 8707755005684329529380) (lf 1564849) (lf 1564849)) (lf 16443613413) (lf 3211609)) (node (node (lf 99517413531813) (lf 8560036925811680657422) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 8560199070791429079082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057627309) (lf 7822347307946563190800)) (node (node (lf 59926403964941) (lf 11140382740) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 9224416983027188301898) (lf 16174948559) (lf 16174948559)) (lf 136905775456473) (lf 1044909887320129544))) (node (node (node (lf 1171595) (lf 1044912086343385100) (lf 1171595) (lf 1171595)) (node (lf 12416524441) (lf 1062958370958917654) (lf 12416524441) (lf 12416524441)) (lf 6241820701) (lf 3227941)) (node (node (lf 3557007381) (lf 8707773006888699510796) (lf 3557007381) (lf 3557007381)) (node (lf 7822338331541218279556) (lf 9224471005331995918372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257831) (lf 3342697)) (node (node (lf 819750800968704134) (lf 9076680867865308987406) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928820162635) (lf 9224471008630530801706) (lf 59928820162635) (lf 59928820162635)) (lf 7986913395) (lf 7822347315643144585246)) (node (node (lf 6936768500368374268044) (lf 1126007667169984532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 9076861061328427384936) (lf 1744981) (lf 1744981)) (lf 140204713140459) (lf 7231862342004387381256))) (node (node (node (lf 95118293049477) (lf 1098955282677153804) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548349) (lf 15570108438) (lf 1548349) (lf 1548349)) (lf 14967070927) (lf 3457327)) (node (node (lf 12550660253) (lf 9003074034455920082956) (lf 12550660253) (lf 12550660253)) (node (lf 8486430125394151096454) (lf 9224254833649393369126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150634525732254580904) (lf 3342709)) (node (node (lf 128104447402149) (lf 8707908115977032499214) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 9224317900536851087428) (lf 130306155323589) (lf 130306155323589)) (lf 13724936101522781667380) (lf 2105366)) (node (node (lf 855780697969082510) (lf 1062977062656868372) (lf 855780697969082510) (lf 855780697969082510)) (lf 1098999269854716100) (lf 139105067180221) (lf 93467615510536)))) (node (node (node (node (lf 882795696314450053) (lf 8707908112678497615880) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1523892) (lf 1107975676205760534) (lf 1523892) (lf 1523892)) (lf 8120901719) (lf 3219847)) (node (node (lf 113810124955783) (lf 91268860657676) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325087) (lf 9076545771971115532324) (lf 12819325087) (lf 12819325087)) (lf 194621209395302) (lf 3293511)) (node (node (lf 270367) (lf 882783596853772302) (lf 270367) (lf 270367)) (node (lf 128106595147913) (lf 8707746001783609655338) (lf 128106595147913) (lf 128106595147913)) (lf 59930564993069) (lf 6420151563962208682000)) (node (node (lf 1342130966965354539) (lf 765702099425329172) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 122609439662223) (lf 129755660517446) (lf 122609439662223) (lf 122609439662223)) (lf 135805189939383) (lf 8559928836122088685576))) (node (node (node (lf 92918464454789) (lf 7748272099076415275020) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819292327) (lf 1098971775351734294) (lf 12819292327) (lf 12819292327)) (lf 14832853203) (lf 3293453)) (node (node (lf 114908697059465) (lf 107761535320076) (lf 114908697059465) (lf 114908697059465)) (node (lf 9445588753034933305504) (lf 8560199067492894195748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16443547813) (lf 3473761)) (node (node (lf 810742502202318980) (lf 7305676343195658960910) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1486246156383649867) (lf 9076707904856236048426) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9298240007368015970476) (lf 6420223625954293252120)) (node (node (lf 97318390292621) (lf 909820588183601172) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 9224434997425697816650) (lf 14027432081) (lf 14027432081)) (lf 9445854497302812360920) (lf 1107960283042840584))) (node (node (node (lf 1663115) (lf 1107962482066096140) (lf 1663115) (lf 1663115)) (node (lf 67624193450027) (lf 1126008766681628694) (lf 67624193450027) (lf 67624193450027)) (lf 14832853197) (lf 3211559)) (node (node (lf 3691192343) (lf 9224281840953506480140) (lf 3691192343) (lf 3691192343)) (node (lf 47834058006599) (lf 8560054953404329705510) (lf 47834058006599) (lf 47834058006599)) (lf 1108013067185733798) (lf 3309933)) (node (node (lf 1035927981531652230) (lf 9076689875064563744782) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551710733) (lf 9076689904751377694788) (lf 59928551710733) (lf 59928551710733)) (lf 7986896979) (lf 9371864818334892130348)) (node (node (lf 1433647) (lf 1098987168514752532) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 134156257230956) (lf 64327672045637) (lf 64327672045637)) (lf 140204578660539) (lf 9224110701968642834440))) (node (node (node (lf 7527046280383705464964) (lf 6272631652368769122316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8389107757) (lf 15838576662) (lf 8389107757) (lf 8389107757)) (lf 17114587351) (lf 3359035)) (node (node (lf 102265185861770) (lf 135249326424076) (lf 102265185861770) (lf 102265185861770)) (node (lf 44535120453701) (lf 8707773021182350671910) (lf 44535120453701) (lf 44535120453701)) (lf 8255283307) (lf 3277175)) (node (node (lf 128105521160359) (lf 9224416950041839468558) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 129755526299716) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461493) (lf 6051162634893771505672)) (node (node (lf 3288719377) (lf 15838576660) (lf 3288719377) (lf 3288719377)) (lf 65426781003847) (lf 9445872513900345000124) (lf 7453367386077380771848))))) (node (node (node (node (node (lf 1138821) (lf 9224254817156718952456) (lf 1138821) (lf 1138821)) (node (lf 11879702673) (lf 16778215444) (lf 11879702673) (lf 11879702673)) (lf 135804250415315) (lf 1153061709118619838)) (node (node (lf 25840603766799) (lf 8560027917512914272268) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091067) (lf 16509747222) (lf 16980091067) (lf 16980091067)) (lf 106390194915959185433296928) (lf 3547567)) (node (node (lf 1286173) (lf 78066802130958) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 9224416963235979001894) (lf 57729259986953) (lf 57729259986953)) (lf 7181262891) (lf 3219847)) (node (node (lf 128105521160357) (lf 135249460641806) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854107422429315212) (lf 9076897070334237114436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1117027413064843444) (lf 7748263089678137262088))) (node (node (node (lf 13355835527) (lf 9224434961141814099976) (lf 13355835527) (lf 13355835527)) (node (lf 16443187381) (lf 909818389160312854) (lf 16443187381) (lf 16443187381)) (lf 16711885015) (lf 3482023)) (node (node (lf 7600842271574581174406) (lf 7453250294686092181516) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819226783) (lf 8560054952304818077732) (lf 12819226783) (lf 12819226783)) (lf 1892547) (lf 3293515)) (node (node (lf 1319065) (lf 1098956382188781582) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 7453376411968333201450) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944845393964) (lf 9371648630159615164432)) (node (node (lf 1053937981860438154) (lf 1107975676205760532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 999913480378695822) (lf 9076897071433748742214) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144050110474928310) (lf 74768267247624))) (node (node (node (lf 7379454317793297612932) (lf 9224011624975863758860) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416639157) (lf 1044942872669356054) (lf 12416639157) (lf 12416639157)) (lf 138003407855819) (lf 3375389)) (node (node (lf 7674638256168252850316) (lf 8560181039900245147660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1613893) (lf 8707908128071660404772) (lf 1613893) (lf 1613893)) (lf 7047274567) (lf 3260771)) (node (node (lf 1368103) (lf 7305793436785970806798) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 9224416965435002257450) (lf 129207314784459) (lf 129207314784459)) (lf 13577380161132188794928) (lf 7822131141761518780444)) (node (node (lf 97318390243469) (lf 1107978974740693012) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9224471026222716846154) (lf 1728595) (lf 1728595)) (lf 69827377979507) (lf 945830694041600008))) (node (node (node (lf 1207006484530167821) (lf 882782497342144524) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325099) (lf 1098989367538040854) (lf 12819325099) (lf 12819325099)) (lf 14832803997) (lf 3162411)) (node (node (lf 5838725143) (lf 9076743917160580661260) (lf 5838725143) (lf 5838725143)) (node (lf 1468229559387799623) (lf 9224137740059081523238) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13282160193960348811304) (lf 3441009)) (node (node (lf 31338833174537) (lf 9224281842053018107918) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 9002920942854914785348) (lf 114912724082829) (lf 114912724082829)) (lf 68727329415253) (lf 945832893064945676)) (node (node (lf 97318524510351) (lf 13556596756) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330785989) (lf 9224480052113669275756) (lf 121510330785989) (lf 121510330785989)) (lf 1144052309766652090) (lf 9002758780282980319240)))) (node (node (node (node (lf 106661890015364) (lf 8707773004689676255240) (lf 106661890015364) (lf 106661890015364)) (node (lf 16174686381) (lf 747687700647411734) (lf 16174686381) (lf 16174686381)) (lf 135804116164807) (lf 1056893)) (node (node (lf 1216014782356914191) (lf 9224110704167666089996) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12684992669) (lf 1126035154961088534) (lf 12684992669) (lf 12684992669)) (lf 1810649) (lf 3260741)) (node (node (lf 12684861581) (lf 945833992576466958) (lf 12684861581) (lf 12684861581)) (node (lf 119310502125765) (lf 137450094542886) (lf 119310502125765) (lf 119310502125765)) (lf 16846250187) (lf 3391869)) (node (node (lf 8560081976655523119240) (lf 9224480000436622770190) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 43435743043599) (lf 111063962566726) (lf 43435743043599) (lf 43435743043599)) (lf 66528440148023) (lf 9002641686692668473352))) (node (node (node (lf 22541666230281) (lf 9076897037348888281096) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702859460773) (lf 1125991174495322134) (lf 134702859460773) (lf 134702859460773)) (lf 14564368537) (lf 3211529)) (node (node (lf 26939175837705) (lf 93467883945996) (lf 26939175837705) (lf 26939175837705)) (node (lf 96718788214909369626001440) (lf 8560172045895129923620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16443580645) (lf 3539277)) (node (node (lf 160531650773029) (lf 7748371179367729233934) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 9002902914162754109482) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127639725) (lf 7379481334988652527632)) (node (node (lf 26941055131685) (lf 891803990382395412) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 8707908148962381332554) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950943320) (lf 891787497707831304))) (node (node (node (lf 1155211) (lf 765688905285664780) (lf 1155211) (lf 1155211)) (node (lf 12416622761) (lf 1107993268392067094) (lf 12416622761) (lf 12416622761)) (lf 9224371956933029675210) (lf 3522847)) (node (node (lf 679959) (lf 9076689873965052117004) (lf 679959) (lf 679959)) (node (lf 178126521466949) (lf 134151425392676) (lf 178126521466949) (lf 178126521466949)) (lf 6912794663) (lf 3211625)) (node (node (lf 1324114369164197927) (lf 8707745986390446866446) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8634058123378647646346) (lf 135251339690026) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132506789224625) (lf 7379517371482252951582)) (node (node (lf 130304812884133) (lf 1044942872669356052) (lf 130304812884133) (lf 130304812884133)) (node (lf 117661972979906) (lf 9224435001823744327762) (lf 117661972979906) (lf 117661972979906)) (lf 68727731871803) (lf 1098953083653898248))) (node (node (node (lf 95118293082253) (lf 1044912086343401484) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845856939) (lf 1098993765584617494) (lf 16845856939) (lf 16845856939)) (lf 6376054863) (lf 3326251)) (node (node (lf 118757994471560) (lf 9003056020057410568204) (lf 118757994471560) (lf 118757994471560)) (node (lf 118211393151111) (lf 107763280150566) (lf 118211393151111) (lf 118211393151111)) (lf 9150666052579048063176) (lf 3539313)) (node (node (lf 97318121824421) (lf 9002956941965119864846) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960629963) (lf 115461874925636) (lf 130306960629963) (lf 130306960629963)) (lf 13724936103172250681428) (lf 1318932)) (node (node (lf 105015105872015) (lf 14093533204) (lf 105015105872015) (lf 105015105872015)) (lf 134705007206597) (lf 114852675792889672658288700) (lf 7453250292487068925960)))) (node (node (node (node (lf 11074117765) (lf 9224281838754483224584) (lf 11074117765) (lf 11074117765)) (node (lf 12550856885) (lf 1044925280483049494) (lf 12550856885) (lf 12550856885)) (lf 1108007568621101254) (lf 2105597)) (node (node (lf 96217938927759) (lf 7748380185467472363532) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341871) (lf 8560036937906308562980) (lf 8523341871) (lf 8523341871)) (lf 876647) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 1107963581577723918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614601) (lf 7305793452179133595690) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 3383707)) (node (node (lf 1400875) (lf 134148203397140) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 127556637229126) (lf 122609439695047) (lf 122609439695047)) (lf 136905775440055) (lf 7231763262812585050120))) (node (node (node (lf 1188989886728896521) (lf 639588114377064460) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11437512784544503480342) (lf 1044928579017981974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 67626072694859) (lf 3195149)) (node (node (lf 97316511015053) (lf 7748515293456293724172) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548473) (lf 108862657576996) (lf 1548473) (lf 1548473)) (lf 15906676933) (lf 3318163)) (node (node (lf 99517145063557) (lf 8707610878401625505806) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443753096) (lf 8707773023381373927466) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298240007368016167116) (lf 9371900831738748370960)) (node (node (lf 59926403915789) (lf 1125991174495322132) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 129755928952906) (lf 14027448465) (lf 14027448465)) (lf 136905641238745) (lf 1062924286098046984))) (node (node (node (lf 11476787339) (lf 1062926485121302540) (lf 11476787339) (lf 11476787339)) (node (lf 16711622825) (lf 13288128534) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3309861)) (node (node (lf 5704491029) (lf 111060070252556) (lf 5704491029) (lf 5704491029)) (node (lf 8412634141899923931268) (lf 7231889380094826070054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 3178861)) (node (node (lf 1035927981531660455) (lf 9224254820455253835790) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710789) (lf 9224480015829785559082) (lf 59928551710789) (lf 59928551710789)) (lf 8255348851) (lf 9298086841542593069086)) (node (node (lf 8707709976289488486564) (lf 909835981346619412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135158341) (lf 9224435013918372233320) (lf 64327135158341) (lf 64327135158341)) (lf 139105067163835) (lf 8560027915313891016712))) (node (node (node (lf 112710479093893) (lf 1107962482066112524) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094124061) (lf 1099005860212703254) (lf 4094124061) (lf 4094124061)) (lf 17114587355) (lf 3359031)) (node (node (lf 14698143901) (lf 9076861010750892507148) (lf 14698143901) (lf 14698143901)) (node (lf 8486466154191170060422) (lf 8560181054193896308774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3162487)) (node (node (lf 97318121824393) (lf 127552879132686) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 8707908145663846449220) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 5239505895649074839560)) (node (node (lf 855780697969049742) (lf 15570108436) (lf 855780697969049742) (lf 855780697969049742)) (lf 1761367) (lf 139104664527037) (lf 9002776794681489833992)))) (node (node (node (node (lf 9597689991) (lf 127552476479496) (lf 9597689991) (lf 9597689991)) (node (lf 1523894) (lf 1125990074983677974) (lf 1523894) (lf 1523894)) (lf 8120901705) (lf 3252619)) (node (node (lf 6420178585566483398790) (lf 9002758782482003574796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325179) (lf 9224119724561060380708) (lf 17114325179) (lf 17114325179)) (lf 1892581) (lf 3342663)) (node (node (lf 270365) (lf 891790796242731022) (lf 270365) (lf 270365)) (node (lf 128107132035269) (lf 107763548586026) (lf 128107132035269) (lf 128107132035269)) (lf 68726792233005) (lf 7600743184681767469072)) (node (node (lf 1342130966965370923) (lf 882795691481792532) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 999913480378728646) (lf 9224434995226674561094) (lf 999913480378728646) (lf 999913480378728646)) (lf 1144050661371723990) (lf 8707502788712033533960))) (node (node (node (lf 110510650499205) (lf 8559928838321111941132) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577454263) (lf 1107978974740693014) (lf 16577454263) (lf 16577454263)) (lf 14832853195) (lf 3326221)) (node (node (lf 114910844559503) (lf 9002893890470824935436) (lf 114910844559503) (lf 114910844559503)) (node (lf 1614019) (lf 111061680865316) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3514795)) (node (node (lf 1026919682631073957) (lf 8560054940210190172174) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486246157188956235) (lf 9224281857446180896810) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9298226494919463764140) (lf 7379481339386699038744)) (node (node (lf 130304007577771) (lf 1044928579017981972) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948553) (lf 134153975529546) (lf 16174948553) (lf 16174948553)) (lf 9445854497302812229816) (lf 1125974681820758024))) (node (node (node (lf 13624500363) (lf 1125976880844013580) (lf 13624500363) (lf 13624500363)) (node (lf 1414197357364871227) (lf 945866977925742614) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 16980353243) (lf 3260711)) (node (node (lf 5838675991) (lf 8560235083095773691916) (lf 5838675991) (lf 5838675991)) (node (lf 56630151028807) (lf 8707628905994274553894) (lf 56630151028807) (lf 56630151028807)) (lf 1908841) (lf 3342701)) (node (node (lf 1384489) (lf 8560199055398266290190) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 9224263857341322543172) (lf 59928551661581) (lf 59928551661581)) (lf 8255332435) (lf 7822347324439237607470)) (node (node (lf 34637770743847) (lf 1107994367903711252) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135043605) (lf 135255768875116) (lf 64327135043605) (lf 64327135043605)) (lf 1144052860663447770) (lf 7231871349203642138632))) (node (node (node (lf 7527046286980976582794) (lf 7231862344203410636812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8389107741) (lf 1099008059235991574) (lf 8389107741) (lf 8389107741)) (lf 14967038111) (lf 3473723)) (node (node (lf 119857371906186) (lf 137448349712396) (lf 119857371906186) (lf 119857371906186)) (node (lf 48933166964805) (lf 111061815083046) (lf 48933166964805) (lf 48933166964805)) (lf 7315742795) (lf 3309943)) (node (node (lf 128104447402121) (lf 129751902421006) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 9224434994127162933316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664330421) (lf 6124949611188743929864)) (node (node (lf 7583703087) (lf 1099008059235991572) (lf 7583703087) (lf 7583703087)) (lf 47834326425623) (lf 9445872513899808129212) (lf 8560172030501967134728))))) (node (node (node (node (node (lf 1597573) (lf 7453376393276635529224) (lf 1597573) (lf 1597573)) (node (lf 16174686383) (lf 1108019656671526932) (lf 16174686383) (lf 16174686383)) (lf 135804250415303) (lf 1153061709118423230)) (node (node (lf 43432789811215) (lf 90169349013516) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 16778215446) (lf 12685058221) (lf 12685058221)) (lf 1827037) (lf 3178821)) (node (node (lf 33537050976269) (lf 765690004797292558) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 129753513033766) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 3244411)) (node (node (lf 128104447385737) (lf 137448483930126) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 9224471022924181962820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041811574325428) (lf 8559919828922833928200))) (node (node (node (lf 13356032135) (lf 134149546344456) (lf 13356032135) (lf 13356032135)) (node (lf 12685058213) (lf 1044926379994693654) (lf 12685058213) (lf 12685058213)) (lf 14564384921) (lf 3514795)) (node (node (lf 7600842271574514024582) (lf 7748398199865981878284) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325167) (lf 93469494558756) (lf 17114325167) (lf 17114325167)) (lf 1925315) (lf 3342667)) (node (node (lf 1319057) (lf 1107963581577740302) (lf 1319057) (lf 1319057)) (node (lf 128107132035209) (lf 8560181056392919564330) (lf 128107132035209) (lf 128107132035209)) (lf 132507057873101) (lf 7822131135164449013776)) (node (node (lf 1053944578930204810) (lf 1125990074983677972) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 999912930287337614) (lf 9224471024023693590598) (lf 999912930287337614) (lf 999912930287337614)) (lf 2039929) (lf 738665108095533064))) (node (node (node (lf 7379454317793767399558) (lf 76967290503180) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416639145) (lf 1062957271447273494) (lf 12416639145) (lf 12416639145)) (lf 14698569931) (lf 3473693)) (node (node (lf 7674638256168252833928) (lf 8707754992490189996044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1459212463857270853) (lf 127554355527716) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 7047274535) (lf 3309923)) (node (node (lf 30239724216359) (lf 7453367389375915655182) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 129753781469226) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13577380161131920359472) (lf 7822347314543632957468)) (node (node (lf 130304007577765) (lf 1125993373518610452) (lf 130304007577765) (lf 130304007577765)) (node (lf 63227757764691) (lf 9224480033421971603530) (lf 63227757764691) (lf 63227757764691)) (lf 69827377979499) (lf 1044909887320145928))) (node (node (node (lf 95117487743115) (lf 891789696731103244) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564859) (lf 1107996566926999574) (lf 1564859) (lf 1564859)) (lf 16980353229) (lf 3195179)) (node (node (lf 13745439023113) (lf 9224317869750525509644) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393167559) (lf 7453367402570055188518) (lf 118211393167559) (lf 118211393167559)) (lf 13282196222757367775272) (lf 3457393)) (node (node (lf 57727112241161) (lf 8560235084195285319694) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 9076707919149887209540) (lf 121509793849541) (lf 121509793849541)) (lf 64329148440629) (lf 945832896219463692)) (node (node (lf 97318524477583) (lf 1098989367538040852) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206611) (lf 135256305746036) (lf 134705007206611) (lf 134705007206611)) (lf 2072701) (lf 9224119709167897591816)))) (node (node (node (node (lf 9463472261) (lf 111059801817096) (lf 9463472261) (lf 9463472261)) (node (lf 11879653521) (lf 765702099425329174) (lf 11879653521) (lf 11879653521)) (lf 999917878962176198) (lf 1056889)) (node (node (lf 96216999387275) (lf 6272640659568023879692) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980091053) (lf 6272640672762163413028) (lf 16980091053) (lf 16980091053)) (lf 1810641) (lf 3293509)) (node (node (lf 14832345229) (lf 1062927584632930318) (lf 14832345229) (lf 14832345229)) (node (lf 128106595147973) (lf 9076897053841562697766) (lf 128106595147973) (lf 128106595147973)) (lf 16846250155) (lf 3416479)) (node (node (lf 8560118005452542083208) (lf 111055640641556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300615) (lf 9224281872839343685702) (lf 114912858300615) (lf 114912858300615)) (lf 113039213253971786519593014) (lf 9076428662987640897544))) (node (node (node (lf 40133852274697) (lf 9224470989938833129480) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925860) (lf 882798990016725014) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711885001) (lf 3293449)) (node (node (lf 82209907429036952849072140) (lf 9224137725765430362124) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 107763145932836) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3490133)) (node (node (lf 160532187643941) (lf 90169483231246) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560226109437932765320) (lf 9076689890457726533674) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091597) (lf 7822203192758487072784)) (node (node (lf 24741897609229) (lf 909818389160312852) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 127556905664586) (lf 14027448525) (lf 14027448525)) (lf 136905775554793) (lf 909801896485748744))) (node (node (node (lf 11476770955) (lf 882782497342128140) (lf 11476770955) (lf 11476770955)) (node (lf 12416622745) (lf 1126007667169984534) (lf 12416622745) (lf 12416622745)) (lf 6241820749) (lf 3178789)) (node (node (lf 1946361877) (lf 9224263826554996965388) (lf 1946361877) (lf 1946361877)) (node (lf 117111747322053) (lf 135250937036836) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3260777)) (node (node (lf 100617059377319) (lf 107761669537806) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 137450362978346) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153054011597390000) (lf 7896107270340352737310)) (node (node (lf 130303739076749) (lf 1062957271447273492) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860996235458) (lf 137453047332946) (lf 119860996235458) (lf 119860996235458)) (lf 114248139091603013227069530) (lf 1125974681820774408))) (node (node (node (lf 112710479126669) (lf 1062926485121318924) (lf 112710479126669) (lf 112710479126669)) (node (lf 2056379) (lf 1126015363751493654) (lf 2056379) (lf 2056379)) (lf 8523603999) (lf 3506477)) (node (node (lf 118759605141657) (lf 9224416948942327840780) (lf 118759605141657) (lf 118759605141657)) (node (lf 8486466157489772093634) (lf 9002893904764476096550) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150666052579048063144) (lf 3178869)) (node (node (lf 101716168335525) (lf 9076743918260092289038) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 9002956971651933814852) (lf 121509793849485) (lf 121509793849485)) (lf 13724936103172250681396) (lf 2105364)) (node (node (lf 855780697969082534) (lf 1098993765584617492) (lf 855780697969082534) (lf 855780697969082534)) (lf 990910679573217476) (lf 114852675792889672121417788) (lf 8560054936911655288840)))) (node (node (node (node (lf 13221601413) (lf 8707809033486695284744) (lf 13221601413) (lf 13221601413)) (node (lf 12483739828) (lf 1062939679260966934) (lf 12483739828) (lf 12483739828)) (lf 1108007568553951430) (lf 2105593)) (node (node (lf 113810124972175) (lf 8560036924712169029644) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819325111) (lf 8707610890496253411364) (lf 12819325111) (lf 12819325111)) (lf 942183) (lf 3227975)) (node (node (lf 14966579343) (lf 1125977980355641358) (lf 14966579343) (lf 14966579343)) (node (lf 128107668906183) (lf 7453367404769078444074) (lf 128107668906183) (lf 128107668906183)) (lf 68726792478797) (lf 3539327)) (node (node (lf 10994736881380318609451) (lf 137447140933652) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 113813078204559) (lf 9003056051943247773766) (lf 113813078204559) (lf 113813078204559)) (lf 136905775308983) (lf 7305550239107557474312))) (node (node (node (lf 1188989886728962057) (lf 7231763265011608305676) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639143) (lf 1062942977795899414) (lf 12416639143) (lf 12416639143)) (lf 121510733439179) (lf 3244301)) (node (node (lf 114908697059469) (lf 8560172032700990390284) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548465) (lf 9076689887159191650340) (lf 1548465) (lf 1548465)) (lf 15906676901) (lf 3375457)) (node (node (lf 125906229469349) (lf 91268994875406) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 111062083518506) (lf 1663051) (lf 1663051)) (lf 9298240007368016167084) (lf 6420178589958019465240)) (node (node (lf 90673421238059478307651596) (lf 882798990016725012) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432137) (lf 9003074068540780544074) (lf 14027432137) (lf 14027432137)) (lf 136905641238713) (lf 9126969352))) (node (node (node (lf 13624270987) (lf 9395404812) (lf 13624270987) (lf 13624270987)) (node (lf 9150418326558640242840) (lf 1098987168514752534) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8389369885) (lf 3326245)) (node (node (lf 5704687637) (lf 9002920912068589207564) (lf 5704687637) (lf 5704687637)) (node (lf 8412670170696942895236) (lf 7305676356389798494246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3195245)) (node (node (lf 1035923583082487942) (lf 8560181040999756775438) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 7748524331441874059332) (lf 42336231399437) (lf 42336231399437)) (lf 7852679251) (lf 7379481348182792060968)) (node (node (lf 8707709976289488486540) (lf 1062958370958917652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 135255500439656) (lf 46734814781461) (lf 46734814781461)) (lf 139105067032763) (lf 8707601867903835865096))) (node (node (node (lf 112711552966797) (lf 1125976880844029964) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107771) (lf 1108013059601661974) (lf 8389107771) (lf 8389107771)) (lf 14967070879) (lf 3277113)) (node (node (lf 14698373277) (lf 9224434963340837355532) (lf 14698373277) (lf 14698373277)) (node (lf 8486466157489704943750) (lf 108862791794726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052578913616040) (lf 3211639)) (node (node (lf 128104984289447) (lf 9003056021156922195982) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323533) (lf 127556503011396) (lf 130306155323533) (lf 130306155323533)) (lf 136905641074869) (lf 630578715964833800)) (node (node (lf 855780147877691534) (lf 1099005860212703252) (lf 855780147877691534) (lf 855780147877691534)) (lf 48934106488855) (lf 9445872513900345131228) (lf 9076563770976462258184)))) (node (node (node (node (lf 11208302727) (lf 9003056017858387312648) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 765703198936973334) (lf 1482805) (lf 1482805)) (lf 103972048106303450790821912) (lf 3318163)) (node (node (lf 7600770206283894702214) (lf 9076545758776975998988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292335) (lf 7231889378995314442276) (lf 12819292335) (lf 12819292335)) (lf 1925349) (lf 3162443)) (node (node (lf 270353) (lf 945833992576483342) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 9002893906963499352106) (lf 114912455598217) (lf 114912455598217)) (lf 13429788193594314408012) (lf 7822104113566684741648)) (node (node (lf 102816082665643) (lf 1044925280483049492) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 134153707094086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144050661371723958) (lf 78074452492296))) (node (node (node (lf 6198790635083801870468) (lf 8707502790911056789516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16577388711) (lf 1125993373518610454) (lf 16577388711) (lf 16577388711)) (lf 122610245066955) (lf 3211535)) (node (node (lf 97316510998665) (lf 9076680866765797359628) (lf 97316510998665) (lf 97316510998665)) (node (lf 1630403) (lf 9002920925262728740900) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3162467)) (node (node (lf 1026915284316102788) (lf 8707628892800135020558) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1486246157188972619) (lf 8707908131370195288106) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9298240007367613317292) (lf 7600842268271616311320)) (node (node (lf 95119232770189) (lf 1062942977795899412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 135253487173706) (lf 14027399313) (lf 14027399313)) (lf 9445854497302006923448) (lf 738665108095549448))) (node (node (node (lf 1155085) (lf 738667307118805004) (lf 1155085) (lf 1155085)) (node (lf 12685107371) (lf 1044946171204288534) (lf 12685107371) (lf 12685107371)) (lf 14832853149) (lf 3309863)) (node (node (lf 30238650343447) (lf 8707809035685718540300) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762757857351) (lf 93469628776486) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66528037642313) (lf 3285391)) (node (node (lf 26940786663461) (lf 8707773007988211138574) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 8560199085085080240196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157) (lf 7896107283534492270646)) (node (node (lf 25841409253391) (lf 1126008766681628692) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 137454792163436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144052860663447738) (lf 8560036922513145774088))) (node (node (node (lf 7527046286980775231620) (lf 7305649320498383061004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685107381) (lf 1108015258624950294) (lf 12685107381) (lf 12685107381)) (lf 17114587343) (lf 3506491)) (node (node (lf 119859250970780) (lf 9076897039547911536652) (lf 119859250970780) (lf 119859250970780)) (node (lf 57729259987013) (lf 9002920926362240368678) (lf 57729259987013) (lf 57729259987013)) (lf 7315742763) (lf 3342711)) (node (node (lf 97318121808009) (lf 9003074035555431710734) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 134153572876356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135043461982748884) (lf 6272523563778688778248)) (node (node (lf 7583703057) (lf 1126029657402867732) (lf 7583703057) (lf 7583703057)) (lf 65427317907479) (lf 9445872510601273245884) (lf 8707745983091911983112))))) (node (node (node (node (node (lf 1138823) (lf 108860778528776) (lf 1138823) (lf 1138823)) (node (lf 11879686313) (lf 1126034055449444372) (lf 11879686313) (lf 11879686313)) (lf 122609976631495) (lf 1153061708849987774)) (node (node (lf 43433863553039) (lf 9002749775282748817420) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058205) (lf 1108019656671526934) (lf 12685058205) (lf 12685058205)) (lf 1827033) (lf 3195205)) (node (node (lf 10478164998020239958036) (lf 882783596853755918) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729259970569) (lf 134151559610406) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3309947)) (node (node (lf 128104984289417) (lf 9076897040647423164430) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 9224480030123436720196) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 8707493781512778776584))) (node (node (node (lf 891803995215036551) (lf 135249057988616) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 16443220149) (lf 11140382742) (lf 16443220149) (lf 16443220149)) (lf 14564368585) (lf 3547567)) (node (node (lf 1187857) (lf 8560054939110678544396) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 9002776810074652622884) (lf 17114325151) (lf 17114325151)) (lf 128658297356482) (lf 3457357)) (node (node (lf 1351717) (lf 1125977980355657742) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 8707755008982864412714) (lf 128107668906121) (lf 128107668906121)) (lf 132507057873069) (lf 6420223621556246741008)) (node (node (lf 1053944579064422538) (lf 765703198936973332) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1712209) (lf 9224480031222948347974) (lf 1712209) (lf 1712209)) (lf 66528440393833) (lf 747672307484491784))) (node (node (node (lf 7379454317793767399556) (lf 738667307118788620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416639129) (lf 13153894422) (lf 12416639129) (lf 12416639129)) (lf 16846119123) (lf 3490077)) (node (node (lf 188437) (lf 108861046964236) (lf 188437) (lf 188437)) (node (lf 178125984563269) (lf 9224416962136467374116) (lf 178125984563269) (lf 178125984563269)) (lf 7986798663) (lf 3342691)) (node (node (lf 1324114368627277863) (lf 7748515294555805351950) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8043708269824413548682) (lf 9224434979833511772202) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507057856721) (lf 9150341752166807830558)) (node (node (lf 130304007577741) (lf 891820483057057812) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 8707908153360427843666) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979451) (lf 1062924286098063368))) (node (node (node (lf 95117487743109) (lf 909804095509020684) (lf 95117487743109) (lf 95117487743109)) (node (lf 16845889723) (lf 1126010965704917014) (lf 16845889723) (lf 16845889723)) (lf 14832738461) (lf 3244331)) (node (node (lf 48929945346069) (lf 8707908114877520871436) (lf 48929945346069) (lf 48929945346069)) (node (lf 113812943986823) (lf 8560172046994641551398) (lf 113812943986823) (lf 113812943986823)) (lf 132506789404873) (lf 3482023)) (node (node (lf 57727112224777) (lf 8707809036785230168078) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 9224281871739832057924) (lf 130305886871749) (lf 130305886871749)) (lf 66528305913909) (lf 1098955282677243916)) (node (node (lf 96218744414351) (lf 1126010965704917012) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 137455329034356) (lf 134704470319301) (lf 134704470319301)) (lf 68727732084845) (lf 7231889363602151653384)))) (node (node (node (node (lf 11074084997) (lf 9002920909869565952008) (lf 11074084997) (lf 11074084997)) (node (lf 16174686377) (lf 882795691481792534) (lf 16174686377) (lf 16174686377)) (lf 1108007568621101266) (lf 1056881)) (node (node (lf 113809185431691) (lf 7231871351402665394188) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091037) (lf 7231871364596804927524) (lf 16980091037) (lf 16980091037)) (lf 1777873) (lf 3342661)) (node (node (lf 14832607389) (lf 9529622542) (lf 14832607389) (lf 14832607389)) (node (lf 110514274869385) (lf 9224471006431507546150) (lf 110514274869385) (lf 110514274869385)) (lf 15772246187) (lf 3506557)) (node (node (lf 8560118009301034123400) (lf 127550328324116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300559) (lf 115462009143366) (lf 114912858300559) (lf 114912858300559)) (lf 113038991888536552793096246) (lf 9224002615577585745928))) (node (node (node (lf 40134926016521) (lf 9224479997138087886856) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 891806189405683734) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 3326217)) (node (node (lf 82209907429036952849072136) (lf 7305793435686459179020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564857) (lf 9076680879959936892964) (lf 1564857) (lf 1564857)) (lf 15638241445) (lf 3539285)) (node (node (lf 160532187676709) (lf 7305658328797149446158) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262138234951729288) (lf 9224263843047671382058) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091565) (lf 7822239221555506102288)) (node (node (lf 59926403964965) (lf 1044926379994693652) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 9003056054142271029322) (lf 14027448521) (lf 14027448521)) (lf 136905775554777) (lf 945830694041583624))) (node (node (node (lf 13624254603) (lf 945832893064839180) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 909835981346619414) (lf 16711622837) (lf 16711622837)) (lf 8389369941) (lf 3195173)) (node (node (lf 5704458261) (lf 8560199054298754662412) (lf 5704458261) (lf 5704458261)) (node (lf 8412670172896167502018) (lf 137449960325156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257863) (lf 3309929)) (node (node (lf 127005875364007) (lf 9002893891570336563214) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 9076897056040585953322) (lf 1679437) (lf 1679437)) (lf 1153054011328954544) (lf 9298077834343338311710)) (node (node (lf 130304812884109) (lf 13153894420) (lf 130304812884109) (lf 130304812884109)) (node (lf 119861130453186) (lf 129757942218856) (lf 119861130453186) (lf 119861130453186)) (lf 114248065300118170422165562) (lf 6272631650169745866760))) (node (node (node (lf 112711552868493) (lf 9395421196) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845856939) (lf 1062977062656868374) (lf 16845856939) (lf 16845856939)) (lf 14967070935) (lf 3359023)) (node (node (lf 972878685320454280) (lf 129751768203276) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 7896134315035445444742) (lf 9076680881059448520742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8855486620552901755048) (lf 3277173)) (node (node (lf 92919941079177) (lf 9224317870850037137422) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 9076743947946906239044) (lf 130305886871693) (lf 130305886871693)) (lf 13724918087124272185396) (lf 1318934)) (node (node (lf 792729753094504590) (lf 1126015363751493652) (lf 792729753094504590) (lf 792729753094504590)) (lf 1098999269854716114) (lf 139105067245805) (lf 8707628889501600137224)))) (node (node (node (node (lf 13221798021) (lf 115457848393736) (lf 13221798021) (lf 13221798021)) (node (lf 1491124) (lf 11006148630) (lf 1491124) (lf 1491124)) (lf 5973401685) (lf 2105585)) (node (node (lf 113811198713999) (lf 8707610877302113878028) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325103) (lf 91270471270436) (lf 12819325103) (lf 12819325103)) (lf 942187) (lf 3260743)) (node (node (lf 999903581619609742) (lf 765690004797308942) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125705) (lf 8560172049193664806954) (lf 119310502125705) (lf 119310502125705)) (lf 68726792478765) (lf 5829855753602429288464)) (node (node (lf 1342130966160048171) (lf 747687700647411732) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 122609439694991) (lf 9224416980828165046342) (lf 122609439694991) (lf 122609439694991)) (lf 140204310192311) (lf 7748272096877392019464))) (node (node (node (lf 92918464454791) (lf 7453124193896525578252) (lf 92918464454791) (lf 92918464454791)) (node (lf 16577405111) (lf 11408850966) (lf 16577405111) (lf 16577405111)) (lf 138003542139091) (lf 3260685)) (node (node (lf 97316511015049) (lf 8707745985290935238668) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515697) (lf 9224263839749136498724) (lf 1515697) (lf 1515697)) (lf 16443547845) (lf 3408225)) (node (node (lf 99517413499013) (lf 7231889366900686536718) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 9002920928561263624234) (lf 58829174317131) (lf 58829174317131)) (lf 8855504637150434525356) (lf 7600770210677578252312)) (node (node (lf 97318390292645) (lf 891806189405683732) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 9076861044835752968266) (lf 16174948557) (lf 16174948557)) (lf 136905641107641) (lf 1098953083653881864))) (node (node (node (lf 1400971) (lf 1098955282677137420) (lf 1400971) (lf 1400971)) (node (lf 1531963) (lf 1107994367903711254) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3162407)) (node (node (lf 46732801155093) (lf 9076707888363561631756) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670172895966150788) (lf 7453250308979743342630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3244397)) (node (node (lf 1035927981128999046) (lf 108861181181966) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59929625469003) (lf 108864805060676) (lf 59929625469003) (lf 59929625469003)) (lf 8255365235) (lf 9150548923247225389096)) (node (node (lf 8707709976289488437388) (lf 13288128532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327403610133) (lf 9224471042715391262824) (lf 64327403610133) (lf 64327403610133)) (lf 140204578791643) (lf 90169080578056))) (node (node (node (lf 6346382602072256233604) (lf 6125057699778824273932) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107765) (lf 1126027458379579414) (lf 8389107765) (lf 8389107765)) (lf 14967038159) (lf 3309881)) (node (node (lf 14698373279) (lf 134149814779916) (lf 14698373279) (lf 14698373279)) (node (lf 1646665) (lf 8560199068592405823526) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 3252619)) (node (node (lf 101716168335497) (lf 9076842997451894620174) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793800333) (lf 9224416979728653418564) (lf 121509793800333) (lf 121509793800333)) (lf 139104664461525) (lf 630578716099051528)) (node (node (lf 1450033) (lf 1126027458379579412) (lf 1450033) (lf 1450033)) (lf 65426915254295) (lf 9445872513900345131196) (lf 9224137723566407106568)))) (node (node (node (node (lf 13355786375) (lf 9076842994153359736840) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 882796790993436694) (lf 64324987297813) (lf 64324987297813)) (lf 14564384981) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 9224119711366920847372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292319) (lf 7305676355290286866468) (lf 12819292319) (lf 12819292319)) (lf 1876163) (lf 3195211)) (node (node (lf 1319071) (lf 1062927584632946702) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 9076680883258471776298) (lf 128107668906181) (lf 128107668906181)) (lf 13429788193594314407980) (lf 6862891436130552741904)) (node (node (lf 837765199746654346) (lf 1062939679260966932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 936862535504150670) (lf 135253218738246) (lf 936862535504150670) (lf 936862535504150670)) (lf 1144050661371592886) (lf 9076437670186895654920))) (node (node (node (lf 7379382255801213173892) (lf 78074720927756) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1107989974287311014) (lf 891820483057057814) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003676356819) (lf 3490065)) (node (node (lf 114908697043081) (lf 9224254819355742208012) (lf 114908697043081) (lf 114908697043081)) (node (lf 1663171) (lf 8707809048879858073636) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 3195235)) (node (node (lf 1026919682362613892) (lf 93468018163726) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410416455883) (lf 127554758180906) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 7527172385566955733016)) (node (node (lf 130303739125925) (lf 11408850964) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948497) (lf 137452510462026) (lf 16174948497) (lf 16174948497)) (lf 9445854496202495295672) (lf 747672307484508168))) (node (node (node (lf 1206988891270283277) (lf 747674506507763724) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1548475) (lf 1062960569982205974) (lf 1548475) (lf 1548475)) (lf 14832804045) (lf 3326247)) (node (node (lf 47830836387863) (lf 115458116829196) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468229558850879559) (lf 9002776811174164250662) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 62129453998121) (lf 3375473)) (node (node (lf 22542605918217) (lf 111060204470286) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 8707773037675025088580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528306159701) (lf 630578716837249032)) (node (node (lf 11142112670088899641358) (lf 945866977925742612) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119311307530437) (lf 9076897092324469669996) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663316666) (lf 8707610875103090622472))) (node (node (node (lf 7527046286980976582788) (lf 7453223273088327909388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107373) (lf 1126029657402867734) (lf 12685107373) (lf 12685107373)) (lf 14966972575) (lf 3350935)) (node (node (lf 119859250954378) (lf 9224470992137856385036) (lf 119859250954378) (lf 119859250954378)) (node (lf 40136939708425) (lf 9224281855247157641254) (lf 40136939708425) (lf 40136939708425)) (lf 8255266891) (lf 3424633)) (node (node (lf 128104984289445) (lf 9076861011850404134926) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 135253084520516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135043461982748852) (lf 7231754255613330292744)) (node (node (lf 11879702701) (lf 16375513108) (lf 11879702701) (lf 11879702701)) (lf 65426780905495) (lf 14093889002893308837950) (lf 107761266884616))))))
set_option maxRecDepth 524288 in
private def p24190 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c08440ad823a02b22f5c60b0bd517b630585ec8a87183c2a146498d06192231dc67f0c7518be33f862e8c731acc31c462d8d6618b2353c6e70d4d19c6373867084831b7412046c58dba1bba35cc6f70dad18d637b8634883b1c0c20e46b78e061b2a315c7030c551ac638086ec8d031c0436444998d8a1262241c6b9090519d635b8482883b1ac420e42ab8d020aaa120c675048119de33b82408cd70aec33540af823a02ba089c11902250e76238839c8c23132c0a5432f8c220cba309c613197132fe3098cbe997704946604cb1824a32ea653c123194d32be15d8cb099530afc654419d84fe067264bc2bb195d31760078c968e7b0aec39e461785763172062c12501890b4e15d82d2818704940614349857e0d2208bc11f022d153e30b854e8a9b185c2a642d185760b4216bc2bb05ad0f2e16083ca87930b041e446158a060cea167c2bb059d0bce15e82f285df0af417742f1857a0bc21e6c2c107990d1615f8344869b0afc1a640eb824603aa076c12301d90d1e15f834686970afc1a545fd8c2617f22dfc6150b7d181e30886068b7b18542de45bb8c2a16ea2dcc6150b71181630886048c07184430146018c2218022fdc6130bf517e630985f88bef184c2fb45f58c2617d20e0c04d0381300e15d8c029967048c6594c4980b63122673c1af17f9339601182f4874b05840a4439f89fe140427c8b3283eb0e94244839e83df07bc15881f499c70d4c16347138dbe19be389866e99c31a4c3274bfd8c9a04aa35ec6bd0931187630e833d08622ff41e7c2c1079d070628481c103492ff61f98bfc9823304419e46858d221c043424cdf99060b7a66ec70d058d336e1178216858b0bf41624cd98b4e163a66bc16502913356222834c8df31b7437c4cd3803e002a668c01d0015333e0d78198999b019c0eb4c71825e193624c8c710c99332e13481a699932fb43434cc798e60b2a361c6c30931331632c81489987095c5f946c78d8e126235fc6bf0931011e17e82c6808b011c00080448aef15dc2534cc18412030a197c4730c0d0cb6196848f065d32fe14785fa873b0eb41ce4cbd876a116424845458c1e151265dc3bd018532e62bd84610bf104460908110833b06746324cb78412075265ac2b904420742601c011095a300a659c247194d32c625982d2995f12cc16b4cad890a12241c04cab884211dc1d784909953013c1a34ca7884a03b235dc4cb0cbe052216ac2d105aa12cc1c046ad861a1ab231fc6e90d7618fa652c3c701f5328e0068c30994312ac64fc4cd094d327638786478d76191a325c4cf0665189e313864a8d0b1a141654c9b80aa002a083c11b020d1ab625684ea8c4b189435646738e2619ca64cc02118d51bd638186f4992f05bc6474c9580ca002a649c4b90afd3246027800a991f12e409f4c8d84d2086a645c2690431300e19182d297f731e40964bf180a6300a320c6270c811b96006800a8ccf2fec24c46238932095c333453d89322fc419c45398c461b9227ac53d093a14e2279c4f5093613ca330c6270cc132260c2813c990f01640054c8585c2320e164870d98161a42385c70d0e152fd65fa819899030b2c63fc68f18fb19540974c7b9846052263cc6530d1b1acc3464c7789ae129a63ac22d042d31ce24c868518e31c0435e4c6f84da086a636c051020130c6025800a8e530d540d680a90e511dc632b86298e0218a232fc65f18620b823b6c76d018e1dc2635c051001531a610f812e85eb0af417a4711809601e235ac4830bfe1c4435a4c6782420a0414a82b88e6b021c042873498cb07fc0ea4c6185760ebc238873d18c2124419f842705ad1cf622b845905ad0e7619f839c8e6f1cdc041873c98c30ebc630849098c70aec16a41318262064233ec64704b6189433e4c6186160e7262fc511094d1bfe02580768c43188437f466d8cda1aa635d86a88e231c4c3884c5d895a0b5262dc23904353166282853698af081c142813103a1315626884a698a712a42534c51850a081c15c4c4f896a12ec1bd40e9824603a2166c427076a0b341994c4d8a0a129a60bcc17033103be09180ee98972fb434f4c49857e143c1a6426b8a1a09aa33cc7130cf109ae13581a685db0af417645ff8c1217fa623c60f0a8a0aac37286e70d01147e305860f0a3d1c1637b8704988b0aec18682ec988712e425346d38cc61b0638086d28d331acc34c46678d82186e30d8666988307640cd4c3f83ba066a61ec147187704b4611cc210cad19ae0248c228c3f187c3354c398cd60b1c30f868e986f304416f4c358c3e197a619c65f05c630c630f869a8c7b1c0c31e4c2f8022300a350c6f70d41195630f8654985b0afc00a836905ad30ae0d78c29825e309e6108662984b0c3427546598932196438186be984700540054c218e021932318c7010c61307e27d8c1d8c3a0cea5f8cbf10d41306e058801b1833012404f4c178cd21a8e35986a28c3b1a8c24c861d0d89305602480230015304e1718c118d261a7a607c35306763036165869d18171c043424c0982b6051a30cc6650c3219640a34c0784620522602c0491807006c0054c018092002a5ffc35305952ff624c82e317f71afc349c7030d25199e333819897e712645f9819a97f31bdc3334bf78d8212625fac49917e7199c5f8c6f70d812fbe3328bed8e0619625f5c4d50b39) (q (ReplayFast.packedGroup 6 0x5c426884f082470494091801d001e05bc01e4e5f85ee011272ec4c705c111fe29a8537051211942fc41f59cba0ec42a7839b03ea084423f809a9cbb0ec4102854e9cb71a643674e5989ae0bc272bc4a1093614ec29a83b70a9d395620f8e5388ee1242728c443069533361048ccc8b172fb434982e10b160522727c5951b09393621185bc881f107c2074e4b850a09fc10c4e4989fa065a6edc3671bb5391e10880c49bfb05942728dfd02913916293854c9c8712bc09d4e4188860f326aec3791ab938fe23183cc9c7b116422f83cc9b6f1414629476d8eda36da6b8c76d1ae131763b68c5c9a371db468d41218eda04826cbc76d1b2d35863b68d60997b1db465e4cab8eda32aa341c76d0d0531863b68c608c171db43054c678eda319a248c76d09210ae63b682b8837706ec0d14e3b8a1e129a6becd7d025d38e62b88c7d0de12fee5fd82c89c6f0e1c16f4e3586d2300a137c50d04de0692719c165028d38c600b813c9c5f08746454e2d801a30c2715c3ff04621aea714c4cb028d389e2ab84989c4b015c0804e23984204b2710c3550a79387e01281569c3b1a341644e1b89be04aa70cc6b90a41385e17b84f28d0b1a141714e15803636e2709c05b0349384602d81a6986f0e2c61b4e0f804a0bca706c1bd002604f2705c01b0cd5380e0078e02881f0f1c2074e098d621af2703c4b31be938160b081469c0705bc09e4e01843e04b26ffc6690d4618526fecc350da137ee25884a69bf308bc6fbc21d042d1b9600f86e49beb1424253460d857e18326f9cc7f058d33662a88cd899d733ac0cc4df1835213d209bc1370431191629c8644889731cc164433f867e112a6f7c5030a7937b663d812a9bd71afc35b84e49bd3014404f4c37986e0ce26f3c62f0d353796010866a9bc705bc6ef4de18a0e013c1b783489bbf00740aa4bfd835a2ff266ec2fd19ba0b7a6eec4b5094d376e28383489bb309242de4dd7802e0b4a6eac2050a99374e01281589ba3109c20f82ec943f031c50f4dcf8d722fda6e6ca1f018e26a230dc61b0d29372e063886e9b030f446c04dc99242371e063890e981307746044dc587e6370e1e883ca9b8307745754dbf94e2031c4f94dbd888e0f3a6ddc38705c535d61a98d7498630b046184db9858231aa6dbc28503fe0ae26c3c5e30bba116c6c34db5819221526d9c4310c2915b62d3856c98132fdc35f8bf917da065c0d48c09027936c614e821a9b5f082c2a64dad8df2196a6d3c4d11b4d36ae1c5833887f30fe41704da987620bc26d3c17102a9338e1838ce29b4b092c0c74da38452085a600c013180136861ed8bfe9b3f06c40304d9d895e061418c84ee9b37126c1784d99899e0bc2694c21f109133be1918d2893370d4c67747bd9336031c507407f818e1ef203dc07f000601ea6cbc3cd079610046b04d95818e275a6c9c9d7018e294a6c8c9cf018e291a6c7c86f018e21526c6c4c11725362e2f085dd05420cba6c4c5e30bb60a0c2fe4d87851217f26c2c2490b75360e19e8d8188620f326bfc3e507991bde1c586f69afb186c32846f78dee0b7a6bdca171af3031c4d04d7797ee1264350868d1aeb0cec6b9c431079a0f441654d7186220c546b083cf079a101c1f284909adf26740638a129a3b12b418682d299df347424c83870d1a33ba6b6c44707991c0e17b870299db19a45fc868d0d462fdc1638339097e33b2364cbf717f2066412b86bd18421b224d5ca21018e26aa364c1af0d9135ae51380c7136135a61f983ca9a4b13246924d5187e635426b3c2530b753596150821a9ac711e41e74d61886e10fc2484d5f88420f2a6aec01505a5356e11883a49ab311841e64d57899213045734d5587c60f326a9c3e70795354621883ce80ef02cc03b4d4f876e15326a6c3b10a99352e34c82e09a93032c51f4d4782ea0552090c0fb024204342484d458956129a6a1c5bb09d9350669985449a7f00946904d3d8c761a3a69dc011061e318a69cc30905e134de267830d05e134d61d9839a9a671b7c698c67904b534be0658a529a5b057c0954d2b81962482694c0110c2d349e1d682d29a43133c69047138e26077a692c4c715e9348e0ee814a9a430c3417946678cce0b8268fc3d105ad34761a9853c9a3712b400a861705a6107c22f84909a3313bc27582531a2f108c2dd4c27984e065a68ac2bb095a129a689c1af19e1344612b822f0435343e0ee81969a1b0c0c1704d0b82de04e2684c5a70add304e1c58c130671317662e816f045605540ab829d0571341e17b82e09a0b098410c470189761c02147c469051e0442681c257033134060b5815499ff0ddc16b4cfd853e045a67dc0a900c133e60d78cf299ef032c50b4cf5843a160a381c70305e133ce0b3812a99e3066409786cb84ae1b2a677c2f105ee0b1a676c2f7070e0bc2675cc2702553356329866919a933a630f8cd58256065c0ad81d902a9330615d800a9973169c65ac6bf0dea163a628c5e50a7e147239bc2290ddd1cd60d883590a451c0e1c383388e03005c0a046f786720bdc1a782d28ddf09b410c46ed861e007c01f46e786b20ce236ecbf717f2066412b8219043a31c236bc243047d1b2e10e82188d93086410e812e8d670e2c1714683850a32d21d2c4c507490b5615d82d48cff1cd439b460d80b23352305c24b18a116ae30685aa8213) (ReplayFast.packedGroup 6 0x3da620f83f09ecf08f40a941c184d20702498c5e70b9d194609785230d72194248fc16112e5243648f80c7121924be498892f098a2552498c4cb098624c248ec29d0ed9242e48580c712393d9606389229ec7181c2ed4f33891e104a1b1c3631e653d861c984070c953d7e17f8e5c9ebb0a547ae4f5b89363d6a7aec2971ba53d662ea8f589eb7100475c83ca9eb30a0c2fc4e53869a3bcc7294f57890a121c1f84f55891a123c1f84f53803a055a716c01d1c593d462fc84f49e9f24841ff898285470a8c08b497785ca25dc1728d4d09e53d361e583cf08ae0fc2707c401062a383a4bbc20509e517d622d85f4839f073c4ac84c112a9073e26384c312ed071e0e781c705713d2e17f87989e930f3c23b83a29e8f308460586b1025a0b24270856e9e8b08f410b4f4385fe0b22695cd2b12d13d0622b845f06953cfe0b08dac9e7b140c19e4dad899208c40a48dad19b1124e249834a9e770bf47634f3987963cdc1e643f985921c341fc4f3788de104a728c4431ca2124e249834c9cdb39b471cc429079535d622b84909a07007c18c82f28a3704b42b384e48a3313ec6ba45179a06086228ac51b0a2a0b2c347868b0caa1b1428b812e8a2b146428a8e388a371b0c3638cc70d8a19542b8851b025d3cd61a983d1079a10c460f4ccf835e30a46674f3386da1242798ccbd06993cbe11b82169e47032c4934f1d8a06302208dc4c302353b2e14a8eca98bb007462e412180960482647c4b9191d37f62628dfc8b17131c2c5456d8aa215b2684c5511a111cd627d87349e330eb4791454383fa150a784c4c71e393afe1228ebe9dc30d9c7704e05898a381266cc4c119b10fe626383f89e0f13347844efb899a3c1a76ac4551da93bde0108efa831b141c77b418b831a0adc0c54ee3863e3b8a72ac04f1ca93aa60278ea89df3091c076440f88de103a722c1ff1c8939462858e509cff007473f4e85895e3a12724c1b11c9139862578e609c4b09a471243398a060ce2665c05719953b1e26582e09b3b133c6ce4ea7896a3c622ecc29b0bb13a062148ef8823f015408f4e4f89ae3a02715c4cf1d8d120625a8e2a854f0a9c2404e0f89ae383a091c1231d4d391e2118e4e9c230efc7234d5d896635726ebc50f1c2132fe25d8dd688d311a465f4e3b857e38ea796c30705913cae1d980c29e530a34793c4610bf531de15e8c769e4b3b3410b4f23891a123c1d782d305a212dc1f74f2184ba3b9278fc44d06b9150e1d580ad0c7e150a78ec3ff05c13c6e22d85f89e33004c0e6813c9e2f07ec2a245d98bb23c5623986049e271af4788c6b10ae13c3e20583ce8a8707f42a14f0d8a0e013c1b7834a9e170f9c1e64f09895616b42754f07895616b42764ed789f23b5a322c645020d3c1610d8597079d3c0e26581489e03097c10c4eff86660eec1da84f49dfb06b40954667899613145c9411b85fa199a02fc11b023a017a77dc1e702a93be612785750b7d0fae1f483eb09213bde1b3834a999f13f46674d7d85e60ebc17a4497892e35f228bc5170ae13bd664182dc9de70d2c1d6834c9de317e41418eef844a0862776c01105a13bae0d88359182d3ba635b864e9dcf11141e74ee583d2078c15c4cff802a33fa734c2190486086a72ac369068d192e243848905ea192c1774d898a163622647c295028239a46474493875a38f41e78e5507990cde24982c7066e0b7a771c3df0c2d30160068c049dc3376c238834a9dbf133468a4edd899e0c3425684ee824b0bdc0ad84f0823f049408f8023072a027276dcc2302553b662d6857e9daf179c2a98dcf9b9e148a60bc6150a06305a76ac27b0bd53b4e2558ed18b5a13c206bcc0b18420b2406b812c9d9f18ac06c80349d9b092c12181569d6b0c1c2d382c91d6a1392715c013039a0502051c2ff1c550286050800701453b2e12f82b89d9303e422ec45d02213b1e18c801f05e13b1601e8043077a32ea761c2171d8309f410d4ebf856e0acc121813f027212d40ea441583fa0eac2a24411882a121c20844818902045a75ec4a11d7705640ab821704360a5c100824b044e0ae275cc427083e0bca0e5c485091a0e820e4c1cb038a0ae20e1c1c303920ae275bc2a108f2165c30346138512184a75ac68d0d9d3ace02a839506913ac67458da90a9d3abe26884ee9d5b108c2dc4eab876611c41d14ea980260dbc0e680789d4f05bc007801d095e13446d3813f1c063a960ab829d04861db2751c4bb027d3a862fb85fd090a116c30385e29d3f116c2fd4e9d800204cc0aa4e9b8346000c0038155093604f274cc5fb0b093a0e2688171095e093c1248e83027d3a5e0df84b50a6d3a56287829d052a384265ec46f1979119e23381109d27118c0884e918282092c09e4e8f860e0b1a706c1bd0026383412581409d1b0f3c1e6841f082539660128e589d170eec2a74e8988be1242743c13d050a04fa742c17109a204f4741c00102ad3a0601282f49cff380c0b7849b02ad0e0e1d683a086ff0e0c246837e9a17003c6854e7d8b3a168c73dc4230b7d39e623e86049cef18bc3474e7585fe0b1a6e9c4d71ba539ce07280349cb7396c2724e7188e211dc1e74e6f82f6377a65ec421197939b61248dfb0b7d39ae22c837c9cd3091413f4e67853e11ec08b4e658532045a709c50f1c2509fe103827f0571398e1ed82c89cc3))) (q (ReplayFast.packedGroup 6 0x562830c17303ca377a6b1c5f71d3e35fc2fd46078c0e0cbc6b1505f849a085a212c42508560f2a82ec42b01d92fae5f5903508463d2a82dc20d018932262578c88a0b3107c2308490a0af14146a65055853a0a5c10d5053851217e2643c2bf190d414625a813ca09f126c25085329eff0a747bf4d3187720df2384cd310e11413614a823ea09712ec09e502d877e40b20dec04d037a067a647c229191d3aee104813c9a030a1c088491d81fa128e1438e9281df091c07740098946002475d426f83ca3402135c24304de24741354fbf9f7e065a3b8ccd702ca1dc47de5049818e299a823c1c90339411626784a69847057c0968187984638a2060c0c1030e0c940224ea3802e3a8a821caf915ca0d6c4485041879e102411f503f84720542729cf411ca537561d88dd48347000c0d1503d84423cba81dc4b50a6940e611484b9027540de2688e569d37078474d5035847a13542d146d784361b5c10c41d7841201ac0eb503381f20a7e14f821a9d3705ac74d503183ae14240d34e9d877e153a74dc1b71d36128424e8e9ca05f09a402b819ea05b08440614e9b836e078474d502b800208a410b8c8f991e086206bc62902be035c01a50298796000425b8cbca04f0a7410282b89c8b05c4257813f027600047228da6a04b05c42688e851c8a054a811c5370a660a3423085f8892712842494e53883e394a63fc2cb036631fa810c457083e11bc2484cbd997a318a80fc3550675407612182490afd406e26182e0997b0b5c65e83cca03311cc1e74e8998c60b4c20f8e889b530c446d484eaa02f0da4169500f898a403a80ac5e71e2119b604c810080e701cc233435d8cda0d7238ac4cd0e293ad62608eb4869701641a54c5d8972317266ec4c319b925de26b89769f733ee45d94faf899e3eba728c50b1ca1001625780049db312ac76c4cd7898a335a7fac4cb1fe93fde2558ff686d713f41b54fe389fa3f8a7d8c4c31f613ee627d8fb8862f134c18b4f8f89863e3a770c5071dc11bb600886ec9f6f01647db434d80b20d32681c4cf1a0502c600680b10036010264dc2bf0046326a60ac2bd1829404e28284b118ed33266648f2ca0230e141a3500f82c237b2806c3bb1b5d3a7609d8e9d02793a962578ea49ea713440bd8f52957b2af42818aa6a0170614007813ea013014c0d24005800a0024752411f80aa0e54011811e99cb0e546724fad80aa3eb27dbc50b1f6d0d36285834c885f0bf4641842ea00f0bf40b086baa00b163c17b90038b4a13c2800c41f0b413ffe1db8ffa9ffb13c47fdc20f0a993fe62838ca09d4b13447524ff78b5a15f2498c4f912613fd62648b9e9fe73fcc5c68503165d3fce28084ff16453b460ad8ed09fe311e4300434b8a0e0d2a7f7c50115093fb628184ff14793fae0ee89689fd313045414fe782e204f27f2c5091bf53f8e2808bdc9fc30dac1cf8b4688772ecc27f8bdc86d714042818bb886970e341c9849106d610ec1a54fdf86aa06b460b4f8d843a3e342c14fdd8a02299a7edc35510d93f6654284ff14c13f5e6ec85829fab11e43024fd395f613245de4fb395ba13245a54faf862a16cc275411f85e2047c17a4cf59f5e166a38ac5ad1e0e13c41078d4c8c4f169467a45ff9f662a4a089c5ff0226189c38a4f31869e0d1a759c5ad0b05047e08f83951e623aca7e8c5ad0b353ca62c18f290afd3f3e188854c9d4b369c0b8813f1d4a04f27e6cecd0ed93f2e14d86069f9316142be824f1c993f1e10e858498bb380c6f181ff18b93f163588d08981f13ec6074e1b86b606cc70d4fc39e9616827e0c3db1e593efe36985208e070d4c27d87029f7b0c1c739440589f61012357c6490d5d0e661cc839109213eee32987038d1a1a8c38182c69f73140c5a24fb788920d2a2eec21f1e8d15e62bc85dc9f6b3864165497792ee340a202c4fd16690c5e202831705e53eb608f8fac9f67131454b4fb1898a2bd27d7c5a1054239e27d6ceb3072a39647988e4e9f570c0c07281650069304612485be8d4f0e2c60886b289071a9c2414fa995d212c45764fa79f4e12c42548a72885f130c17e842e9f4f29bc2558a7a9f4b3e9425884a913e93e964fd84ab13e13e462618f909c6f18e43294c1b9c6e306a7d1c1b11f253e861ed8f469a7b34f40314c7d896e12c445b4bc9836631f25b6cfa116da12b45e44fa1895612dc5b44f9f86b606cc0314f9d90e212dc4314f9b82c23bf276dc1611db638127c8cf910d790f561ea83d310ad3e6643184b310d93e5e1ad80469f2b2b6c0d9888c9f2713f40cc4f919816011a28ac3db043e14521a6c44906993e3e2658b0099ab06bc66a4f8d8b4a13927c5c1611e053e260aa8159048a064228dc1670a35386e24c8bf70d7a1a3435c8c211c360b1a7c3c2ff1cc534362618d0c9f0b10940754f83829a3e06074803c9c3338643444f7f84060ae273bc16701ca0c1c7968e770069386e70d85209efb08f42d04f7b8606059c7394ea19d42362a217c3fb05c103a607480ed085e01021f6c41f07d93de617b83871cb125de0128e2b02f6377c0ab8e4712ed3dde2a184e28f3305840af87989eeb0adc1164f73817e0e827b8ce6701f13dbe24e826304360a740d34f4b849e16fa48dc3071e95242648480c712353d2e0b38bfa924f0bf47a54915924e031c48a4f6d8d8a15c27b5c3cd079e) (q (ReplayFast.packedGroup 6 0x3ee62a98fb8986f13ec61b5071847a41c2874c3b90a6d01de02480769efb40f40e14ea18572070c301c17f02790cbe11f816b05710a961588239031d04de152813709aa053c6378602826f04dc1529075065e18147ea8603090e08f47be8e851b4616fa197c26d065d274e4e980c7149d0cbe1529075026e08641128229057208040f2821b047a0cbc3018ea1054e04f40018100842b3bbc15c4137854a41d40ff82b9051a07240e1819d0eda04dc10a823d029a0cbc3018e87093a178283ac23520e9439e110876c9d43127425a8ea0a1cb0004871c4d308160bd61e783cb05ea35f423884571d7212427e7c40b1e9906ee28481ba98c311c41d68490885b10b42dd4c55899e13c47e784ec8e9b0c3426784ad08160bcc17680010e9a31841e74005895e001462a5045857a411213fc04f1ca1050614a8141027e091413f5001885240027e8c4cd1fa143860f28150885741ac2158ef920bd43261bc8c029e331544864452386b606c42914e9587160b7a6ebc2191bae086a709c44506d20d841b2805907be1244140846788f63b9a140c10101f60a04233473d86b639d21b7cf0d1bc211c41b78015197212cc78c8c97084e1cf42484deb898215442d38dea9baf090c6eb8e131d2a1db26c5c2131b15437e26b8e1e9bcf379c01a50dd877e0ee427a4f5f9ebe1c3473a50db86b6331a63dcc7b025931fe1ad8c7e8ca30d6c0d98650a1b30f3c1e5843107a2303a7edc3531fb5399607d8e6501fd435e86a84988c3b0e2c30e4ee9860e059c0968ee909c9432e34690caa1ab1a6434682e121a70fcc6e182c8a1a313fc5a84e1d89f60d4c7c84c3786a630da6feccd71bfa19742b38e1c9ca7111472983cea19f371466c456d8bce15b2866ce090add35d66ba83cea1971a8c28c50c9898e1262863c49906061a6480d4e53893a111402c8e528af312741098578a18b0f2c21a8caaa1870f3c729ce53079943061ac8ed6a17f0864734876c84d731bc1358c8a88db083c12282b8822711b404481129acb099c6b285e280fb001c000807ca17b0ab415a81f08187080c06150bb88e20e82612c345068e127400182d684a712b43a68c251dba00041298d171a4118fe2108490815f105431f80ae8d0b1254342476b8ed6368a274c20f09d1185e18f861689d313a474550b988be0ed424840af875602ba85bc1af035a231285ac409079d42ce13e8297057142c61ef84908e6b12742508d188dcb06c439a85cb8b960662252c4a50dc942be0a58bef20f940a61f39028a15b0ecc82d50ab856a0ab40f9819ea1532c040b38a96933b265c0b2899ca14f05843d350a5856e0abc0f650a38996295a850c3110921357e2138d5e8a8707742a14c9d993a041a84fc1ad112d42762628ac49c9f08442a640af83fa02ba325c4710c95349e26b8e4f1afa11c42484c6188e2115c1ef839909223184693509b835a04ba84cc47508f60f3a286c50d0c0906e60dc81e1033d05de0b981770571425e1d6909586360b4a7ebcfd7042d3f861f38cbc9b6f0b046db4c95803e0af40068c89030a32540204d1b895a0b4c1b98d1a80830c6400f8040873f0dac1cf8fe109f62cea65eccbd07953d7610d82171eba09f415c4c8f82ca3ad23b5c76b191d40ae3b5902a80131dac0044cbd8ed632f27e6c76b1f993dfe3b58f7e9d131dac74450598ed64162813c76b204d394e3b58e52a0531dac81444938ed6124a135c76b04d540863b59020a08f1dac82340058ed60012752c76b1d490d2e3b5834a98bb1dac62e43998ed60e62728c76b1ca10d8e3b58362838f1dac0e343eb8ed60faa790c76b1e41070e3b581c29d971dac76541c98ed60722772c76b1dc93af63b58ebc84ff1dac13f476d8ed61db26b8c76b1ae1346e3b58d1a9b2f1dac6cb4d618ed63582655c76b19551a0e3b5868298c31dac630460b8ed6182a248c76b09210ae63b582b89aeb1dac24d82f508e235f41e58f5b1ae9412e11783f319b1366e1b08d9b1d47000c1a44d9b86120d841a482d3000e366a298c01720963a8c2578cbf18c614c427784f3099a10a42ba824f0b7507160e2820f209531162678c44a127134c2cd4e31897638c2848c4b306ce376c00182d29f7313e424c4405880a3ee2847c007007d14ce1b385070a6524c62a989309b5b0ffc6d64c89801e322230dc1a90c35423625484f0a1170d5430a4c299852343a844c257092d421e2548df4a0a306fc82846e789f61b9a3aac4fb08751ce60af812c8cbf1844265865e8e4f06b4807402d8eaa1c9c0168738a10b1a5c37c8cd8806300c461f5083835a125a840c61f20ff348c6888c3e9fcf12bc7f34cb986ce32ba3aec4d11a291d3618686168e97130465c40e186b206c476b40df81c21d7406f874a81c3038406e874c82a705c42688152a0fb140c0cb476f9a1e00c65f78d22805f00c401787188ed71dbc063876aa0f714146ee5079846237b2714c1dd1c51402e257900aa0ef094465343ef88be0fba83ac221042d41ce25684f0a0e313542d04ebb845212e42c1429f8976005c0be8ebb00890a6614c829ea0df09940289032a0db12bc0bf8ebaa0d710940764ec1847a3b047a24f6789aa3d9a834c3cf079a107c23b8412a0cf11bc1e645f78bee17f421b8d58a0cb104c7a64e7b9c9a3d1474082291cf60f2a726c5bd1c9a38e2831c1570402) (ReplayFast.packedGroup 6 0x419c34d90f2a26f05841188c7a98fb032c43648bb98fa23c425988baa26b1e1c258878a9963001c0018043007a02341018cb0a267140427f88a2a2630f3c897c4cd1e2944b610d8eb70bbd098615682610c0e177a682c5f705123412895c4fd0d7d3ede001826d0dde3edc224807301fd44a60638850a24705cc84b491d893a09b489180511239449e0118db8a24b0f3410c84a301fd448e13684470bc20a3c07f512181922142876c3f321d93eee6a98f0b07e610c4353491d879a0f3c10d82191cce247246dc40b1ae915be46d84a911b909de2b7856b04ee17b2678c1ad19e13e9e1aa8fbb1df93e967d280c71f4d447e0068c909fc330d432a8fe09edf37e47814e4d893a015c7b7908e82b300840ac45818796085c2c082490b2a393288ec68f0a31446e24d9110a097126c0128f25209635d285fc051014900ee01d83bd0189418e122824b042d3ae61228eb89bfb087466d8dfca0bf05dc6ef4247848e417a691c4c90cb2348a648c2bf192106860d0860b04313d7624d90be9e4b00948318f251eb90e5e1cb849087930f8420183c8a21f0c2c20082f286ef0ddc16850e98a02140c5b34fff818e28fa39dc4ab12ed1cae55684b916f900be086837a805b13c47ff84ea805700b4017872b00561cea6e0c94d1b822c6a870c435092131461a98bff058e0f4417b8c509e2b16b47e885a105423c522bfc57f0b0a10a46ec50bf804a3d1485cc23d221d24ae0af8c7a830708ac0c1817f057120e641c81ad12553ae6100814d0311349e22b8eb91a4d387e0b88e1e8283050410c509d8b5a12ac2668efb09e20eec19542c585fa0b146e2901aa08f059c0964fbf89fa3efa3a5c5510e95206e093881a865f09141974beb847a2faa38ac4ab0e293fee7fd87008e5f09ec3974e6d896239b2152c2af0549148e27e85229a4f0094693503384ca40ca73dd0751cf50a5e14b90468bff42742ff44e9897613a2098c24b02610cfe19f8458a12f008487041b9809a06e280bc4ad212d14ce2598532838b005c0e24755866a1d52137c02104dd3bbe00a90169d6709747774c6189563aca2eac2830ba9116622c8c60a043109c85c4f5988b63d62737c4d11cdd0c5e00f831699ab13f466a4ffd8b5a12ac2be82891d6517ce2d084790b3908ae11585f31db113a66ae8379039a3a9c24084e918b23fee7188017192e32fc30984e909e93d8e15c81c302fe38c26f3c30302ca379c6864e97802e3a5c65f4f079aca3d8a1f5c2d3099a0fac78385ad09123fec839440d881a4082719c4230921374e2818afe8fa7131471941918322062c1228dd28cff0044006867e8e631cc43e94ff79ffa13aa7e5c37500f132761d883a0933b0efc874471b8e361e723adc99113d51d460b28ac48e9325744a5835510791cc640c81af0fd91cbe76a845519391cb66b083ce8e37057c49a471988f23f2a38bc2970ed904c61038130841f083c397899c8cff122c247837c82270edc08940dd81ba19fc3a880830eb519fe04280870e91037639880dd0e59022633f871b0e2e022438c4991819626423fdc71d0ff605843ed4c519fee314478350a9a20a11042484d138d4a187c34e8c2109fa344a853cf45047a1354887508f80ae09a466590bf034941f617f8ec69e0b088c11382b8982b003460a457b888e35b4377826d18de15ec2ef82a11e0a181a2e8c5d11a2901be6018cef06463224805818500de011482ec24d20b93cbe1118f2e81531b9c1ac80a90d3a18c46cf4dd784d2375a30bc4290c2d301e2648c06a0cf1a3c32a868717da3f867818faf9bf204b274bc50920a213a474b4c799f0e31e4700461983ba18646874e9f84020a740a681ec9d3b009426b81548a63061419185308727111402c834707260e341e683cf1cca107c231849084a7133c18684ad09d63ebc2d8842904a52aae00187d1896e3f82399c1af20f91cbe0af8167135d0cfe243848b067d1c96001908e8d6b084474e46098c121ad2208c4230826419c208471d8fa22aac0b28a8e85273c2434c8e26841f1ec485387a48227083c2a740dd8e661c9438e872f05260374089481b903642a43f0481b82be058440d48258ffe1ed41ed882488cb119429485fa8bab175474f4073850e01ca727c3bf1c9d1036244848f0819446665582d29a37005468d511786c21242731c2fd1cc54456262816118f5167e2148e811bb2085a23ac21b0bb2167a238c001000611c423a80a4a22716b424e84a11e0e13c41078188a223085c887c15904350e1602c843d0912121430683470a0e0e12808c43d0912121486183cf0a0e11dc8084e27898e389a6cdc38d1b3544366d18dd91d75442e17e8f089cdb12a424f849d0936391c7364ecd8b42167414d8fd482b3418c0ac8ecd2165397615b8d170942127439a820f09e11c36164870d1cb9442602a8e50a20f154c3f95105879e0f34881c40722030f8c2484e098aa2382468441418282085a87fc4951909320e17e8c831e7543f61f38015096e32f287dc49d0b05150624d85828a3b0ebc1de809c87d7318c78383b707d50d4627d854106a2147287cc231198943de2a887f2a1eb3d1411e821b0bb22faa879c2fd21a63cea744c3b71d1143c622290c2985b30b41b4804f093a0d22877c441216943b617b8ec69da313342558ed0a1d73a1c0ea40318432085c12b822f0061)))) (q (q (ReplayFast.packedGroup 6 0x146c75a40e39e3e038c47c83f3023e0584095803511de12c478f833707ee3934260849b045e3c9410b8247113e223410e85510b163e8442443f79ca60fdc78f412b806a23bc2598f1f093622ec4478f25045e393472988a11162140c3a5411f823e0f3421c812a875313fc2b3412b91f20ea40958899046221ba123c8710462226a095c3a9006a038c203840109223c7c477811f11f213041e683f3096215bc45d88711136301c89b8ded0cba195c10e81a90d1a3084340821704320a547ac823f21ba091c122858d058e0d3c095458d91760bdc1838045226915be2608cd90de61bf46108c351c02052442443a9806a038c203840109223c7c47c83f309363c9411783a9071a0fde1fb874b1c9a0cdc89988fa8753126c01a8f251e3e23bc47c8e5905ee08bc25984b11c9a394c19b88f71bd60ea426085a70d9a13922b3c6bd0d8e308461a840f825a09de6fc8148823f104401a827701c60f441f988ef09663c7c1fb811f10c63cfc447904b0de61ac41538d08823f169c260801f07a210041f9849b0ade047c17882f705921a1c34586b70d8a139468481611a51047e1f98401080e103c2b78551003e0f4425984b1024e127424d82e51ed238f4230842b085e159c08f8f070b1a085c1178cd90e961bcc7ec8f471e7e34a22c6c4b109b6049c24d821d04fa342411686f1056e19547588df1025d159e25881270ace08bc10b827d045a0adc1258f2b0089159e2a88cd90e961bcc2ee85668adf154400f83d109363c94825822f0df61bcc3a5868d1e8e0b2410f82f705e2159e1a58e4d066e44cc42d43f787ee23ba2afceb70bc50ff62ab84ff0d8d0fde25888f684ef0f4407183f311de12cc2588f1f07ee058413b83fd117621c43c58cc9180d0ff678f8f3f1f32323c3bb43f791f20f4447784b111ee3c7c47784b3006a0fdc82586fb0de61a343588d09043e2134796878887ef0fdc44740e3806a23bc25984b11e3e136c6ba83cb079e009400f83d10b3e038c44d888f113a0fde3bd81671d69038e01a801f11de12cc2588f1f01c609de45e88fd0f1a062e1838dfd1235038e78f84db024e00d4012801f031623bc25880e3117621c43c58e7710ad038e78f84c502c223bc25985a70eae09dc4318417046224ac10e821901c603dc3a342778aa2169c2628161191e1d843af87770462301c1fe83f70cba195c32d8bed0d1a1be435f82cb04ee1632226c849111e39dc3bd442f8432086c36b824307f70ab411643f9887a10d485883ca866f111c48e4035806a0cdc2b78c7d0952448219bc035089a0fe42b383370ece3e641fd842f047a23cc25988bc885f446c10b801d043a105c1ead04719c2343219bc567006a44f419b88e110e20f5421743378ace130c1fc8035089a163c3b2876311c608f488d8217003a08743c1891b208e3ba461086550abe0cdc35e458f89b60f4c0658873047a446c10b801d043a31022b3c3f9006a113446288cb118212c4259823d119222bc88d821707a6007410e891b0f010fe601a8567006a183c01a844d227a0bf42e283f90b1e21a21fcc3d307f1163e2a885a705fa130406583ff1e12037c34b87830df200742d0858e8b8b238429fc0cb10e100d689e803508d721c4182c0c710ad04ae096812b09c608740d4853f04323d6427a4035806a0c14208c873018e2162182c41110dd09de60586b10ad60b2422985c5060a19d438582768823231c89d84a90aa211ac01a83ff0822046c89445a1845e446a208c3ff098e394c2d082fd0b4e1c3486a83d10df60f2c1e68cd908de104406c8413084a10843a045a1919e393428188a6854f087c42640df8986059c1818e5b1a1900d62d08035118a12cc4574035889a16848538021003a3d1410e88bb0aba3e6401a88b70f0e12b447390470c9e18ac7bd8852806b087411e84a909660cb45f588b50efe0a9c2618167208e0c0c32786930c560b8401a83f301bd168622685a1194b007485340db81b600d2620c86b12361dda2ecc3c70bb240d22d0c44d1e8a3b0477a8e93047a126c800821b04ae429c0108007043a401c89e8e4d1ca609b462084a917d63d2c1538ca50b413106462878711520e7c17f82c917f61a240ad8bf918823d9a77ac44d214e008480383cb1f160fcc4628787107a0bfc77a838b1ca62342803c3d11f16451c1ed88529f17113425483cd227a43d2226c44d11311b3636786cd0d1a1be486782c891672124063885e90cb032c42f444d889a231a2b3c8c1019621920ddc25d00a606ec15c448389360f3c2ec859a889b3c7c2418f8b0cba1a64346856721e63c7c2418f8b0cae30840b088bb1c02113442945679e3e120c2b3860f8c1e1d9e45984b311b9183e0658f988acf3e2c32b8681184219743468c35098a058489e82fd200e04b416484e309ca183c2b3876711c20cdc1e286c680b7016c861448389063c7e47784a911d1120e44c846b045e085c0b0821d025a193c24188c68b17154c28086bc8907131435b869309360bf479d84e507e616942c585a111f111ae477844d896622e220bc78709661dfa1d4d0e911410cde347869b05fa0b7c80d8047066e0b2423583a91e3e113420b8482a28f44f44785145893e003c66851439bc605bc6585141845e37b289fc0c710d944f6258913b90da031c4295139879a12c425582190baa16027f0c1611fc2) (q (ReplayFast.packedGroup 6 0xb4216bc49d05a50b462228e53079e446472a41e985a20b5c1d781e88ff70c6c16743978a0e408a1c7c38f072d0a361468f1a86930004001834909420bc21c9c059088a0e4c1a3478d886a355233ac3e30ada124433a83ce8f170f8c854430b87be0c2c16782d100023d6a22fc45f21611d962a085bd0566093c74c45418a821d942be4783879e0f2c22090b08ef7004470a476d841a0ee4034803901891d9e4ea89dd0bce27623b2c2890bf5185e69086d10002185a3b1c01119810ca61da83288ec310041b1475f86d2016414046fb883e44022b7cba11732179c5ce43458802101c1b2856f068a127437d456f88020e34881856e8df7101c2008365068a12843af83090df634e23afc40708020d94881856d18490d166cd856d068916362c688dd035a2afa2c6c1b10b1a22023abccab1ddd1d1e188874180aa15b4248873b9c7a0d1a38ec01319210e4e1ca83928e1b004400d831d017200fa37dc00105a51bb625b8fc908b63c2a16ac011061e1bec1688e3d05a90dde24886fd06ee12b419840bf8802101c1878377092202fc83b86ec86ef00541f183768dfb0f8c67f46f38612318c16780010de51bee184801f1a763bb424d86f3875a34e2378cbab157206cc46746d1899e0c342568ff68d9b0c74248436586ca445a362d0590bc11abe2678db68d2f12a426785471a311a2e062905b1c220adc6a1467588de11dc1a2465b859e0b5c1d78ea28cb30bdc6ae46578d5e041a307c31d05a5180e1ed8f128bbb1a9488e412b89ae0f2c09583ce862b133c6be831505e5171626a8f0f081604ac1e545a1986a4202249c059088a124a24fc7fb0e3a127c0b38ae68b3f156c2c7c0cb1499138e1ad84e28af30d6c2bc458d836606bc45245799c320b1a2b7c3cd0adb10f4870453fa0420f3228dc2310ee1145e69e82c689c730e4724449f82be1c72241c165098a138a226c60305710c5618a849088770a7414a82b1055a40c40cf416b82d605b415c4417846a3e0a208c1ad0caa33a21fbc0c714d90fbe1148ebb1b46086463085b520990f4e1658c810d1208745fc8516869704bc640865307a21a8c6d983cc866f001c85c431786e60054388430598c60fbc16942a7801e04f213bc49d043615e46c3425d8eaa10ec27c8bbe83d31274738839b03d243141e641e99e82109c24841e383c607a43b690b32011078644c84c911f106860b085570acd05ce27c8cc48253196430840c38aa623da046c49b003a446c11c808d02aa417c06188ab093a09740d040c383c2126c00e808d02aa05cc0ad911b0472417c73780350a26067411e849d04ee12dc061821d05120a9c0948d8b111504a600e911b047a104400e911b0472126c04680350a260674737815502b605cc0f08277018612dc10e812909fa195447484c10d8e15441828f9c854f446c11e803509fa126c0aa815b11d20a9c18b803518421ac409488890ada221a094c1af02510c5e18b86bc8187086412b8885006a13f424d815502b6030a18bc4c111f10a9e2a9855711f909de01a84fd0a2621ec25e81af1e0a0864123c25719d5078624d801d011a05540b9911b0472417c73780350a26067416184bd1e0a3c020d2c4fd018706bc675408d803a446c11a814d093e030c008808d19a1030e061821904ae076401a8513033a007488d81a509fa078443d885d0336032c33488810d1a1a8c28c8e5310fd078601a801d2236030c0d281af11720764061821904ae00d400e911b034a13f40ca86690d461a3411e81e10406091c43980cb11c6146472988d6848f0764061821904ae00d427e81950c3e144c12386c70982131c474873b118d091e0ec80c30432095c01a84fd032a19a4346801d22360534289819d0aa215642ab8277048e12ac47b4247848e12f213bc6ef11c9091e89c83d10856397c16441e1803a446c06182351d9608620d2c219046a3b2c0f088aa8187030c24e801d223608e411a876d0426069410e81d9006a144c0ce88ab110a00d427e81af184e04ba061c01d2236053411a808d9962000c77c80e9091e0234061419d803a446c11a849b228a378c0b7800f228606741128f7f01d10676685818b833a086201ac035227504ae0128d2681c708c41ff90851e7500d624f849b093a377444280351e3e23bc25880e3031622ec7ae889b066e04ac47088db0816007c1e5913507a23cb20c5c8ef0966062c431824701961d9a123c18b11de12cc01a8f1f09b612c40718f5d111e131424d88db0816007c1e58417054e0f4c495418b806a3c7c47780e31eba091c13b885f10d2236c205801f07961ddc1e8818a84ef00d478f88ef01c6091c2598277062e0d2c00f88db018e213a18bc3170da20cdc2628161060e3cb46fe851b12563b3c327434b8966091c13b81610962136c24d878308160f2c1a5864f17da0e941e9c22f042e40047e1434b825a087410b82191cda120a18bc655186a0c5a13bcf5d1126236c205801f07960f4422642479eba091c2628864848f0f4c7ae82770196217c12383070eed0cde343868f17da195418b4277819609da18bc1611f5e0e9213bc317003e0f4c7ae849b10be091c17b82f104ee39341a588610a06219a13bc16107a6155435e86c71e8e30d413b424785921a1c5f6816104ee2fea071cdb501c504ae258853e81c7038c46f411f8d023084260830702ce) (ReplayFast.packedGroup 6 0x105a6bfc23504be3b2c2fc84f5040e07fc0aa4d7d897a144463b4c8f89ae00948888239046a04ac7338407080217142818c8f05e234dc17b8311092210e41e683d108c603f412b825f110205540ec819b0cd21a341648d90991f135c0129111047208d40958e67080e10042e2833505ca0e841d88c8f1b0a35de2558eaf1102089c7804c8f870e0ec4279815b1102097c780821d050e04b407e86530862323a3e9c02509ae1f4a0bcc5bb1b0a05e486f4d3f9c461a72690c4391afd338e21c8e3f1cc91bce6908d3707ce101c37983a08fa734fc69b840703960e0c1d083b1051a094a241c04b090a043421c8e64806705941838ce30fa600cc2414d75841e33126b8c3911a71359e4548c050fdd351e4508c050fcd350e4288c050f61150e1bc85428cb3234c32c8bb29a7b229c60287ec9a7701446174d2f97ee1af45fc8c2119e1349e2bd8d1e989b133c2038c4c88c338ac18c84609a3f264463ec9eb018e29a24c8c0c913212fce2818fa68f8701dc15c47af8f5e031c3e148878192032c3d147398e321a643468d2720f91c660af8738828b08bc10d821704ae08740a28bf28bc3133c4438d7105e5176e2648d1e88c30e4426782f30816365c21b8d7f08c2176c63e87348bb7176c38c85e09a5306ec6c08d28985f0aec6174d2d90aa1ed470589ce9a53140c80f869d0d4a308430f8cf087d712ac191801107d530ae0b084c51989303676d8964971f3b24080473389962d5a030c35500c10ce660683388ddf30ac39945f19a5e2e3a2bdcdbd088e15ec3778c6f04da44b4121822d0be23412693c3f31b863d0a68fc5511181337e2818cde9a33140c0cd4cff89f633fa685c40b1e1e3f3c1e5848f2176374267fc35318260fcc86c4b6596c615445b2427784ee0862635cc8f18d500360ad800c99d313ec3634ce7899a3b4a670c4b3059d30ee25682ce8083077461d400d801a38ac681804108ee3dca61dc161098a00c4702821d1875337e0ee8cde98d7140c66c499b845e087463d466d89f6266a2f1c34d08f9142e2d086c6889313f4363434d88920d3402a82bf1f6e09b43368c6a88fb0164224834d0a1609b4670847d0bc53386637826d19fa040266fcc3d043a00c266cc65d0cd241fa0c3c15f030e34b22a1c1c700f100ce2a180328e73194c32e8f6f0e71334e0ec809e88f311e46c44cc9899213145ea4cc189fa339a61ec15f187932c6117876e992b13f486d4c8f8d463cf2326c64d1c01320605f85608c53140c24c86990d7a1a04610862902ce0c0c67c803317fa3a547bb41bb8a0606b41aa83d2834f014c0dd81a704311b3e17f86ce8def0ffc3a5462d8b763614127821681b71a6435186f6817f18b434c830302ce036c686408f845e32d2021c4c11c1100fe01291110256443c15d8011061e002c77c8e59007e010c106808f017e3caa63ece5d20ad318e01081e51a8d31060bd8e6f12ee0c6471584ab1baa13ba367ccdf18820b7a2b0c1670ca61b3c2b0904698c3101c2008491004a21c40f280bb1bd131461aa81ad19da0664365834a989b124418882f298831a541e886a11b051d8e8148aab0ec511ce239838c919f08bc4674c3986e60b4a619cd510d65309e30f8f92984b3b3410d4145828a04b2608c2ff1ce5035e17f80d697f73c541e74ae789e20eec2a646d589f61a1c36a8c508f1708bc09245cb82b6400a292c4ff09321a8c2e586148617345418684ad0a4a151c185878b059d1ab60b28cc484a73b7435682531acd2afe15d8e06957308c480748af915e354a4edc2bb096631322e5c1af0b96373a4eac4c91181129602684a4923b0134445c00d111523f6160908691e70d546bb48e39b1615fa381c0070e0522761a981af1a260f4c6c0833a85e7008c44e82f291c3085c10d821d211123760af8cc491b7152c27548cf843a24aa380c4bb039211fc3804605a0ea072481c45f38d8e1af422586550d020f447c6812c8ba33c1410c459d9dae179c1a78d1f0ae1092e262815f0d8e331432a822f1bee411a0f1c4cd057616b4650911320e60abc122824b0be6167476c85d10c09069e0f181a683773c8413181ba918b003c0c28e2b192a3674020808f205908ae007876a830708ac0c182b90a923bea460c15f0d7e1af45f68c21029237e439c4531895e327a037d00b19de41740c28c03064614c40378cad08be0ee4022429782e241d4114876b205640e410c8013052e369a38bcc731f0d175e16091311942175c7e84627842e413410c40df81be189c1ea415182de007473f871702a1054e0a987171d0922ee0728de6824b132c3498bed1d8e04940a448b1830a41b4022426b80a609aa457c40b080e100425b83e70dda1bcc24848a59992335a2b0c56109c9227643882f0854b08a425c8da30afe0a9419782830431224e255904491170af46694889857e3fe2443c4371afd1b3627d86c286430c84366460f8c1e1bea2ecc3cf0bb20f2a440c2b902ea08fa1f6c3c707d921fe4b98bad07162e4a439c46f1c6518fe237863e873b132c4ed433f873a100419f487188020e62433c4cb18663c0a2d1c313092103ae21280ea871b166c60885a2869336c487342d786120e346cd834905ad219614d860490b30a0c793453387620eec848428d896e0f9c6a98cab059d063625985070a6606341468536909f12cc1cb42d187c6))) (q (q (ReplayFast.packedGroup 6 0x281a588c55317bd2c3e2698d0a961b1cdc3b2c5050abf111c6de826d0abe31ba39bc7370af50fee2bd8dbd20f60a2a174c8af096e34846a983e708020ba43b2841706e20b3a184c46909420fea176c3cf07960bb422b84411ba212441848f4c8f7f012c44587bf018e1e9a571c4c116112b86570855715c52a6e54d8b0d0aae2c3a54dc5530aa22c4254cca9b0aae2a621fdc2691916323451586d71cd20a740de83fa97e7059c7de4aef88d2322c6468e81047614348494a2b84d2322c02b843b0dae4494112845d206526ce578855715dd268e26088f2887709a4646843b0dad25de35e8c0b0a7a3de416349338a0613fc571492d804a135c7f4866c91fb047c35e48c58a061fda440c01318611f7e35787379b7a0a2e39b844704da34148964179910235ac25784cf057a05c470780250516055475290e5052e41d425381790fbe13b47228225204d227e3a690e5099e1dac685489d80261daa449c2bd003e003c462800a9103136c2bd802a8c1f0044307430b899e0c2a152c171054919d61ef8674861b0d14186484f890a338a2a1c0150a8518a626186288ddb140c44e45d78bae0f3a122c24511010b4600a82d08a83126c2a0458d8326163230bc48f0c2d196e1b3884e8b730f9c376418d86ce063222dc21f1f411166242845a82f305e42dc41a78a12069a19fc33f08b10d261a4821884a7133c129436186c2196a3efc4cf1b51067625a819c8fb70f7c88147d389ae3c923afc4450ebd11d623a83ce8c9711bc3254735899a23f2394c4d118810fb622b83ec866f135419b47258582002a02dc50f00b510361608c42878f0f1c206428b89a2387a0ebc28b03ad0b5e1b082d68e07049c69346e589fe1b92379cd2105ea1bbe2008c4c861b1d3426786ef04a6101c18646ef895a133c81486f2861b0c340008c9d1a6d0c3618684ad1d123472368c4cf04a61b446a682b70b750a061408a2a8d2f28342b9c0c713310f0648b80c7120902a60d990c0805700ac05483c1160113ae1168285215511a6646908f053a332a1fdc8af07f61b5a1e0c4d7004a444411a812b1cce171459f83bf858209a402b8c8b1c9a389407c8df5078e11a41438fc904590c4650e80c7134d02a601580a91ad50a0606389b281530cd42e287d301522a942678025222208e409584071c1e171402b908f19c642841404175946e421c53c40a98152133c0129111047208d40958e67080e383c2e283350622396414083a10762224c847869702f213cc0ad817511023b2c780821d050e04b407c80c70ca626d438189bc862302a42678025222204ac73384071c1e0c4424884391c4a0b92173c0c713890b9606389be8153133c01291110256101c2e2833503c202a4140ce5907420ec4496873483c331dc7268a36815304ac26780252222399c2038e0f0622124421c8e25146d00ae054802b1601074e06389ae805702a454b84cf015200ac0e982f51a060b9c00083cf0882064c19a82c107420e0c24783b1202e3d342558d4517f613ac27785110b6a07840c441d3815200ac17282eb0816101c19a84cf03260e840e5838307660ec4140825303a50a0616084ab1a8a13ac27785110b6a07840c48ca30502086c10b82651e090a067338ecb0e4907861588207047e13d42b9821683a702a40158335080e0e841d882e505d6102c20084cf058218b434b84f302b6418c0e9818919462bac281889d17e6225a0e9c2b1056a03be11f8c74805703bc2058401099e064c19a802b061a34dc68a841720521a5c288402b81de102c20384011c560cd42678193058200ac2558d451a4214442488547062213ac6cc84ef0b6a001c00081890562081c10681170dae0f047e58257069e0a042188c17035a22ca077c4cf07960f3c1768427088210e4850402b9c56140c2008407081607846cc800719c6124434b802b042e0874077889d160903be0c98dc10dde2ba2015c00719c61244000862d01de00ac11f8265085d00ae2818193056e0acc12281d309e60efc6a787110056227449987df0e52225a015c1ef0fb6370401541e18816101c20082f70622124421c8483079a0f446e682c90376302c44f889b03c2162a0c8c191217a07c40ff8f5083233a740c882b5040e3d42492c9251c7a116c27a4333866635f2492ce4b038e07440ff905e88b7116c82c83cc86670ccc24689771d3a064410382b5124925de199848d217a07c40ff89258bf23bfa0cdc925018e244a054cc8f158a009428180a91a6e066a054c4d7004a444411c82350256101c20085c5066a0e1c17283a107660ec4496869712ee0eb4054492d847208d46bb40a98c5a1a5c27988811e02392c143807b01511f5e50c87bd818e268a054c92d110a1f5c0548ac88337135c0129111047208d40958e67080e10042e282f105ee0c442488439079a0f4423180fd04ae097c440815503b2066c334868d05921ef2653cca70e4b0864680906b0e4a03e2653c239046a097c0bb8ca7008935fe11c802509ae35f46bf821920a613d47e6860b1d39323e6478dbe9b0729dc6c0c0c713ed272e52180c7139534e60958401004a135c69c8417a15210e488241318472009426b8d7d066612341da83bb1afe08648298eff1f9a04c474e431389ae00948888239046a04ac733840708020c4c2488439079a118c07e8e6504be3b2c001905f0406) (ReplayFast.packedGroup 6 0x11a22dfc1cb05cd136e1188d2309a7031c0f041a389a6136c54183b30345136e30b8c7489a7132463a8178894b005c0a0821d197a0f4425283b30d7a3c743588a391a1228ca252c0c70462078469186bd13823f144dd440b9706154c5c3438d946a031c4de430b963a2c647dc8b2083c315445ef41a38d7a2fdc60586a10a3229e200fc1bf03464142006c57b1b9235ec006840b06160f2c7878441004a2bbc45790e3003e0e340f08a370082337c3e2438d818e26fc02089f285db102c26983cb1a160bb41ef8cf5071a16fc1578e788753140c27f8b20861b13fc5a1430b801a3c3c185840b225d0c2e006874d066a2c3a183cc8b119e3232175ce69045900360068dc882eb1544620400d804a00340ba830705d631d451d8a19008229d2175c175004a00343eb8cc90286322c646805714560874117888b1256445440f41d7874228ea0bac00d004a05d40eb88af142e072c12941d7915e072c0eb8a3d008229da0ebc8af05ce01046c041cb8396075a0bac00d004a050c1848175001a009444084c9066a0af47f2825d05d6285c185855715090c2e2b3830b02c2290a175cd79046213240a18c8b00ae28ac10e888b103631ea006c00d00e331d4541400d804a05d415e855d099e136c1868071001a285c0e58253818e2692006c025001a2a140ebc4c907fa168451b400d89920cd411881cb05ce337c018876f043a06b40638c7b10b600343dd41cb8462155c336407189920af42ae84cf09b60c346a284ab02863f940e58a170462322c1348c8d00ae28ac73486d7094a41ac1588299053a40cc0c4902f03ae315403885a50aea30c41e582eb07e6022465a89a101ca155c3ec41cb899e0af46a281cb0992050c6458c8d1456087411784a512561f220e5c231099e0af42648d450286322c515821d094a24ac199417584a605d463a8a19004a072c543430789fe2fa2129c02502ea332418385d3115e0ea4129822f0462085c10e83b30d8e19542d0812d02c228ca2e9c14306110c1e012817519921ef418385d307530ea42a886c70b422a922e9c7bd004a285c44085d28f7b00940ba8cc90f7a22bc1298231115e33241d985670d8e05842d08a32915f140c27f8b4c84a7094c2a88d23198a058459f42539692094c020855717ad12f625e8c5e8f7b00940ba87bd1103128423447bd99920cd42e98fd9148e0ecc18545d3857a174c7268df48ba70cd412e86168ae7140c27f8aa887530cd45688aa7157a16841fe431389fe2d4a0e5c1cb14ea2a2c0b0855307510c2e460856711e60584435891d0f89094e2648d23198a05845a04175899e009415e803f0ba605d43de82bd099e17cc1188617095237d456585511a4615ca0bac313143205d4507403f84a60c2c01f45d3857a133c01285d302f2291c54181758be605d22e9c5d318e91b462a98a088ba70af426785f3004a08c430b84a91bea174c2a8866d9a460b9230bc4c91886154424c80c70d1a1a8c4e7851913f117ce27b8c530ea905d61d986c70932168434686a30a3205d22e9c4c9066a2d2466f80310ede348c10e81ad0aae31ec47f800d1059171664e83b38aa2305a1d8c3b116a215445a943b18aae154c5a743158aae2c42189c4c915990c3627b84fb1f4a129a183c4ff159d07862628a70839713242628a74807f0c341298617007e31120bcc4c9150500fe1d886d08057122c2438401062900960bc8d6b09ae00942e2812b2222100411c82351bb200fc015840d0452443462e821919260a942e9860510b100ae6b5803f005604ac01284d72222399c11a8407080234847168313092239641d98ca6805735ac26b8179007e22bc2e281cb202612c40158c7709ee07847f48a830f9236445428a17060e155c0b385f283c300fc6b581cb202600ac26b84b102f222bc63b84f70b8a078463a43a1818e270a0f0cd911af20784199c0c70f6907862608307018e059c2f985571405072e6b584d7057a0fec6b584d702f200fc45785c5025600948888e67046a0cd401583bf0a22072c0f08333149628643768a7c866729e43368a4d0dda286a0e5cd6b0b8a135c0958025222205e401f88af0056399c11a83bf18ea009426b81cb0cda0ccc1c1c0c713a10cce01284d7018e432c4e28cd51349072e06389f8807f00fc15e8d6b09ae0fea0c8cea7090208940b5403f910235ac01284d7222208bc09583f30b8a05e419a82bd007e377427b8dbf191e313463a403f8256009426b91111cce08d420385c5077e064401f83131cb20e841c181cb076235fa0c8c02509ae04ac8888e670b8a08d41df8239080e10040c88e591a720cca0c8c3a10706072c1d88190925b3a6c75982b8910331bc19a825d1ad604ac01284d72222399c11783f30b8a05e444089770a2231dc25d8dbf199629244968bfa999735ac26b802502560fcc888822f18de22047338977066a144463b84bb02f217146df8c75066a09743a58bd917ce19b626085570cda36424bbc26900ae38947598ec8925b0cd412e8353125a25dc64eca8b0aa62a1a637c02b1ad631bc19a802509ae04ac88885c504ba08bc1f98c8f95061d2c5404c6f9ad600ac26b8025222208bc09583f30b8a31bc63ac0c7140131be19a825d189b1d2c621c0c713fd31062ab89889493292c3a58a4892ef13043a58977182f155c5444bfb94fa1d2c53d4bdf8aae)) (q (ReplayFast.packedGroup 6 0x1bb446941bb8376155c5c041bb8c02040c2e984cf117206b426486c9148e2de40b9c4a90b95040e30084cf09920af458d88ab166a17cc47985570aa216fc5a84097807e003460a8097020610d40b981bb0696155c50b82538af6094a1a5c4350696140c55d434b801a305444284351af228444d18a12837721e455181bb0aae15ec55441bb9542268c2bd857282e710d40068c150e0605cc2c083a50aae180c0d6840503760d541e8834b079a0874218821904ae3f7a301c875018e216a2c0c7030a02140c46c81ad08090e9621a84c90d8e19541d2886f1f3623cc52e43a589921b1c61a8231074a23a44798bac82e71c0c0b985258aae06861738a3c82e71c0c21a800d182a00a415e817303423fb451841a1886a1c0c17384ff02e905ce26486c7186a05cc4798a311ab62cc20b9c8611ab634f2081c03f001a30542bd8b1b155a05cc0d08557020506865268b77117e08c439341738a022e02081c4c90d8e195461a81031f362dd2081c8631ab622d204bc03f005200340408097020615ec0b98fe303422b24047855709bb094c50d408f83620d6c2648c9517ee12641e8863517f21ae434683cb1b3e3e4c29082c707e6095c057821b09ba023a0d0cfe3099206b40d0835b0dda1b241e9855707a20f34222840589922ec42028a66834306b47f184c90342155c5e9840514fd06865fe8161179d05ce55284c9168a06cc0d081730aae2d0c51e840582c241e20d0c4f9169905ce0d9835b1c3623cc6e78b431662179c1668b408207025c01f810302e62ab426481ad080a155c28086c9034110165268ab916ed06862648b7316f605842ab8bfc82e7132458b8b21145a2a7458c81610aae05ca081c7031559025e01f800d182a00a415e80970af6040c442840511ea14040d044058dda10142ab855111b20b3447f4405899233040b088e88343132447381a111e9040e2648d3d115a359c43c81610aae13e42b340978992218c45b88b51a8e21ec118816109fa1c0c6628557117d00fe0068c15007e133c3008d031c5615ac23083870722116408184a9012e22645758afb099e0af425384f7080a2a5c1aa800d004606ec0d68c5107a20d2c7e38a9a880b3ecc5708e20812f0c647158d03099e0034011911102f639bc6598096820738ac1c3800d1a0611842678c15057a1ca420285111a8a2a6c0818af911223f4c57f904315fa1d9476b4103820614941aa87550a7a3ecc3768a968a4b040c5698ae9151e344c37341038e9a223a01fc103007e10d62838746807f040c21a8afb020610d4292803f0c06140c2bd85810a060d540068023037606b462883d106962a6c1e5821d096210047eb460395b215ec49987d6807f2b4c6ab8a8f0a0606b401f89b30db916065498a99134500fe0d68d570a2634bc282855111c22bb47d4803e8a4b00340818435182a226227dc21f0c0510d6006802309ae04ac88890611d6215ac2038235047212344924103801a3054081843509f64424336873b160a22643b28add059a10bc54d862289f7003460a8ad711222be45488ae515ee410c0d884fd07a613041e88e1b0aae35b457f4435801a135c2c0856b00aa0e5421a4103801a305419a85810f7a14943a683550eaa13ec2ee87650c76187c03181030af640cc36b825703322b643ebcae1134514965698d5715d22a3c44783590af626cc5788ce90c3e14923dec05100191d960d881b315191d5656d8d29152916060068023057a135c095911120c215ac11a8239091a116415c8581097a10dc13045819e0a0f942c0474d911a225c37688768b9713243638c350462301c2e58cb48e8f00341ca860c8e772c1427c8b0a8de742b404d466d95c62c022d1c00d004600ac26784178b46105a300c00d004600ac267839519ca366420387468bfb140c2808bc4861b0c3459845efa1a22cda166cd21001a124c22283930ad60bcc16683cc854f05f4153456b801a008c2b54435886a1cea2efcbdb179e1d2c5ec45d38a0605d22dfc00d00461bca2b5c56b05e9168e0118d708ad7101c200800d0b460bca04bc097008905ce11881728abf031c4e441cb8aae072a233c3db0ad50fee2ab8a6687f30af41fd84a10abd05d60ba8bbe868b184c82742d785ae0d141fc83ce801b00342338445072601641e683cf01f60404200840704be0d8c74944678532119c08b45779fe2406430044db89ee12962228059218510b606389b88743288c1a0c0c713590bb62a9880e801b0034530800d03e7031c4f141cb8aa22f0a0dfce53092638ea0d1ce53072611140958c77079a101c1a090211cb105e621684ec82eb140459a40fd8436399c07e41138bfa177a012c4fb0a062c62006c00d004a248201fc5ef11c500960068dc6803f05d44c58553130d003600687650e6e00360068335003e43943b5889f05d9007e0068025028600fc6d1822904320a5411f8113056e418c27b8755115e07cc00f41139b4608a410c82950972050c15e823f0566418c80e82492072358c2c181bf0a5615dc25f8031146e16fc1d0403f804a00340bc84bb002e00fc65e81410c26068c3aa88af002e14240df8e9720a2044c81d41a38396068c54141cb98ea068e25d8cc90ba612920bcc0251b220cd40bc84ff1fb2031c50141798346136c0bc8a8307661b1c2d08617039628f226dc1a318ea136c2df86178a12) (ReplayFast.packedGroup 6 0x35d2077c0a700c212fc0068023005219ac2bd82e912662a6c21788b30d8e095c12f82650c3e03bc15b81d102ee2c1472b85f91eb235620bbc7651f262b72030c029001a008c03040a7801a008c01484d700c3443c20b4035801a008c014866b05ae0b5418783e307be10ac1cc870d0fb60bba014c029150600a463a4033818e00ae3688a048053003401182bd0052300401a8143145600d40a18d91001a008c15e8029180200cc267802b095e0bd425383f30dde029c31680510fbe10e407f83cd224a0f44132817705ee129c27b84c900c20ecc22541779cba13c483182b880c3129c27b810f0992112c17b85ca806706ec01a84c91b220fe410381ff0066072c0ba86bd181601843e08a5d131a3f04531406184622eb4406877113c500ce0ff81bb0052003415e802318020fe401a84c91b2222bc03083b30d8e1af43178c3518161a040bb88610eee00cc435417786aa05dc4d182cb07b629ca030c00d00460fe445781ff006a132403083f3079e3d342188d5f05de0e1c19e80c70d4207845fb40619b22003401182bd0052300401a823100c2031c0f089a31b7d07fe0dd8029040e00d40a18d910452368c10c822f052a08fc1248ebb07a208540ff87c1114a297210ac0290376368c01a81430452086414a823f04923aec1fc83d11e020cbc81c81a904ae08bc6c888af03fe28dc0cc861f099236fc1fe88a50f9907fe0638dbf114a1ed20bbc9930aa205da030c0c700c106ee00681bb005105de4d1898e80c321443a58856806b003401182bd005230040308a2b006a0032030cd91001a008c15e802918020184267802b0c0212bc44982f5094e1bbc27b848d02ee029c34583a100a21f7c21c8a9b079a44941e8825703fe217c50e8355042907fe00681ff06aa031c01189a7042b33b419c8d19070e334a0ffc0c71091029e1f283ee80c30034014803500c2081c51180a7079e11141a040a783fe0d02030c029001a008c01a82bd18020fe46c888af00c22a6c05380c7144a268c42f40a7935e268c4244061801a008c15e802918020fe4457803500a236441148da31a420864780829504ae0cbc11f9039056e09240d481ed1d760f841cc809f014e0c440cc86690c72018444c42079dce07fe2038401001a0e541668741088a3d541e641bb801e449a0bbc4af20ea05c46d3826f052e16ec27681eb0572089472240f18abe290204bd075047224b201ac02309ae41d4888826f1d9608e410a4029801a00a404b80350dde133c0068269191616fc07f82ea812f00340118096806b00a4006826b006a01fc0784035801a014c60a8035087503c613484690dae39a42508299077d025e44082f480ff003401184d703ce3bdc7c48207205d00d600684d70fa63bdc2b5823901fe05da014c0f1012e01fc01a80291af618042e984cf0992094c2ed88c10aae06ec2df8a888377133c06385bf140d03c604b807f0c0200d4014869709921fc459a815f115e14942b34097801a008c03f84cf05ea1bbc2468459080e00ac01a81430d5e178421b842f0c5a098413380f080ff00a401a857b03fe36440dd85d305ce01fc04b8a1b0aae068a04bc231012e26842ab8771158d0b9e01480350af607fc0dd85d309920b9c460855702550b9e014825386661f220ddc029006a15ec0ff8d910376132459a88af0fe223042ab89c51686146c51e41ff801a008c7b08c9b00323b9c3b0839283a7155c5c2407f80fe1e920ddc9990f9e2a8c28d8a0c8347285c04bc23109921d4466240359ad600d40068023099e0bd43779111047203fc04b417393c6031c5304131a092279a095ca03018e2a12087c4d3076503fe028843904be043c07f41218706293208fc9b50207031c51640f181de0adc8318f07093a315204bc4cf0046444411a82450572079474e408f9416031c4cb40359af600a40068023006a0e547b08493088a0e4c29f82f0806b00d4014857b1b22023c08180f11536040c33686c70d7a195409081310256025c512811f145104c60068023035a31446798af68257226c08f8894812f040c54d866d09321a8c346800d004610bc132825f01de0adc0f68097079e0f2c21880f707a242fc79683871e7a2bda04bc103153619b424c868d012e10e41e683d11e5a074a090c6bd0fba1f8c22d87a6820714046e940f18af636440478029001a008c0288db91a4200640788d21012e1efa078c00d00460f3c1e5864b07c212441cc80b5013a0a6407b86d6812f19b40068051004610042038871092202d404f809d05321b5c0f680f701e20adc0ff83cd00f608fc1e8834f042e331c10e855712362c0a047c00d0046135c8888239046a04ac203840100520af404784bd1b7204c472c82f3072238f421c83cd0032118c0e38121012a01ea047c00d0046135c8888239046a04ac6908c61007f3b2c2e84035954a00a40068b1b006a442416687f1007e068c3368ad915c223f456f403f89ee3eb456e4035946e15ec01a855705cd00d60148b1b0af61fc421688af167e26fc2608bf30c5e1b1a014c00d182a00fc04b86011c560e1c0148aa5155a285c01a855704a500d6264888515760d546f740299a06003423083f30632180460a80290206174c0dd80350aae2a140068d0308c2133c06385bf03c100d630084cf001a008c040803518a2023c5d9817314c100d643785cb006a))))) (q (q (q (ReplayFast.packedGroup 6 0x32346458057050e08e467e8f05037203e2143c269191a322c02b8e6919fa0a1c1164337894a143c51b41f3950a298419c8a8282370fec53240a78bf2347c0538f451d82135411e8ca509ae08741f9857b184a093c11685ad018e1ed41ea89f2814f029c2fc8d1f02360cdc2bd8c75032605d426381f3071634a4367861d0aae23ec7168828866f029c08d8d1f0af617e463a84c7032605d419b8b6117020ce62ab861c866f064c0ba8337177e155c2638293074a0fa432c4337898e3eec06384c713fe278c2a8856a8237029c2fc8d1f001a046c161847d094a111416684f70a0e0f348348ca907a20d3c16583d30d1a031c0d789fd1c4e280208dc0a70bf2347c006847d094a01642228507079a3a3483483472132384c080842f04ae2dfc5c083fd16f1029e2fc8d1f02363d1476084d5047a329410e8337014e135c1f98339058615ec64685fd184a05d4218824f045a16b421486a708750ce619c811a89af08f42ec821a8673347c7a284d5047a15ec612824f191a429c7608b1b205208b2053cd1f02363d1419b8e5109aa0034222884f216a17f473280a71a01046e63a85f91a3e131c1ff811b0af609741ff84c7115e1acc34c8e2703410976646846909ee180c353411b8c160ce459a811b0c2e2eca08dc5f91a3e15ec59a851304ba0ffc2638c8d1c9a2204234822f177e155c71385590d7e046c34c880d0dea135c5d643398bf2347c2bd82c307fe131c00684a5088a0b3427b850f079a41a419c8ca907a20d3c7af8cc70aae1fda1cbc881157d063600681770a0e063425983670006325c1cb85330ce9182e0f98d1f001a129402c84450a1e0f3483483471c262c6a301c431079e18067338e248bff003451f45f98bf2347c0068d94837306e468045fd879e0f3420f884f1e8a08f4612857507e117e668f85f3801a294a1fec55707f9177610d85dd042d17be2a98a6a8803156c20044e189c232d22f0c3f320e1177610e8257199d0c4e2fe8313167113f62ee850109fa29fa2eeca3d09f228d22edc5db09fe23122edc8130a021faa2e9c947019624622e5c0c910b516fe0ec81a9205d16de6a48b54861f1a3c34d830e8b470b046fd45658d7a2fdc7c88c0b0d421d2428c835b106d146e60785650a3500960128b1509fa2d7a2cdc3350a0617ba2c0c5530c39157e02c855e8ae716b42be8ffd1ac515ae281861c84d712b4135455f8a0e43c22acc4f705d114fe40982ff16cd14961608fe486bb11147298ee71aaa1d5c72a41b586ba06d2271c4d109c5146e5e485dc89d70b843f882ff16350d8e02a8362897b0f3c25e83cc86c7111469083c9216a0e3c1b1834685cb0b9451b44e38582351226fcbc5171a2ec48858a6689af05ec1d044cf9646131c59c44c1898e2f9225ec3f307a243fa203c407171512c6174880a893b00347718376884312dc1f38f0b1aa60d0c7e482cf1ac60a2421082b30b7a43ea23dc3430ff615b2230cc731d1d116e2618c810c5110ee59883d50fd510de63a83be886b13f41d2442f898e2dfa216cd8d173d10a62618b3e882f131c5a54407898e2ef2202c1ad11bd10062ac8b8687fb06bc613844887f31fa47478b2487d3140469743bf898e2a0a0bac8af02e900fe06480cb132900261df803f00110efe2688d45007e3af21d9c4c709862f521d2c1af0d9100fe11c8235007d0e861ff90051e110e662688c6282f305e427743959e020ae21c1c4b707050e4e1f6912e87233ffc4e343858a9e413a1c1c3e9059d0c7e24785b1063e3fda1a5c2fd05fe20221a0c10118ce03ea19cc01d223d0bce02b800d05e50cce214859a8647154c17441e783ce11a46468c8b205e128411c860b1ded0c6602b8269191639a4275430f85fa434c80d42f38a1e0bca184cd35013509ae00a8cbd07be09ac1e7844106ee0c161b9909484d710241358d1a85eb11041cd418d82ee0632179c4450c1a3bcc7a442f1899a13ba0c6cddb1dc2063429983a285df1684635869b18650bae2a3849085d30bfc86b42e78042429a16bc2cb05c60d3c1c3834685ab36ec1a342cd888a0f341e7841f082611dc1c24287850e03e2162d0b506c50af67828216852b133415f850718a509be265850a84d70c6c37d426188121e0a10accc30435081e1e3841308f603ea0ffc4b7091e0c7c2d98ff683d3111478541a3899a12b4008832318060fac01685b1060905de1b38aab0f1a05da053c04f014d016e55d81a300b506ee25882230b6e0f842c141a38bc6375c5678501154905de1468dda80c30bf4030410f89321a6434682c480c3018408d40ef987e2fbc714405b99ee2aec54b8ac100b62aca038c3871951016e22283cf07e60f341e8805b0bfe03bc0878ac502ee2ab455280711e7505de6418928821f016422283cf079a029c7099125068e097c23b8e931cc903be6b78053088a0f3c1f983cd07a2320c5564053888a0f341e7841f00b20f8c7098052814f0da400a82d103d230b203fc4d9094d01c634c8cd880c337142254053871e0d1a01ac35b03ba13140d884e31f7e137c30c4029835a0662011cb370a022f0a006c00d0046438c0068023005200d42d1806100a61c9400b807f0611018601485a3001a018400b912680c301c4030802905ae05ca030c0350052029c03084bf01de15ec17488af021e0ecc3e488c10345043e118810f018e) (q (ReplayFast.packedGroup 6 0xac41e583f30806124405a80790dfe0d3c01781d90cbe184432e86a30c2a14fc1a582d98aa62d8a158c3ed06660fc209cc1c300261dac35f8cc517da056c308813903b2089415c80b3005e01da093c06f062e03cc089818f0872110425a836b00260b0460086af0ed6050c36b825701ea0a842478126854300348324127989e01f40d486d317e9044e0068d9300261dac03780f304ca12d410d823b045e0dac35781130da6209417486ad16e9044e18b80130ed601bc07982650432012425a821b05820a640808431043a08ec117836b0d5e064c36984990d8e1a643468113024e1824174880c824f126435181271e7a0b6486b872b16fe010c4e5411383260b042ef82e102262ffc6c8418f80260b04600876b079a3dac7ab8e3d08c610747be807c81e70c5c024806f00261dac0068141044a08840c781c3057204f40598077040204340178fcb1ed603cc17a80a0805f04340248079005e0dec1e683ad04cf03cc050418f8026050411083170092003403786af0ed6050c1588299206609940c7821b020204f4753822f04760a74218806b06d602841c382670da612643518f3d17121ab4402426783260b0436984990d8e1a6435182df1e7a044e1a5860880ff144403f402f9eaa1bfc017871080df004c3b584bb197a1bf40a083df044a088403783ff06e61b44133821b054210fc6b284a1022510fe37e843f1ac20c8461c43ff802612ec0a08221044a32f41ef876b1ec613a418282670bee3584896872c86e701bc0098143089a1cda1a4c04312b108c64b98043130501be1a4806f0976004c0a0822504420d2436882c1180a162c2748193073e32f4357876b06e6183c27f86bf181225d44c48bed130e248c1498c0704620ffc27044ff83260e7c25d8141043a32f41e8876b0c1e1af460486b10ae211dc2f38971008625fa23bc98b008625e21a4c14309fe01d418bc013028609760068027186101d600984bb028208841128cbd07be1bf403a82b9038602cc7188317040209743c1909908ee028203ac013097605041588da51c620a6402484bb002632f41ef903304ca1bec03580750692097405083af05a51bee14c8265088231b237ac0c714fd1bbe416855710551b4e369802a89ff13fc009876b13fe13fc009876b0dcf031c54046dd8aa2154c417460f803e0bbc0e544ff80261dac25d8cbd032613a40a084ff073e08741e886af0c1e00ac35e86b10ae2280c2f389f88c1f004c0c984e909fe1dac30786d3818e1712307c013097605042748193073e087465e83d10d5e1af43588571018e2a142f38a7886e708ec0dc84090c1e0dcc37d46d18572070c15346cf8aa2154c5d3458b801a004c3b586af097632f41e88141043a13a436789dd13b21d9c2c546cf801a004c3b586af097632f41e88141043a13a40638a5914aa29442f3858b8aa63c442c546cd8bce3db436646c984ca086a1c8c00d07211abe26586a7801a364a34bc00f030a43ac64440e9801e0614644900b1d0e188c65b824d01d11a2e70a883a8d07005c3e846818006394233ac4450979168e28384930b4519b6639873c8c170bf4305466b92a6154c4a745d98c3a176232ccb210aa62c72325c5110c1918be30e89368c530fcc6834623827a3a1c65b803c8c3328c430e89168c2f0d4c73a86870d121a4c350907d1aa20cea1d4c3a921d22c5227ec4fd1fda02447ee8a308c1b0b042984487836e04f4100819e88e7121c23784728c170bfc3f64609986a2d742e68cd7180a1fe2301d0f70fe916a634686a30bdd02462d4871d1bc2024475445fd83ba26022fcca3101c62ce22f7c3551ae6422a2ecc93d12760d4c08745cd962a16844a245a99bc23aa47558f0c8b3b30244af444d89760de40e68ea71d2231640e2818e85530724226414789963c0c0a3822f03b20aa22cdcb3b0aa62cda2b5c8cd0aa623222b0cbaf0aa62ec22acc5ef14d915060b0812d1bf230aa0d2c1af034a095c8a0821a8a6725ac2a9896e8a0723043ce44ff8a223b7a24ec371063632ba22cc78f02ca23b2217c4c909962cb218fc4cd063d0dde00a849c84d7003413542a582de0a9212ec00d06ed0786053871a8397072c12e41b98372085a015c1e1005510b62178b56883b003474640238b36008a1b4d07512590b461b482d087eb003483443d7877e294a1d9c3b308590e262468458814f049c05343578aa61672180c4950ac109667dc86a30bce14042a98931183e3cf42e6825906ae0e2430440e786020f5c1fa85a901ce107226bce490da6148a219c43318d50d860bb82c1096e0f9c78584a706c21e342a088731aa5134e27f861c85df140c1c582ee88fb3c641ff83031a9511d60068ab288af029c6bd442987fe1a9a089c9db02250ff64b0855712c50fee11a82bc87ab18bc5f943d3856e1a0a1c0c9830aae261219cc55707d1029e19c80a712410ce60538dc6866f00344ab42ed85da204a12ecbc10aa62f12127c48f1abe0e041c141f3818e2782019c4d3006506e61e58e8108e9029e0dc8d1f0af6029c2fc81f31e8a3b0426a823d194a135c612821d07e6093c3e483d5045a16b453841f39fde0efc12e81f2850f298c1f38a4084bb0efc7f784a50a0e2a0c5428a790aae0e920dcc0a7037208f46468a368373347c2fc80a7066e0efc51b8a6103720fcc12e41b9879e11041e5845704d2) (ReplayFast.packedGroup 6 0x50411082a9053209945c7805101c60ec4079c4cb01e6031c30c40e3895e0504110807902160aa4132802505322e3c2ae80bd062e014421881750996183c07184990b3a142c351901f129902f6257810b001a40f41f684cd05520ae40e4800f01ea152427682f10b620cac24683b51de213d203cc55d09960e7c05e864b00f2003c08183b109321a643468b1b05d201f4099c35b0fdd040e265813909321a34351813305d217bc08183db0f5904ce2658b79170203845b0410389321a8c3468c950bde12c203cc4af02820874325839f0aba132c0858025028605f408183d1079a0f2c22e813300f20f6c07941038aba0ec41cf84af219a169408181491c2a1a5c644818500f2082c70b90d682070e7c24c868d020505f632580bd073e1574265810b004a050c0be83d1079a0f2c22e81330c1e142c48783db129905f62578141043a132c09c817d13f2031c53c417da1b601bc5c041398aa615445f4410385d226d47c38102817b0e7c01282c10a2214c405e800f027205f2089c113114105f6265885511721c5c3c441398aa6154448040bd858214442988025073e15740858143017a0f441e683cb08ba04cc07188aa8267110425781410442042c00680512066104c36b82b9091e03dc0bf906d073604f463280a0817b12bc0a0821d004a02f442a411390961c5c3be410d848a08fc72182b703a9042e1128f0081eb04cc0bf8394817b157416085110a6202f418b40e389960094307850b107d02f622082c10aba00942888531095e0504110839f20d60a846af80bd11621a5a05ec55d09961b4c05e806f227d02f645f87170f1d028e456806f115102464618043119501de23990b480eb005c25d82c10a0e196c65c84a7038a139c745406f8aa6179c27c8f1280d7154c366403787b6154c663402f8a020c8a013cb810aa62df2012c1430026012c0138025097632f437e814107be0894110802f0da20a64132810108820c8461c8490805f004c12e801309760504110822500ea3d8c18286fb06ed009e02580131c9a09a47598e0d191a06f4243829d05710096009876b005e00dc00682c1004e301405e842f062e0ec4218844508820a846af842500d6009425a8ea70902056c0c08225021a1b44132821b045e331427e8ff300460c4c071830c804b0ec4006842f004a0e7c24c868d00de2c8c4db810b165501be006842f0bb203d2017c73704da35b42238dbd0a0a3d547ab86c4804f004c61880370ed600340a18027005e0244753815b00ee10bc1d8806f1fe628bc87c8b2c80df004c3b5814318620034013802f00ee0c5c22082a1006e0ec42178ea702b6024403784fd0bb60ea4051831280ef12041128ea720c607340068091002630c41f6818f05620b8415c84411d3e0dd405980770736099a017c03700261dac006802f085e0c5c2228441073e0a841d884990d1a01bc59189b716562c4c085cda1164d01be0a1801318620034013803700f612bc0378225028101ee35f862b00f626d43f38a2d1f562c5a037c04b02720a648198265043608bc14e8112805f00dc009876b028630c40068027207a0fb40e1818f05c2111421c82b1069e0dec117848f016a3d3437f83f3021600bc09c81d90cce01bc0a5865d0d321a3403e83f882931fcc30187f70fde405435e410d96262c7c5168b1d1b5a2c5a07acb310bf22cda012cb13163e2c540128a2d085224da079c9b9138a27042c0890480fb0b2c1e88d6909d501ee30590d680f30e7c0068b13162a1964317406f962626d458b87e7117628b201bc0130ed600dc648804f00de11147298f6b02820db4086822100fa40cc0e1406f802612ec1688cbc806f1abc009876b001a0b0403780f3180a012c65184831ed610c42238441017a0a846af842500d601ec7538481039a056c0be8181006e089415c807904ca0d3c10d822f0292197461a86990d4618540e580f509be140436340f5a1d2331203dc0f300261dac03782c1180a120c7b58441017a0a846af842500d6003424784470d5e050c1b5837b04b21b5c12f80f500f6088410b8031045e04d212cc36b001a099410d822f026a1b4c285413592ae3d3c21f406b8096402c0c28c89044201140e1806b206502f6009876b058230142418f6b0096003481e906b07da070c64482590432089436882b9026a02f403c83290089096612f80f5057202f437f40e786d6252c48c8907128a25244a789530ed219ac1ff85e70d7e1ae4382835101ce096203dc1c3057202f403d443f930626043a589728653357c19442d985b22d9a1ffc66b17ed03ce58680f287e30bbc5b2850a8273004c257814104423a82079c01301e612bc0a0822504423a8409c83ed84761b221dcc8010aa6200a1b9c7bb0aa61eda199c7cd0aa61f2a09cc013028609740248299032640cc13286fb043608bc14e817502710c5e1e68f57083904e6009876b00de0a8407986af0da6044a093c5510815044e24784af00260034662815b027a01ac1cd80a081e70b04006806f0d5e004c3b58317180203cc25a8113031e10c421c8127207a070c158822f05c20d3c62783b9091e1bfc7a6802f0b2e076409c814b0cba1a8c30a8b8a85c301f4388810b01660ae2158c21b1d8603d43e141398226049c81e81c300de0c5c079849b031e10e42208431096a0dac02486af00261dac73e822f0272))) (q (ReplayFast.packedGroup 6 0x183c2fe82148133042c01284bb002e32f4749814104420f8c3b584cb001a02643c183711ff606a40e482652066086c028822f0ede04d204cc10b004a12ec00b8cbd1d260504110821d07be0f4400680e9040e095c1328051039238c40ad80ef046101de0a182c1001a00d401184bb00fe0e7c2bb84bb002e32f41ef876b0c5a0504110810b004a3a4c1f184cb00ee0f3c3c1843106360b4c1a783b709e6056c0bf82b905320994819814700a219745f6860f0d4644ac30a8bb280ef12ec00b81410442042c0128cbd1d260f7c00683f301d2104c12b8265195a0ae4169817f05ee38c430d8ec6806b008c25d8017028208843b58cbd02160fb415c8035055207240e28ffb0e020dc4250807708bd00d601184bb002e32f4215809902ea0b0428884a71dbe00d204cc10b0976005c0a0822107da0ae465e83e3053e0c741308320806b042c25d8017028208841f682b903ee08740128cbd1d260f8c3b582c3006a16643c183a7043a0f4401a822f042603a41e78431013211ac07a80bd050e031c4f240bd81c2031c4fa80bd13f5038653d8a73017b0d6466b8c4b0c2902662658099017a04c403789e1020a202a05ec4cb017a038408289f1020627f2082c0c70dea29bc081c5530d59038626580e106b206c430a90af0d3e1a740ed8bed0c621b0466b8f0300be018c29089f702c6041462340e9801a0f1c89280d980a203f204cc4cb01d20364063809910b50366436806f10e900d61e8821b0372095c1f9803508d603d40818165060634346f386bb0d2a03645fc8fa314f5040e4fa80c714e503d63db80c70f9500d62658035026201bc0f98a5e81d3234403788d8806b132c01a80bd01d203cc0b283031bce431c35d855301b229fa079c9f1018e29ba074c0e11f4619943498d0d1b05039e0638a76817b132c05e80e58f8e031c3d940bd81c203d43dd4035899600d405e806b227502f647688751176216a04cc06b10a500d63c3806f0f1d008e012800d006a008c166810b094a141c6b18445079e01ec6d182290b2a324a011c02305c901f64dd80c7146500ee79a90da806f28e406389c08047042c00682c1028600dc0118da3097208a410c82651b2205d401d84d90afe01fc206852b065e40e201dc10b004a3484088814300fa0264114821904ca1dac00184b91b4640ac085800d065e08fc1f7810d20720adc80e85b5037614bc0f6820709e60f3c01d80f70135026611484cb0062257a03ec229099600c408580251a4204440a182290432099412b876b000612e46d1902b02160034197823f07de043481c82b7203a16d40dd81a90a5e07b4103819909e60f3c334803b086203dc351809b211620fa011c037004a00d40118b7d09962eec03e84990d1a1a8c2f788f680fb2f9c2ab8be4806f0fb481e8035021600946c8803700f6368c114822f00fa072481c815b1e06197461a868d0d460c3c5d685ef11d101f625c82c11ac614446498593094d01ee37389fe80f327940638a62806f042c1f6903d057212bc0bf8037045216b40c18f29207100de30680bd0a2100d6265810b004a00342ae8079006a1294222849300b213dc28383cf079a3dac892901107e63d547498e3d04ae219407d8347070e0e8c04c82e3190e1a4434a869b0d261a64166800f18162fe461a86bf207a39f42a9822f1e06116403e8b4706163e5c5a1403580f21574265802502ea039401a83b1006e2c6a01ac07901ca05d401a84b50996042c81e83ed0572072415380e900f503960ba80791b2203942a9812a806f435c17e89bb114e2d0c5988355006d039626580250932142c34686a301ca003c70a90d705fa039a072c4990d461a3417490d705fa0d2c2f78784806b01e401a855d073e132c08f80e901ca003c70a80f281d3154c0d040358aba01e41cf84cb004a00d40748113001e385430784990a161a3435181028227157426586d301c903a601a855d00f20e7c265802507e203a40078e1512a6252c41a80e1128903a607480e38aba049a01ac079073e132c01280e3006a1264285868d0d4603940078e1502071594073c68b0bde256a072c4990d1a0ba486b82fd06961ec46d08818806b038c81e906b00f20e7c012855301ca003c70a80e702062ec45dc803512c5040e26582ef1229039e26588d905de210a072c5530aba0dfc006832d01ce039437a89fc81cb0d6c081834b1026279c53380e50e7d040e30b837301eb031c3e640e791ea1e3c30b88d881c740f4835802506fe01e42ae800d01c6003c19680e90aa60b641dc8b7716f622fc4e88a4d060603941ac873e81c7161c2ae839f0996038c35e8bf70d8e142c3608bf901d2385407385cd106a254c372894a81d3132c1cf86bf0c5603c44e580e9024203843fe8a451f562732074c77f109a3eac43140e38aa60482051c0c7149901e62ae84cb0216009400684af00f21294222849300b213dc28383cf079a3dac892901107e6107c1e88f551d2638f412b80fb068e0e1c1d1809905c603a434886950d261a641958c0b17f23fdc7238217043a038c051830b09320b2434282ff0265038e03e85530d7d01f647d8fa317b901e62ae84cb004a01e40ba80bd01c6003c07a83b10226126458d86990d1a0ba403e83550fd503d60ba84cb0272126434686a31b220ba43c485ef1019038e2ae8079017a05d4257810b004a) (q (ReplayFast.packedGroup 6 0x39203fc0231af6132c0d2807f130626041f581e080ff008c6bd81af0996069409c87990ec625d2012c027004a01fc0784147835e30a203fc0231af6253403f85b7004635ec4a6839100ff1c0c26582ef00fe163c5b8407f89960bbc0a38b6a804b009c01285f1121200d4357850a806b008c6bd8703092a00c410e807f21fa01dc2a9803480ff077424a8c3d0e0630a40d687810ec615aa012c02700fe00920c1c0231af61c0c0c04025804a09bc695414789960e2c21940258996008c6bd8703028e061400a8181006208740c18c29019206bc5d48bcb096600920c1c9ef01d2060c4f341858996008c6bd8703030200c410e8c29035a172c47241819e4625ba0a3c0231af61c0c2ad8553030200540a38185018e01045b6802514b506164ef8099030712dc01241818ab6132c0118d7b028e00c410e817d880a30a20a3c55b121501fe03f814704de05f487e84cb004635ec46084cb0d8e19540118d7b1302243c3ce8e012192247a0bec0231af6132c1d2890c828f01fc26581470a16049a0a3c07f0996142c03f814682c70dc43fd4147804635ec26583e91062031c419407f8996008c6bd870300fe049c1778bbe824f008c6bd8703130901fe26580231af61c0c2ab855300fe0bbc01881dd043a30f45dd87d10ec6058c408407f804635ec381807f0fa21d8c0b18982816306bc65885dc80ff3d9426589e505de2442019c4cb0d7e33143498bed02b6184405881d905ee306a013cd1f0066009c6c88f0b07ce12dc095870300fe0d840bb84a1084207fc23d407f8e06064c6a98f0b21fa1d8c0a1807f08de2aac25b83e70046050c6908f37091e357c211824f03760e6c1c1857d0a5a0a3c27990330312416c10086d701ee028203fcd531e1611bc25b83e70582136403f8fc9094e14a46708d5f0825049646685571195038655a8557156d00ce01382c100660384095870302fa04ac38180e1028d038e20580e303a500ce013803281b321141f48994817f1b3c5d28557174500ce0958033004615ec05f4033806634ec02e87c9018e34b205cc6dd0ddd00ce0958d3b004615ec7fa80b90066171446040b98f9202e406381270ee902fe01985c51182132485140338066230406380d88173031c1b94027804e3cbc05f805300aa0b040928c05202241ac00dc01b00aa348422283ed224a0f2412f838f09220ae41a380b9076a027c1008044824b0d8c0924027817e014c0c0812b058230142f18733004d060605f805300461ccc6bd85e3028d02fe011857b017d05fe381812b804635ea05fc0bf1b2104960118d7b024a1ccc45c81ad025637b20becc05004f009c5c083e91171051e01388c10ffd02fe05f8763028e058e00a8f0b1aa60f9c25b816301c9059606387c482c7354c0118409080635ec6c781ad07ce04e4690849106e2338418d8dbe828f40a46dc40bf817e005400880231af6363c0938147018e2a040a4c5531509051e4ff80f38aa6280a05fc0f3017e008c6bd8143009230bc1bc8c971aba109c13583ed0662206c05a8fcb0a8606a41238e68817f385407984b3197a0f7c1f180bf093a098424841278d5e051a061c0c311f502fe0118d7b0cce02fc093814791820fa441441278cce008c6bd88551182031c3bb40bf824e008c6bd81ad027229c406380bf13e904e60b0900f025734446754127804621bc06380bf10ad03ce0c985111dbe38540118d7b024e04aa072c4310ae60fcc09a82570baa161410e8139199e03940a3824b01e5051e6678497210642dc06f88e68273008c0a1805b02721de477587d48273008c09c8eeb133e285455888bb158504e6011884710fa217445d8882826b086c10c8595044e358c2be413386e6031c19941258046050c092412b825604cc26284cb172104ce46080e48257199c1d24127892a049c2a9812b17a6208c53f8b9b17720c0c22d412b8aa6008c0d785dd017e08bc8078a76824f049c4fd80c714f5049e0d785dd045e403c6f6815f103904960ad849f19ce357c84e40bf8aa6031c4fb87bb13ba269405f8303060104860648bc6823f11141e482c4822716bc1f0857c821b339c0ad8866820b0fcc092410389063daa07ac2211d7e085a077c2290432368c25c857f10b217ec245910c81db123c07640e98aaa156c50340e18992132c5ac40db8996275a06cc4c9073902f603e809993de154c4f6407d818e1562011c991004627ac063802314d1009626580db19b1008e012810b00fa008c13489771cd20a6484c82b9036e40bc772811680fb09b46b684471b7a449474980d88047008c3534035806a276203bc9dd00d7031c52c4035818e2952011c0230976005c65e83e3006a111402c8e13079e0b4c01bccab068d00d601180170ed600d403580770216009425d8cbd1d2605d40a08221043a0f8c1e880bd00fa00dc02181d680ef12ec00b8141044232f41f183ed03923fec1b8826108bd01ae01a80230976005c0a0821d197a0f443b584cb00d62cdc59d806f166501ae01b81a100d60e3201ac023006a01dc0ba84bb002e0504110810b004a32f474983e3013202f6154849d04ca03a43c140998216009425d8017197a3a4c0a0822107c61dac2658099017a1e0c1b88ffb03520724132903304360144117876f130102f601280170ed6042c25d8cbd1d260f7c0a084cb001a03a4103821300a2) (ReplayFast.packedGroup 6 0x4fc00f81cf01ca0ba422583db0f2104e60728145126a061410d845720ea085c0a88337012e39ec586866b12921e4c26190c70bc204e20c2c0e5066e051449a8097130208bc11e81851292246437b8950830b25cc0728145126a003404b8b0d047a007c0e786bf0d260cdc35e8c0b13020bf473189031e12244a04bc45702ea025c6d14145828a06140118d7b001a25540b08143125e060a0c2c145004635ec0068143125e06144a48161030506160118d7b1fc225ca0a2c0e500aa00340a289388307008c6bd8181991a266c6454135896e354c1f3839704d204d20bed0fd096e354c55583e71f920a3c64682691ee105d60728b0d028e05ce49a80550781051e0778456828b03940118d7b00aa24dc7f0893a81df368c1148f01052e08f411c80ef054a1812076d07502de00740768e02827f2fac09bc137053605ac7b3413992a20394586895312920c0c149891882672c344c24127a0ea429c11e8f451ece40ac10d813702a62faa090c4c300c30394030411fa1aa1c6208dc70307ed040e1268251027d04061a680a681f7004477183651805039607284f708d103c61608c9e807f00fc07884a513dd03c601f80c7094a29b2072c0e509b6347a076cf811d8a03b465d40e9896a41d40e48e0281cb05d406ccb0d1a3d035e17384568197079c22b40c98fca176c02a87f6818705840af8820817b008c54f8703165d02c6221800d079e390420f8413090a11e204ccfb11f1e2bca03ecd25161101b62a98aa680ab00c44c8800d18f9013e01184dc808b16a424c4031803617c400d89d7018e17ca012c65707b9006e00d8031004a0114012812b003600c402784cb057e230402a8c05110e0afc602881680ab178c265805507d200fc5e6404f8996025424c40458996126404a850b1a55006e012812b0062006c03e8045009e01b2038c39300e101b67f085e30996111404a84bd19b20bdc1c084450b46047c654871512e5013e02282bf180a1ce47f0804f0046132c0c9814306c6168c7298445092602541e783cd097a10741fa866907a20f8417b90990df60d1c1038101069e01b412b82cb0142419c0ec81ed040a056c0ca84ef0e6101161618045088a040a022c2bf180a178c22284bd05fe04ca00dc025025600c42f1801b008a132c04c809500650266265809919b220fa04cc4cb012b1a3434c8059088a0f3c1e683f307a20b5a00dc0950066006c02ac99111bd00ce334865319e1009e2ab88f880370b0c02a9011004e1ce47f080950cd200cc166844520ce3cbc33a912502b641ac17b82570036339c0148784812b009c346803300fb178c022c07d018e0324534403380aa0b0c69082cd088a0f341e483d1071e3cc416540278bc6132c16180450066009c34c8059017900ce329866919b233c401940458bc6009c05880550bc6132c16180c30132056c02a82c3088a19d41e68f6b05ee10ac71e8463008a0d1c04a80fa81871a6405ec445079e3dac1f98e3d05a902c62f1813302be026434c868d20fa3d0c1e2815f0bc6026434c907d07e63b9c05e40998ca63bf40614031806205ca03fc0c70235010646c855711ad00d65de8557177d00ce4208553108500c6012812b099600d402086c70b4201fc01889eb0196243c26588c10e06036401987a28063132c35e8c210d8e168424c8639006a0324063803112d221a4265807f118200cc3d7407f89961af461081448083009409580350e06010403ec9eb0ab6280a020c0250256032463e80358e7234a426582ef058200d442a890f180a1ed201ac035018e132c1778920806b01041608035180a031c3e4404182be0bfc06b90670d220b246e2907c806b34a46e54031835a0d5403180d1025d009e01380e90131009e064807c804b009c0128031008200d403f87330a1501fe0118d7b0e062d6c2ad8b55138e031c2ff4041804e0094018803504de009c0128031006a008c6bd870300fe157c0588295004635ec381859f00822da2058c40116de155c5b8407f804635ec0588b78806b250c2e9855f0996008c6bd81930286252c0d780350892195461a812f1b82087466d8610806b008c6bd894b035e132c38189530326050c335855712a200d44a484ab0ae616b426691311b820f941f08c250812061c11784910f2637b41928ed0806b008c6bd816109960692018c025004e01fc01a85f104de132c0ee80231af600c410e8c23024203941b781850ab605f2072c703004603c40728c290192205471a858c8243008c6bd80b1899602c2078c70301ca010409040e593fa156c4f44035804635ec38180e5006a0d740c690b71a1e2fe43578bf681cb008c6bd84cb0a16132c018821d03ba1c0c61184a50a0e0d740a38c29035a1e1c3b188f50aa623c203fc95700fe060c07280f10996008c6bd83e91182049c09c836f06ce300c3b94139907a38d43cd41278996008c6bd8cc1107e38d40f040e581ca03c426580231af61af41f48c210a8225c41b7883a81cb008c26580e501e3008c6bd87030302008c6bd87030ab6155c299896d1fd603c44b3836f111220e460640f19fd6008c6bd8513035e3b6c0c3896503461e5a03fc127004635ec381807f031a03c426580231af60d741f4883c81e3008c26580e5874a35ea03fc0231af61c0c2a98557031a008c6bd870300fe25f44bf8d531e161d8c87e83e7096e)))) (q (q (ReplayFast.packedGroup 6 0x3f242f280c3043a0f34218846f0d0643f4018800d04ae104c6af82cf069e01dc0c587070d46063a03bc5c10aae03840929083165901ce04480cf01b900261f383cd0186089c10e843107961a0c01885c1096e003400480730916357c21182cf0afa0d3c23285fb06c214b46bd839709e6056c03b80c91a7e063a064cafb00aa2c8a03bc0c307ce0f3487e822708ba2aac01885c100e6357c24584b70796108c2be85fb20663c14167852d09e60804237800d08ca0d84247839b20521f443b6809f003e0e5c15d8d45097e00241058afb00aa2cd2039c00900ee0f9c13383cc809f013c03940c387ce0f341e584b70b0a160c10c82170712108c43985d5049216540b185bc80e71d8c00687ab018601cc004c68320520022061c763001a1eac87e87750d061e9401890290f62130c06190a701961ee419c87a881871a0c3b187a50f6200343d584c30f4e083c02a81810f51013e00689d70d0640a402780730013115c1cc800880e70f9c1e683cb08de003403b8073082501de3418763096e078c2d6814480e70f9c1e6807701860f2c23783f30fa22aac25b9029001a123c6af840308460e6c167807d0b0615f41a780730a5a40cc27986d70eda03dc04e801f034a278a061c3e7079a0f2c23790fd0062170425b800d0ae6104c245824e80ef00c42e0817706c2030c25081fe809f0f9c1e583f30d0612dc6bd80df13e500c625b83e7001a013c01881e90ec63c2c1e590fd0d060fcc23780d7082634846af8423049e0b3c2be85291af61d7403b882901be27dc02781e921fa00c434183e701ae12dc1e58f0b08de003420984231abe0b3c690824f00ee15f4294875d1af60fcc06f80e680ef003403b40c3896e0f9c23d8360806300c4140804f87ce35b2018c0231a4e00345d080c3009e00c41f38cef1051030e25b83e706c2097434d83cd0686354c87682ce809f013c01884cb02861d8c06181810191013e01880230ec61f62018c04f04c2057c0184267801a3cdc1e5403187ce0f2c1e683f304ba1a6c76382f718760d3c018834306c100c612e86a507ce0f34218800d0062099c0c78b3a84cf132c0c0426182be132c25b83e700aa354c1f980df03022d0a12ec763009e20a461a86550996057c207425983c21f9a0c3c12d025e061c02a815f0efa06cc3f742518a1e14241bf407d9fea01f2126c65503410266333809882b3056422b424ba05e393481384ee822b110408a8c6c81cb03942a0405581ca0152022c0e5008900ce07280328037039400d424781ca13ea018c0e5006102460728090848b0394336423181ca118201dc0e5007508ae072861c80530394014422981ca0a4a087c0e5021d085607290d6841703947dd420581ca436a0fbc0e511e507ce07290cc83db039438b41e781ca23720f0c0e51181077607285668087039402141db81ca10420ebc0e50af107560728daa83a7039471341cf81ca3c620e6c0e50ca107160728bf4838703947da41bd81ca3e420ddc0e51b9d06e60728cc6836f039460e41a581ca304a0d1c0e50a3d068607286c6833f0394361419b81ca1af20ccc0e517ed065e0728c70832b0394290418f81ca0cea0c6c0e50679062e07285ce831303940cb41879f2a06bc84f418587aa0c3a0c1c0e505d102ae07281b11f6a0b2c344863517f2367c67d81971f4602ac20a82910e2504de09b8c04825303942658128826f0b0468f409381260a8a026c225045201345f58137043505d624785bb1cc105ce07284c308f9054611481711b4e390c44e818a827f368c15282390c0904ce0728498824f039435f401f961a00341608075003e1334093898102ea12ac2d68fe5184a15cc89883c70c01049e0728075003e049c49a8055127e157403a801f024e24d40118319024f115c026c171024d007e0998075003e025c49a8023009a0c62099c0e500ea007c0b980978246115a026c0e5003e2c3400681750456025c6bd89351fea04fc0a8804d026625741fe88370d7a06cc6108e2f025d04ce072801f0ec604fc04b8935001a3fd409986bd17ee302c350894d0a3225ea099c18302650136072801f045635ec04b8935001a05d47fa8b0d009a09a410c86d7043a41540cf81a9025e30841c086bc8307155c4c1415185e605d209fc1751102149200fc13f003e24d20a2c3e71aa63c2c18d857d071218fa09fc075001a115c83a809709a205c400284af02f204e47308d5f07760cac8128e31047207246d741399a2e38e42dd401f961a003409c801f027e03940118d7b12b227543ca413f81ca2c3409c801f004635ec2658502827303940118d7b001a3fd4281800d02ea3fd40118d7b161a0c1c3d085570f3d01d603a8935004635ec48f8075126a0034497818301ca01d449a80231af60154006892f161a05d449d8941120a26040b085530c9901d658684571cf601d426a823d184901d622b8139002e12ec0a0821d197a0f4404b8981001a01d4072834912a901d607284570272005c25d8141197a0f4410e800d039e025c4c08b0d08ee01bc00f86bd00ea04fc17b8971197e32e41a7895b10fe14f203ac0e508ae04e400b84bb028232f41e8821d001a073c04b8981161a11dc037801f0d7a1afc349813f12e201d443f82de827f1ac4684819a82732c340068145126a115c83a809713020cdc0c2821704363b0c0a88139124e) (q (ReplayFast.packedGroup 6 0x5ac09d8e3100ea0c5c0758439009e0df425084f52222409c0aa4007821612d483a8007000200844278111206607240b5813c809b429c11e8f45009a016a081c00d01e7157c4e940e5801a101a070c00d1355036e6798655061d000e00180010149032e2448f3280cb08b4313403d82de004c00e82c119a2380c032803d020641aa05ec6f3014902160f281eb057101fe0108c0080d706b40c440578036003459184cf1666228c12287ea809700342d985751e7100fe159827d05063b64313401b810a002400d8057148d006e065807f0096006c01f8c8b191a087411780bd003e04d432a8c3500d502f605e80cb009600fc645821d191a08bc63d815b010a220429282270446015c00d802305823b9409b8bf120d640bc7ed81a9199a397c6f940bd819601fc025873900ae1f22042c08500ae2a02042c04b0aba032c03f80570e06008c6458c8d045e090c1168285205e07640a4812880ff015c2f9406b825e16fc0a54057818e038200dcdd70196008c6bd80bd101a006c5b0807f0109006e06d80cb00d63f8416180bd00ae01fc381821f07b603942a982ed0396158400d873511b231fc5dc40e580ae0f6c10f80cb00d63f8401f80230326077410a810d048e14540dc81f302b6057417b82f904f2114c2d281b500ba11a472688810a1213c437840db81e6015a05ec057007e032c0f085530e0604c2042c0cb00460b040088bf10109015e065870300fe2f0c01f802308d209a402b8c8b191a1424734821d045e2ed4495880f010a08b46178137022a0ab41428b6311aa094428681b306b607340cb85c30eb101fe065807f007e068432a80e5175a00245b0803f00fe032c03581dd042a056c17b888104d2322c6468e69043a089c0cb81a9049501fe06d870300fe032c381803f08d239341348c8b191a34841f690ef0a12174410e8227045e358c88a8c7b0226056c2488bad0a963bea051c137003d01ae6eb800d13a5012e09580ca807f1abc065401b819605fc00d803f1329006e06580231af605fc1e1801b014500fe06380da8037031c00d870314ce1c0c02a8a3d0a1e00fa00dc1370e06006c00f896e80371c0c025888b023601ac05e80c7003628f205ec055017901ae381806b099633fc06381c114fd04d61c5869b0d4a1acc6a8818c821b093463440ed83660354069812f1c6e3e7a070c75b01b7036c0df80f301c2032c00680ed0046268438189f313ae273c4f189ff1402133439a85d7095616b44fc83f30daa1e2c61240fb8b5a15cc8988393184a0fcc25e822f05ee043206dc1bf01f60384065800d01b6050c2ab800d13ae04d44e741438196008c4d08703140503ce00689d701c203cc4e741358f6a04d44f140f381e6032c07d800d01b61ed409a81bf13c504d611581f7121e04dc42a4125833630840d9835b040a04bc2b481ba81e7032c01189a10e0603ca07dc0e101f6032a08fc2ff023d03ee00680231342275c39c89ce81c3032c00680db004626843818009140627fc2a9819b184203843da815f1f5e079a070c0cb004626843818a03001227fc2a9800d01b6066435089d701da27cc160801118062fc41a7890f03aa278c07080fa81531eec3ba87b70f6602a43d640ed8196008c4d08161098a03b47178c7a81db03b40658023134205843818df9025a1954501855b0aa627ac4ff800d0012275c18789ce81db032c26280cb004626840cd8c2101c903ae244848f0541032e0658d6b06d208e4131821a8197032c6b54031806212bc0b884d102f240340ba8dae806312bc0188e83201a3982073c58909c9038621e8e71189100c60b684d10061037e00780ec81bb12a415440d780b63e22064d02b02a1030e256831e81770a2c2bd401b801a006a04fc02315f5025e09b80968113131c1d0408588ae0c62039c07303b501de711819a80eb184c78d83cc80e70084053405b8042115a027c53b0a6a0edc73540319d0613b2004c0310b82013c09a804f0012030c111822707ce0f2c01885c1096e3f242dc85fb034e05f2027c009009e0f9c1e680c3044e10c41e5846f0062170425b9029001a016c8538fc90b7217ec0bb83b30826357c167834f00e6031c5278a570aae06da039c3e70796002425b86830ec635ec1f98073018e013a039c7c901be29c202dc009018608741f383cb07e61a0c3b1800d00e602140bb807500ee016a03ac073010a003400480990416007c06183e7079a43f4113845d155640cc7828d21009e0f2c2378763205203ac044840309220dc405d8ce1051a0bdc03a40898012030c11383e7079a0f2c23780310b8212dc00682bb1f92136420984a71abe1194167407795f6015421d4075a0660f341e583f300ea027c04e81d901ee086c117865f1ad501d61e683cb08de01d408b81ef00ee0222042c00907ce030c11383cb0062170425b82bb1ac615f47e48591094e07a42884077819e03343a18721010a1d12039c1e907ce030c11383cb0062170425b800d0576032403b80731ac615f42c88c5e80e700340648009009e0f9c1e690fd0186089c22e821d079611bc34187630062170455590291a4240cc03b8587080611d407584911faa0dc4670828d077a035c117821b01ee147403a81ef00e5035e00680d700aa031c51040d7964a445456a407787ce0f3487e80c3044e117455590330dae00241f383cb096e) (ReplayFast.packedGroup 6 0x18840438107018e03440668233213605a433b85ab0832106c16e400b84f6002a008c27b03a6002e3848ed4800f0014884868101621dac22b4005800e001405e804d027e35ec004806901b200340058011000a02f4026813f1af601a406c80290abe2efc072803507d100a60088007000a02f402680d911f6234c47c85070aae138c03388e88023001405e804d027e001c6bd8069002234a46c74011800e001405e804d027e35ec06c800900d20034005c42d16fe2e0419c88b8800f157c05e804d000a03640a3802100910016002806900aa01344d880c7000a01340348055144d001606c86d300d20364006804500e60014003801101e6002c5c388bd01222aba005c00b098e001c039801101e635ec002804503360684610861f117201a400cd09b0d9600a2008c04500d2001402a89a900d2015450f4007800a01cc03480550abe001c0228aea800f0b04003845700323262002c08f00e6157c003808f000a01cc2af8075046a004478080b680d7056c03b4011811e157c039800500ea08d411682b50022036430982851cae09c42518213043a115c040800b1af60f8c1ef83d1001a0ecc2bb804500d2144c028877b022a03e489280d70922024c21881d9074e01ac07b80dd10aa066c08686b1035615c4229835f0d561aa432486410e1e042405685ed0e3e171c391406b80f611ac03c8dff00d501d602d801b042e3b0c10d9111016e09941e98074802300340478005076612cc039855f00d2002c00d8cbd07960f34000801700223ab40658f85086210e431f8d7b059e0d3c07e80b7056e418c11a825503a201d488840fd9e02087403d80f788d606b40cb407b81ba0664350861511a50016047800508ae0e64268805b222208d411c82b900f60874780407b811e0014039800b1af601a403d8d8f01bb037484d8c21033603d62638a0081bb06b408680c7077d0016259801720ea0012047c0730966003403e808f002e050465e84a307a201a402a821d003603d458380f70966005c65e83e307be0504112849d01ba12443c1826520de110407e40f780d2015458480431601023e034805500e622cc034805501b22c2c1f4808e80e701cc2748089017b01a402a8d6a8113379422b4073808a3642033c121001501160058121008a002c2638436808b019c2af80f709a212a40058183011203fc06c88fb0342002c0c1806901b201140398813017a35ea044c0670abe03dc034810301120fa40038d7a8207002c0c1855f01ee03fe04b82528113049c349819f0df2002c0c180670abe03dc26884a90f1221bc47c8f5302f608bc04440f780d2015400580d916162bec0c184d3008a007c44c806900aa04dc3f040678abe2eb40348055001603640fb8067161622540c184d301461f72033c1f70016019c0c188e908ae0b0409b81651a85019e03384b5001623ac42880bd03da1e12079c4b5017902d600d80b515b903a600d8b1a818b060c3f840bf80362b7205ec0e901be05bc00e81eb207d00162688171000a3f9c2938178816b01345a5406d80da2aa2059cb4d0aa62d22052c0a51641012e27982f1049236140258626814b155c58f409d969a155c5a5409b8fee155c3fa4085803622aa034c01b05c9002e00580550073003400d8b288017003407980e10072002c033c04f0321002e19a80e10072013422b805b00160126027806704be046c02481e507f60212024c049001a026c05280b505ea0fd2033c04f0092013400682191cd204542e881c701660e640f28c19073607d4089400b8582038402d803908ae01240058de5066a0134006831701d611041cd80bd1cd208d408d911b2222027425084d100ce01a205ec0bd01c2013402d80390582115c6f280eb062e10e422084911abe0cd4006839b0862013c06c80bf0092002c09c81c7018a07940428f01051203dc268908c81ef038401c8de5026e013400d800d0766153c0cc813309ea1a84346834f0c2a0fe458940c582aa37a424d84a109a201a603486b50a6d02f6070805b08ae003402680d9017e00e46bd8de50092056c83180bd010a053476140bd81d60c5c2208335001a0e6c05280f70432087403b8d9507ad00e601c80e0812310b41f4407581b201d47ba8e568073040c19a80d90036013c003805b00720adc1598235057a0744888821700ea40da01cc103066a001c22b805b05823264028804d016e0ad478082271d8603fc12f82850512087409c9125022a10c405e8039029e053404884a9211a05e46af82ea812300346bd80d9017e006c1d981a1036e19541a784f50a9e032c1e583d10122426c59440918122232201ccde921ba03142488e6f007219fc1c28154817b003406c80bf066a0e1c0c686a3017a0ecc09940bd801a0e6c2a38112816f001c22b805b00a2013c026800d057202140858219023642fc04d83f5041202dc22080bd00b6055424d84a1133a0e6a08dd09901ee1072085c00708ae016c085839900a2013406c8213224a045421c811b02aa126c250812b1bd20824108853708fe0024698412b81b200340fa839b01960eb41a283ca8237001c22b805b021601341098115009e006c0068c5708da08346f4839b0227036400680cb075a0f2c30984f482170144026821b2246425c10680bd1bd203dc1fa4007800e013e1328c5a800f001c06c80ef021612d483a804d0392))) (q (q (ReplayFast.packedGroup 6 0x4dc67c88068043001c1c8400f800e00345ab800d000e231c0068013009a0ecc0088007001e00145cc81b106b62c345d081471dae2e72007c013004200440038005001a01341d98b5717262e645cf88c706b62c345d08557086a08c46bd800f100d007600683cd079e449420e841f040e097c24281108027004402a800701c100460038038801f41d4002801b001e05bc0ce906b0c45001e03480070012004c0088055160d004600980111af600660118d6a802300140348013001a026400c8011033630840d78c6900aa26c200cc0551609004e00380130976005c0048011000a00340268141197a0ecc10e822507a2066c3588019018e2c34027816b1c6206a45408a8506ae29e200cc9f313fe010c5004013800e00240088069000a00346bd8089009a0ecc0cd819918422fe400c88f711de06bc6348854800f001c6c8401180d2001c0088013009a01545754013802201a4004801300aa01345834013802201a42a98055009a00ea008c01d0012004400e8009002500760038b7f0aae2c345c040138aa2155c5868be680232f942a98b0d17d1001e6df8011004a004c04280550986001c0138353021e2c3400e402780aa2bec586804d0986010403040078022004c0428055000e4424090801d913223ec0268026800f021402a84c31132115c003814711f623dc0178789011a037a003c04d000d004e01a8013004a007400d889d1af63f8456e889d1af63f8400d82fd0986115c09b803d06a638740238687016a1fc435b8f5f02ce039a01ec01b0fd626e40c28a30803b004c17e8025113a01546bd81af0dda036c57d8457009a04dc40887c10452048425e84471025004e0128013003a008c58382fd058201fc4c08121097a111426182fd186e2eea00ec4c31af6007422b813700c20074026801b007a04045a481af0dda036c407403d80360ec405c81af01b500767f08b06802700940098d7b003a00f47f0804915f500f600d8457009a04dc0908551007a059c06d8c79035e270a01ec0b90202204200ec2fd09860d4c61b8e1d008e154434683011fc2007409b87e1009a209a00ec0a71269004e012804505fa130c00e802500ae004c01e8a6102e601345de403d84fe04842a88553009a2fa2009c025008a0bf42618013003b30dc00f4013804a015c0228013101a09fc09085531051004e009801b003a05bc01e849b1bbe055c14e81f104060adc7c04057808a008c17e84c3126a30dc04f804984fe01241404045858201fc09b8023008a1f82024c5530241011626181830aa600ee5868280806b130c17e8445079a0f3c1e883f319090096002801b168a009402a8005160900965868005009a009417e8a7917b608a45ee4025800a2f3a008c2c3000a006c0058011004a35ec026803500762eac6948b3c8077002c002801b05fa2d14019c00b000a00cc6948699176e3c2452f403580ba00a600682cc804b002c0028011009a0174161801b001a2c340128b3d17a22f4c0e985a9059a2eaa012cb0d01de01340058005004a0c540904025809a00145f18be10aa20482008c011000a002c58240118016001400d802300aa35ec7f08b3c8017004402a81b100160d6c01a8ed7004a00a201ac01100aa06c4005835b000a130c01a83d107b20f6c1e683cb007639247d182570522086c02286350c721a2436c82c70a46065417c85e70bd207ec6a04045852206c42ae8d9f00c607e413981070c8619bc33c81df04b6020404180870b82179c73385f50ea60cfc3a7403b83620d6c33486630c721b046cf80630a46065420a85e90c8900d626180110362002c1ad82cb03861a2431a8bf90d72367c0318e491f46148c20a827b0522179c6994025804a0b2c0e186890c6a2fe435c8d9f00c639247d1852303f209ec148825b0cf619c429c81df0756021c66e8f16804b06c41ad856307b20f6c26b85230db21b6c31c861f00c63e8c1398024805300440d8835b00163b5c22481c5040a06ec31d861f07b20f6c2f480631c92009608382910cf9004601284310016006c2228011099600a460783db0622131c00d804d138500a600d800d099e013457d4011804a111c222843100160d6c00d80110052008c01a803b024a2a8201ac55d0036166c28d806c80532bec5858553036d00460128447088a002c2ae835b00ba001400d804d076206f401d81250022015c0918aa0804b0f34005835b07a20b2c34681cf000a0f3c05d801b169a02d42658fb88017002c034401180361114598400b86b60f0c0d8800b0022145c03182ff05f60be417e86330c6e18d431c863d0cd21b647248fa30a4606540d182750522113c0fd85450dbe1ba437586e10dc614e433786730c4a1984385862107ba17ac2e481d300aa06642d581df05b6035407680c7019e05a411982410556046408e808a8023002c1ad83c30022148c36c86db0d1a187c1638fa305f609cc01240118022034c397401184f606c41ad80351b3e004401481d6806b09ec1ad86350d1200d2008c27b06b6004401ac2c700530bec012c0d308a20092008c27b08a20d6c3448bf91f4617240de84150dd2191c0698106801706c41ad82cb03861a1c344868f0d1a1a4c31a8bf90d7219546cf805f00c639247d1852303fa0eac13d84550522004400585c900aa06f420a80ab188e1b7c37486eb0dc602bc33986470cc2) (ReplayFast.packedGroup 5 0x1c0c02a86a70996006c08f8014801b006c0068055166a003402a800100362c6c353800d00aa132c00d8005168a002c67f80a311550036008801b15ba00440008aeb00222bec00b8d7b000a00263768b048007006c160865919420292000c0050012005c6bd801b0022001c256800d0e06000c0004019887a410200ad1070fed000600486a7002e35ec00d8011001a000402a8703099608bc36b823f0762046c15b906304924294099812703c21a640108b350456007c00c80150039008600384ad0d4e124c0828ee6803b0014004801b0336308419a822b003e34ec0c387f3043e02a2006c2ad055e08ec0324001802200ec00384ad000a006c2e08001000703c4288878d000a001c06184ad01e208dc26690ef004a016477384450922045c2ca83410636236a000c007095a004400d86d7047e046c15b906304924294000878d09261d7c02c8ee7088a00dc27840018d4e00240088b070aa6003403e81330d322bec269893500a200640008015003a11c418480028033001c2568011000a3b8c65e83e300320c6c80b804b1c9e028200cc6a7000e00142a687830c5213ca00bc0190023001c0268011047208d400b845707320e52008c239046a001c026801708ae0e6415c86a71af6181c002801b043a089c1098139004e0c5c07580210046153413b8417076201dc0ad801109e60c9c150846f1e99009e0268235000e005c01384568047013411a8239000e005c22b83990572089c09c8213043a35ec3038005001a03ac01082770046038c216819b1842426c015806b002100ae04b808c80470014003804d01d6153418b86a700460044279809705ee0c9c046856d0065008e0ad817b025a193c610862b0046066c26384c101ea31e441340238056171460880b88043013411a8139000e005c22b839900b61344002802102f6008a013c75d004b001400d8053161a1442008c007000a00342a6801109e5008e09c8007000a008475c802301d63fda011c00d1abe0cac1d783bd1bd100865738178802f001c2688005001a12bc0918171019205e409c80311cc238c41dd80108027056411081528023357c195400fa04200b2003c00d000e004402a89ab00260034003800f00122e72009c007001e002400980170976050410e8cbd07a2003402683b30042010c5cf4021800a00345c88b9500de2c345cb401380220154003800d00422bd46bd8013009a0ecc21a4021800a00340038b988027004402a800f0012001c0068b9d15ea15440268b9e801f003c0098011000e0014006804d076600845c98b99173e2c345d08557033630843588023113a2e742b789d70b4e119a011c4571af6)) (q (ReplayFast.packedGroup 3 0x1fbc005877c80030004004805501d1003e00480550002006c58d80171af6000c0048703001a08ec00882370032000400d8055002a02cc00384cd0d4e001425585ad0ae603ec0078070802b1a9c26580950265003600b8001001201543538d7b0996000c008822f001a04a409981e1002a017404a801b0582351c6e04015800200a4001400d802e006c00480551af61c0c04e4009802235aa001c0010022000c6e6801100062bec00280171af6002405f4003801a000435380171af6001c002801b099601543818511002a000c12c40158e06015435384cb000e006c160801d002a1ce4650809a803b1a9c00d80c4802b) (ReplayFast.packedGroup 2 0x347c00380010436085c05e84d10025000635380171af6004400380050006002402a8703001a08dc11d8019001e000400a84ab0e7215cc1f283e1001641ac24880c10ba200fc15c40158002002400b8d7b0e06000c02a801b01660052005c0050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24190 : (runProg 6 (evenMask 217) (s24190,get4 s24190 0) p24190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h74 h75 h77 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s24190 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1232 96),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2217,(R Z3258 u119 119)⟩,⟨⟨Z300,Z6952,Z300,Z300⟩,⟨(R u96 Z1548 96),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2437 112),Z3617⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z7036,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1826,(R (R Z7619 u55 55) u119 119),Z1826,Z1826⟩,(R u49 Z2699 49),Z3866⟩,⟨⟨Z1029,(R (R Z7167 u55 55) u119 119),Z1029,Z1029⟩,⟨Z1974,(R (R Z7765 u55 55) u119 119),Z1974,Z1974⟩,(R Z2995 u121 121),Z6722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u89 Z1335 89),(R Z7323 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2273 112),Z3333⟩,⟨⟨Z350,Z6972,Z350,Z350⟩,⟨(R u96 Z1605 96),Z7504,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2511 113),Z3665⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1859,Z7651,Z1859,Z1859⟩,(R Z2757 u50 50),Z4761⟩,⟨⟨(R Z1090 u81 81),(R (R (R Z7211 u55 55) u74 74) u119 119),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z2027 u119 119),(R (R Z7793 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3049 u121 121),Z6747⟩⟩,⟨⟨⟨Z190,Z6898,Z190,Z190⟩,⟨Z1437,(R Z7354 u75 75),Z1437,Z1437⟩,(R u77 Z2334 77),Z3399⟩,⟨⟨Z398,Z7002,Z398,Z398⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7548 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2577 49),Z3769⟩,⟨⟨(R Z934 u81 81),Z7117,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1900,Z7675,Z1900,Z1900⟩,Z2852,Z5018⟩,⟨⟨Z1131,(R Z7235 u74 74),Z1131,Z1131⟩,⟨Z2079,Z7815,Z2079,Z2079⟩,Z3105,(R Z6771 u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6920 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1499 89),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2386 112),Z3515⟩,⟨⟨Z522,Z7019,Z522,Z522⟩,⟨(R (R Z1789 u3 3) u33 33),Z7576,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,Z2648,Z3827⟩,⟨⟨Z993,Z7150,Z993,Z993⟩,⟨Z1951,(R (R Z7744 u55 55) u119 119),Z1951,Z1951⟩,Z2950,Z5955⟩,⟨⟨Z1175,(R Z7267 u74 74),Z1175,Z1175⟩,⟨Z2165,Z7847,Z2165,Z2165⟩,(R Z3156 u121 121),(R (R Z6814 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1241 96),(R Z7292 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2227,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z320,Z6957,Z320,Z320⟩,⟨(R u96 Z1558 96),(R Z7396 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2474 112),Z3635⟩,⟨⟨(R Z695 u13 13),(R Z7044 u74 74),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1845,(R (R Z7628 u55 55) u119 119),Z1845,Z1845⟩,(R u113 Z2714 113),Z3873⟩,⟨⟨Z1036,Z7171,Z1036,Z1036⟩,⟨Z1988,Z7770,Z1988,Z1988⟩,Z3002,(R (R Z6727 u55 55) u119 119)⟩⟩,⟨⟨⟨Z141,(R (R Z6880 u55 55) u119 119),Z141,Z141⟩,⟨(R u89 Z1342 89),(R Z7329 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2280 112),Z3351⟩,⟨⟨Z354,Z6977,Z354,Z354⟩,⟨Z1624,Z7511,Z1624,Z1624⟩,(R u113 Z2549 113),Z3677⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7085,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1865,(R (R Z7656 u55 55) u119 119),Z1865,Z1865⟩,Z2768,Z4804⟩,⟨⟨Z1095,(R Z7217 u74 74),Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z7802,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3066,(R Z6752 u74 74)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6904 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),(R Z7359 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u77 Z2341 77),Z3458⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z7006,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7557 u55 55) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u49 Z2590 49),Z3793⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7131,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1920,(R (R Z7682 u55 55) u119 119),Z1920,Z1920⟩,Z2879,Z5228⟩,⟨⟨Z1138,(R Z7249 u74 74),Z1138,Z1138⟩,⟨(R Z2130 u121 121),Z7820,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3112,(R (R (R Z6775 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z286,(R Z6925 u75 75),Z286,Z286⟩,⟨(R u89 (R u77 Z1509 77) 89),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,(R u112 Z2390 112),Z3524⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z7023 u55 55) u119 119),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1799,Z7592,Z1799,Z1799⟩,Z2673,Z3831⟩,⟨⟨Z1012,(R (R Z7154 u55 55) u119 119),Z1012,Z1012⟩,⟨Z1957,Z7748,Z1957,Z1957⟩,Z2965,Z6129⟩,⟨⟨Z1188,(R Z7273 u74 74),Z1188,Z1188⟩,⟨Z2176,(R (R Z7851 u55 55) u119 119),Z2176,Z2176⟩,Z3176,Z6820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1247 96),(R Z7312 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2239 u75 75),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z333,Z6963,Z333,Z333⟩,⟨(R u32 Z1574 32),Z7493,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2487 112),Z3642⟩,⟨⟨(R Z723 u74 74),(R Z7050 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1850,Z7632,Z1850,Z1850⟩,(R Z2731 u119 119),Z3880⟩,⟨⟨Z1041,(R (R (R (R Z7184 u55 55) u74 74) u75 75) u119 119),Z1041,Z1041⟩,⟨Z2010,Z7782,Z2010,Z2010⟩,Z3033,(R Z6731 u74 74)⟩⟩,⟨⟨⟨Z161,(R Z6884 u74 74),Z161,Z161⟩,⟨Z1380,(R Z7335 u75 75),Z1380,Z1380⟩,Z2295,Z3372⟩,⟨⟨Z380,Z6993,Z380,Z380⟩,⟨(R u96 Z1645 96),Z7534,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2553 113),Z3726⟩,⟨⟨Z920,Z7101,Z920,Z920⟩,⟨Z1869,Z7661,Z1869,Z1869⟩,Z2776,Z4876⟩,⟨⟨Z1105,(R (R (R Z7223 u55 55) u74 74) u119 119),Z1105,Z1105⟩,⟨(R u112 Z2064 112),Z7807,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3086,(R Z6758 u74 74)⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z6911 u74 74),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1456 96),(R Z7365 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2361 48),Z3491⟩,⟨⟨(R u9 Z465 9),Z7011,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1760,Z7565,Z1760,Z1760⟩,(R u113 Z2605 113),Z3800⟩,⟨⟨(R Z983 u81 81),Z7135,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1927,Z7686,Z1927,Z1927⟩,(R u49 Z2895 49),Z5285⟩,⟨⟨Z1142,(R Z7256 u74 74),Z1142,Z1142⟩,⟨Z2136,Z7835,Z2136,Z2136⟩,Z3133,Z6796⟩⟩,⟨⟨⟨Z290,(R Z6929 u75 75),Z290,Z290⟩,⟨Z1519,(R (R (R Z7384 u55 55) u75 75) u119 119),Z1519,Z1519⟩,(R u112 Z2429 112),Z3540⟩,⟨⟨(R u77 Z647 77),Z7028,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1814,Z7596,Z1814,Z1814⟩,Z2678,Z3849⟩,⟨⟨Z1019,Z7158,Z1019,Z1019⟩,⟨Z1962,Z7753,Z1962,Z1962⟩,(R Z2971 u50 50),(R (R (R Z6280 u55 55) u75 75) u119 119)⟩,⟨⟨(R Z1198 u119 119),(R Z7278 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R Z2188 u74 74),Z3193,(R (R Z6825 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z6869,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7318 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2248 48),Z3320⟩,⟨⟨Z344,(R (R Z6967 u55 55) u119 119),Z344,Z344⟩,⟨(R u96 Z1601 96),Z7499,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3649⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7058 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1854,Z7647,Z1854,Z1854⟩,Z2744,Z4737⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7203 u74 74),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2021,(R (R Z7787 u55 55) u119 119),Z2021,Z2021⟩,Z3045,Z6742⟩⟩,⟨⟨⟨Z179,Z6894,Z179,Z179⟩,⟨(R u89 Z1397 89),(R Z7340 u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u77 Z2328 77),Z3378⟩,⟨⟨Z386,(R (R Z6997 u55 55) u119 119),Z386,Z386⟩,⟨(R u96 Z1658 96),Z7540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨(R Z930 u81 81),Z7109,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7665,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2784,Z4938⟩,⟨⟨Z1124,(R Z7230 u74 74),Z1124,Z1124⟩,⟨(R u112 Z2071 112),Z7811,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3099,(R Z6762 u74 74)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z6915 u74 74),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1481,(R Z7369 u75 75),Z1481,Z1481⟩,(R u112 Z2376 112),Z3500⟩,⟨⟨(R u9 Z515 9),Z7015,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1770,Z7572,Z1770,Z1770⟩,(R Z2626 u119 119),Z3816⟩,⟨⟨(R Z988 u81 81),Z7143,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1934,Z7739,Z1934,Z1934⟩,(R u49 Z2907 49),Z5480⟩,⟨⟨Z1148,(R Z7262 u74 74),Z1148,Z1148⟩,⟨Z2153,(R (R Z7843 u55 55) u119 119),Z2153,Z2153⟩,Z3147,Z6805⟩⟩,⟨⟨⟨Z296,Z6947,Z296,Z296⟩,⟨(R u32 Z1534 32),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2433 112),Z3589⟩,⟨⟨(R u77 (R Z665 u73 73) 77),(R (R Z7032 u55 55) u119 119),(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1819,Z7607,Z1819,Z1819⟩,(R u49 Z2686 49),Z3855⟩,⟨⟨Z1024,Z7162,Z1024,Z1024⟩,⟨Z1969,(R (R Z7759 u55 55) u119 119),Z1969,Z1969⟩,Z2990,Z6717⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2203,Z3207,Z6840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1235 96),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2218,(R Z3259 u119 119)⟩,⟨⟨Z308,Z6953,Z308,Z308⟩,⟨(R u96 Z1549 96),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2471 48),Z3620⟩,⟨⟨Z671,(R (R Z7037 u74 74) u75 75),Z671,Z671⟩,⟨Z1828,Z7622,Z1828,Z1828⟩,(R u49 Z2700 49),Z3868⟩,⟨⟨Z1030,(R (R Z7168 u55 55) u119 119),Z1030,Z1030⟩,⟨Z1975,Z7766,Z1975,Z1975⟩,(R Z2996 u121 121),Z6724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 Z1337 89),(R Z7324 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2274 112),Z3335⟩,⟨⟨Z351,Z6974,Z351,Z351⟩,⟨(R u96 Z1606 96),Z7506,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2513 113),Z3668⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7065 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,Z7652,Z1860,Z1860⟩,(R Z2759 u50 50),Z4767⟩,⟨⟨(R Z1091 u81 81),(R Z7213 u74 74),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2028 u119 119),Z7794,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3051 u121 121),(R (R Z6748 u74 74) u75 75)⟩⟩,⟨⟨⟨Z191,Z6900,Z191,Z191⟩,⟨(R u96 Z1440 96),(R Z7356 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2338,Z3451⟩,⟨⟨Z403,Z7003,Z403,Z403⟩,⟨Z1712,Z7552,Z1712,Z1712⟩,(R u49 Z2578 49),Z3771⟩,⟨⟨Z936,Z7128,Z936,Z936⟩,⟨Z1905,Z7677,Z1905,Z1905⟩,(R Z2864 u55 55),Z5066⟩,⟨⟨Z1133,(R Z7236 u74 74),Z1133,Z1133⟩,⟨Z2083,Z7816,Z2083,Z2083⟩,Z3106,(R Z6772 u75 75)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6922 u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1503 89),(R Z7374 u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2387 112),Z3517⟩,⟨⟨(R u9 Z525 9),Z7020,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R (R Z1791 u3 3) u33 33),Z7577,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R Z2651 u50 50),Z3828⟩,⟨⟨Z997,Z7151,Z997,Z997⟩,⟨Z1954,Z7745,Z1954,Z1954⟩,Z2952,Z6073⟩,⟨⟨Z1177,(R (R (R Z7268 u55 55) u74 74) u119 119),Z1177,Z1177⟩,⟨Z2167,Z7848,Z2167,Z2167⟩,(R Z3157 u121 121),Z6815⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6858,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u96 Z1242 96),(R Z7307 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2229,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6958,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),(R Z7397 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2477 112),Z3637⟩,⟨⟨(R u77 Z705 77),(R Z7046 u74 74),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1846,(R (R Z7629 u55 55) u119 119),Z1846,Z1846⟩,(R u113 Z2724 113),Z3874⟩,⟨⟨Z1038,Z7172,Z1038,Z1038⟩,⟨Z1990,(R (R Z7772 u55 55) u119 119),Z1990,Z1990⟩,Z3009,Z6728⟩⟩,⟨⟨⟨Z158,Z6881,Z158,Z158⟩,⟨Z1351,(R Z7331 u75 75),Z1351,Z1351⟩,(R u112 Z2281 112),Z3352⟩,⟨⟨Z365,(R (R Z6978 u55 55) u119 119),Z365,Z365⟩,⟨(R u32 Z1642 32),Z7525,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2550 113),Z3679⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7088,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,Z7657,Z1866,Z1866⟩,Z2769,Z4816⟩,⟨⟨Z1096,(R Z7218 u74 74),Z1096,Z1096⟩,⟨(R u48 Z2050 48),Z7803,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3073,(R Z6755 u74 74)⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R Z6905 u74 74),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1450 96),(R Z7360 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2342,Z3467⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z7007,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7561 u55 55) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2591 49),Z3794⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7132,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1922,(R (R Z7683 u55 55) u119 119),Z1922,Z1922⟩,Z2885,Z5248⟩,⟨⟨Z1139,(R Z7251 u74 74),Z1139,Z1139⟩,⟨(R (R Z2133 u73 73) u121 121),Z7826,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3115,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z287,(R Z6926 u75 75),Z287,Z287⟩,⟨(R u89 Z1510 89),(R Z7380 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2406 48),Z3525⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z7024,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1809,(R (R Z7593 u55 55) u119 119),Z1809,Z1809⟩,Z2675,Z3832⟩,⟨⟨Z1016,Z7155,Z1016,Z1016⟩,⟨Z1958,(R (R Z7750 u55 55) u119 119),Z1958,Z1958⟩,(R Z2967 u50 50),(R (R (R Z6218 u55 55) u74 74) u119 119)⟩,⟨⟨Z1191,(R (R (R Z7274 u55 55) u74 74) u119 119),Z1191,Z1191⟩,Z2179,Z3181,Z6821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 Z1281 89),(R Z7314 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2240 u75 75),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z334,Z6964,Z334,Z334⟩,⟨(R u32 Z1581 32),Z7495,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u49 Z2495 49),Z3644⟩,⟨⟨Z749,(R Z7051 u74 74),Z749,Z749⟩,⟨Z1851,Z7643,Z1851,Z1851⟩,Z2734,Z3881⟩,⟨⟨Z1042,(R (R Z7185 u74 74) u75 75),Z1042,Z1042⟩,⟨Z2014,(R (R Z7783 u55 55) u119 119),Z2014,Z2014⟩,Z3034,Z6738⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6885 u75 75),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1386 u25 25),(R Z7337 u75 75),(R Z1386 u25 25),(R Z1386 u25 25)⟩,Z2312,Z3373⟩,⟨⟨Z382,Z6994,Z382,Z382⟩,⟨(R u96 Z1648 96),(R (R Z7535 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨Z923,Z7102,Z923,Z923⟩,⟨Z1870,Z7662,Z1870,Z1870⟩,Z2781,Z4888⟩,⟨⟨Z1114,(R Z7226 u74 74),Z1114,Z1114⟩,⟨(R u112 Z2065 112),(R (R Z7808 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3092,(R Z6759 u74 74)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6912 u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1457 96),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3495⟩,⟨⟨(R u9 Z466 9),(R (R Z7012 u55 55) u119 119),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1761,Z7568,Z1761,Z1761⟩,(R u113 Z2615 113),Z3810⟩,⟨⟨(R Z984 u81 81),Z7136,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1930,Z7687,Z1930,Z1930⟩,(R u49 Z2898 49),Z5290⟩,⟨⟨Z1143,(R Z7257 u74 74),Z1143,Z1143⟩,⟨Z2144,Z7836,Z2144,Z2144⟩,Z3140,Z6800⟩⟩,⟨⟨⟨Z291,(R Z6930 u75 75),Z291,Z291⟩,⟨(R u32 Z1522 32),(R Z7385 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2430 112),Z3572⟩,⟨⟨(R u77 Z648 77),Z7029,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1815,Z7599,Z1815,Z1815⟩,Z2679,Z3850⟩,⟨⟨Z1021,(R (R Z7159 u55 55) u119 119),Z1021,Z1021⟩,⟨Z1963,Z7754,Z1963,Z1963⟩,Z2985,Z6713⟩,⟨⟨(R Z1199 u119 119),(R (R (R Z7279 u55 55) u74 74) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2189,Z3202,Z6826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6870 u55 55) u119 119),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7319 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2259 48),Z3322⟩,⟨⟨Z347,Z6968,Z347,Z347⟩,⟨(R u96 Z1602 96),Z7500,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2506 113),Z3651⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7059 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1856,(R (R Z7648 u55 55) u119 119),Z1856,Z1856⟩,Z2754,Z4743⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7205 u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z2024 u119 119),Z7790,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3046 u121 121),Z6743⟩⟩,⟨⟨⟨Z180,Z6895,Z180,Z180⟩,⟨(R u89 Z1399 89),(R Z7341 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u77 Z2330 77),Z3380⟩,⟨⟨Z389,Z6998,Z389,Z389⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7542 u55 55) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R Z931 u81 81),Z7112,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7666,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2785,Z4969⟩,⟨⟨Z1125,(R Z7232 u74 74),Z1125,Z1125⟩,⟨(R u112 Z2073 112),(R (R Z7812 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3101,(R Z6763 u74 74)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6916 u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z7370 u75 75),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u112 Z2377 112),Z3503⟩,⟨⟨(R u9 Z516 9),Z7016,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1771,Z7573,Z1771,Z1771⟩,Z2628,Z3817⟩,⟨⟨Z989,Z7146,Z989,Z989⟩,⟨Z1943,Z7740,Z1943,Z1943⟩,(R u49 Z2910 49),Z5559⟩,⟨⟨Z1159,(R Z7263 u74 74),Z1159,Z1159⟩,⟨Z2156,(R (R Z7844 u55 55) u119 119),Z2156,Z2156⟩,(R Z3152 u121 121),Z6808⟩⟩,⟨⟨⟨Z297,Z6949,Z297,Z297⟩,⟨(R u32 Z1535 32),(R Z7389 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2434 112),Z3594⟩,⟨⟨(R u77 (R Z666 u73 73) 77),(R (R Z7033 u55 55) u119 119),(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1820,(R (R Z7608 u55 55) u119 119),Z1820,Z1820⟩,(R u49 Z2687 49),Z3856⟩,⟨⟨Z1025,(R (R Z7163 u55 55) u119 119),Z1025,Z1025⟩,⟨Z1971,Z7762,Z1971,Z1971⟩,Z2991,Z6718⟩,⟨⟨(R u32 Z1210 32),(R Z7284 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2204,Z3208,Z6842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1236 96),(R Z7290 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2223,(R Z3261 u119 119)⟩,⟨⟨Z309,(R (R Z6955 u55 55) u119 119),Z309,Z309⟩,⟨(R u96 Z1556 96),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2472 112),Z3632⟩,⟨⟨Z688,(R Z7041 u74 74),Z688,Z688⟩,⟨Z1830,(R (R Z7623 u55 55) u119 119),Z1830,Z1830⟩,(R u113 Z2712 113),Z3869⟩,⟨⟨Z1031,(R (R Z7169 u55 55) u119 119),Z1031,Z1031⟩,⟨Z1976,Z7767,Z1976,Z1976⟩,(R Z2997 u121 121),Z6725⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6878 u55 55) u119 119),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 Z1338 89),(R Z7326 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2275 112),Z3337⟩,⟨⟨Z352,Z6975,Z352,Z352⟩,⟨(R u96 Z1607 96),(R (R Z7508 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2516 113),Z3670⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7066 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1863,Z7654,Z1863,Z1863⟩,Z2763,Z4777⟩,⟨⟨(R Z1093 u81 81),(R Z7214 u74 74),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z2029 u119 119),Z7795,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3052,(R Z6750 u74 74)⟩⟩,⟨⟨⟨Z192,(R (R Z6901 u74 74) u75 75),Z192,Z192⟩,⟨(R u96 Z1444 96),(R Z7357 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u77 Z2339 77),Z3455⟩,⟨⟨Z405,Z7004,Z405,Z405⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7553 u55 55) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2579 49),Z3773⟩,⟨⟨Z941,Z7129,Z941,Z941⟩,⟨Z1918,(R (R Z7678 u55 55) u119 119),Z1918,Z1918⟩,(R Z2865 u55 55),Z5165⟩,⟨⟨Z1134,(R Z7237 u74 74),Z1134,Z1134⟩,⟨Z2086,Z7817,Z2086,Z2086⟩,Z3107,(R Z6773 u75 75)⟩⟩,⟨⟨⟨Z276,(R Z6923 u75 75),Z276,Z276⟩,⟨(R u89 (R u77 Z1504 77) 89),(R Z7375 u75 75),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u112 Z2388 112),Z3519⟩,⟨⟨Z567,Z7021,Z567,Z567⟩,⟨Z1796,Z7589,Z1796,Z1796⟩,(R Z2652 u50 50),Z3829⟩,⟨⟨Z999,Z7152,Z999,Z999⟩,⟨Z1955,Z7746,Z1955,Z1955⟩,Z2956,Z6075⟩,⟨⟨Z1180,(R Z7269 u74 74),Z1180,Z1180⟩,⟨Z2168,(R (R Z7849 u55 55) u119 119),Z2168,Z2168⟩,Z3158,Z6817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6859 u55 55) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1244 96),(R Z7308 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2237 u75 75),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z329,Z6959,Z329,Z329⟩,⟨(R u96 Z1560 96),Z7489,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2478 112),Z3639⟩,⟨⟨(R u77 Z706 77),(R Z7048 u74 74),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1847,Z7630,Z1847,Z1847⟩,(R u113 Z2725 113),Z3875⟩,⟨⟨Z1039,(R (R Z7180 u74 74) u75 75),Z1039,Z1039⟩,⟨Z2004,Z7775,Z2004,Z2004⟩,Z3021,Z6729⟩⟩,⟨⟨⟨Z159,Z6882,Z159,Z159⟩,⟨(R Z1359 u74 74),(R Z7333 u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2285 112),Z3357⟩,⟨⟨Z377,Z6981,Z377,Z377⟩,⟨(R u96 Z1643 96),(R (R Z7527 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2551 113),Z3713⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7091 u55 55) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1867,Z7658,Z1867,Z1867⟩,Z2774,Z4819⟩,⟨⟨Z1101,(R Z7219 u74 74),Z1101,Z1101⟩,⟨(R u112 Z2058 112),(R (R Z7804 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3080,(R Z6756 u74 74)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6907 u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1451 96),(R Z7361 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2359 48),Z3488⟩,⟨⟨(R u9 Z460 9),Z7008,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1749,(R (R Z7562 u55 55) u119 119),Z1749,Z1749⟩,(R u113 Z2603 113),Z3797⟩,⟨⟨Z967,(R (R Z7133 u55 55) u119 119),Z967,Z967⟩,⟨Z1923,(R (R Z7684 u55 55) u119 119),Z1923,Z1923⟩,(R Z2890 u119 119),Z5271⟩,⟨⟨Z1140,(R Z7252 u74 74),Z1140,Z1140⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7829 u55 55) u119 119),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3126,(R Z6778 u75 75)⟩⟩,⟨⟨⟨Z288,(R Z6927 u75 75),Z288,Z288⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z7382 u75 75),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,(R u48 Z2411 48),Z3533⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z7026,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1812,Z7594,Z1812,Z1812⟩,Z2676,Z3842⟩,⟨⟨Z1017,Z7156,Z1017,Z1017⟩,⟨Z1959,Z7751,Z1959,Z1959⟩,(R Z2968 u50 50),(R (R (R Z6220 u55 55) u74 74) u119 119)⟩,⟨⟨(R Z1196 u119 119),(R Z7275 u74 74),(R Z1196 u119 119),(R Z1196 u119 119)⟩,(R Z2184 u74 74),Z3182,Z6823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7315 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R Z2241 u75 75),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z335,Z6965,Z335,Z335⟩,⟨(R u96 Z1599 96),Z7496,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u49 Z2496 49),Z3645⟩,⟨⟨(R u77 Z765 77),(R Z7052 u74 74),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1852,Z7644,Z1852,Z1852⟩,Z2742,Z3886⟩,⟨⟨(R Z1064 u17 17),(R (R Z7187 u74 74) u75 75),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2016,Z7784,Z2016,Z2016⟩,Z3035,Z6739⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6891,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1388 89),(R Z7338 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2326,Z3375⟩,⟨⟨Z383,Z6995,Z383,Z383⟩,⟨(R u96 Z1649 96),Z7537,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨Z924,(R (R Z7103 u55 55) u119 119),Z924,Z924⟩,⟨Z1871,(R (R Z7663 u55 55) u119 119),Z1871,Z1871⟩,Z2782,Z4923⟩,⟨⟨Z1119,(R Z7228 u74 74),Z1119,Z1119⟩,⟨(R u112 Z2067 112),Z7809,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3093,(R (R (R Z6760 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1463,(R Z7367 u75 75),Z1463,Z1463⟩,(R u48 Z2364 48),Z3496⟩,⟨⟨(R u9 Z469 9),Z7013,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1762,Z7569,Z1762,Z1762⟩,(R u113 Z2616 113),Z3811⟩,⟨⟨(R Z985 u81 81),Z7139,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1931,Z7734,Z1931,Z1931⟩,(R u49 Z2901 49),Z5330⟩,⟨⟨Z1145,(R Z7260 u74 74),Z1145,Z1145⟩,⟨Z2145,(R (R Z7838 u55 55) u119 119),Z2145,Z2145⟩,Z3141,Z6801⟩⟩,⟨⟨⟨Z293,(R Z6931 u75 75),Z293,Z293⟩,⟨(R u32 Z1523 32),(R Z7386 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2431 112),Z3585⟩,⟨⟨(R u77 Z654 77),Z7030,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1817,(R (R Z7601 u55 55) u119 119),Z1817,Z1817⟩,Z2680,Z3852⟩,⟨⟨Z1022,Z7160,Z1022,Z1022⟩,⟨Z1966,(R (R Z7755 u55 55) u119 119),Z1966,Z1966⟩,Z2988,(R Z6714 u74 74)⟩,⟨⟨(R Z1200 u119 119),(R Z7280 u74 74),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2198,Z3205,Z6827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6871,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z7320 u75 75),Z1307,Z1307⟩,Z2266,Z3326⟩,⟨⟨Z348,Z6969,Z348,Z348⟩,⟨(R u96 Z1603 96),Z7502,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2507 113),Z3661⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7061 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,Z7649,Z1857,Z1857⟩,(R Z2755 u50 50),Z4744⟩,⟨⟨Z1070,(R Z7209 u74 74),Z1070,Z1070⟩,⟨Z2025,(R (R Z7791 u55 55) u119 119),Z2025,Z2025⟩,(R Z3047 u121 121),(R (R Z6744 u55 55) u119 119)⟩⟩,⟨⟨⟨Z188,Z6896,Z188,Z188⟩,⟨(R u89 Z1401 89),(R Z7342 u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2332,Z3384⟩,⟨⟨Z391,Z6999,Z391,Z391⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7543,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2574,Z3765⟩,⟨⟨(R Z932 u81 81),Z7113,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7673,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2786,Z4971⟩,⟨⟨Z1127,(R Z7233 u74 74),Z1127,Z1127⟩,⟨(R u112 Z2074 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3103,(R Z6765 u75 75)⟩⟩,⟨⟨⟨Z247,(R Z6918 u75 75),Z247,Z247⟩,⟨(R u89 Z1497 89),(R Z7371 u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2378 112),Z3505⟩,⟨⟨Z518,Z7017,Z518,Z518⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7574 u55 55) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2645,Z3823⟩,⟨⟨Z990,Z7147,Z990,Z990⟩,⟨Z1948,Z7742,Z1948,Z1948⟩,Z2946,Z5666⟩,⟨⟨Z1160,(R Z7264 u74 74),Z1160,Z1160⟩,⟨Z2159,(R (R Z7845 u55 55) u119 119),Z2159,Z2159⟩,(R Z3153 u121 121),Z6812⟩⟩,⟨⟨⟨Z298,Z6950,Z298,Z298⟩,⟨(R u96 Z1546 96),(R Z7390 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2435 112),Z3595⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z7034,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1821,Z7609,Z1821,Z1821⟩,(R u49 Z2688 49),Z3857⟩,⟨⟨Z1027,Z7164,Z1027,Z1027⟩,⟨Z1972,(R (R Z7763 u55 55) u119 119),Z1972,Z1972⟩,(R Z2993 u121 121),Z6719⟩,⟨⟨(R u32 Z1221 32),(R Z7286 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2208,Z3210,Z6843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6852 u55 55) u119 119),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1238 96),(R Z7291 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2226,(R Z3262 u119 119)⟩,⟨⟨Z310,Z6956,Z310,Z310⟩,⟨(R u96 Z1557 96),(R Z7395 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2473 112),Z3633⟩,⟨⟨(R Z694 u13 13),(R Z7043 u74 74),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1834,(R (R Z7627 u55 55) u119 119),Z1834,Z1834⟩,(R u113 Z2713 113),Z3871⟩,⟨⟨Z1034,Z7170,Z1034,Z1034⟩,⟨Z1977,Z7768,Z1977,Z1977⟩,Z2999,Z6726⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z6879 u55 55) u119 119),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u89 Z1340 89),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2279 112),Z3339⟩,⟨⟨Z353,Z6976,Z353,Z353⟩,⟨(R u96 Z1608 96),Z7509,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3675⟩,⟨⟨Z883,(R Z7067 u75 75),Z883,Z883⟩,⟨Z1864,Z7655,Z1864,Z1864⟩,Z2764,Z4785⟩,⟨⟨(R Z1094 u81 81),(R Z7215 u74 74),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2030,Z7796,Z2030,Z2030⟩,Z3054,(R Z6751 u74 74)⟩⟩,⟨⟨⟨Z193,(R Z6903 u74 74),Z193,Z193⟩,⟨(R u96 Z1445 96),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u77 Z2340 77),Z3456⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7005 u55 55) u119 119),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7556,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u49 Z2589 49),Z3774⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z7130,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1919,Z7681,Z1919,Z1919⟩,Z2878,Z5205⟩,⟨⟨Z1137,(R Z7248 u74 74),Z1137,Z1137⟩,⟨Z2110,Z7818,Z2110,Z2110⟩,Z3109,(R Z6774 u75 75)⟩⟩,⟨⟨⟨Z285,(R Z6924 u75 75),Z285,Z285⟩,⟨(R u89 Z1505 89),(R Z7376 u75 75),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2389 112),Z3521⟩,⟨⟨Z569,Z7022,Z569,Z569⟩,⟨Z1798,Z7591,Z1798,Z1798⟩,Z2660,Z3830⟩,⟨⟨Z1005,Z7153,Z1005,Z1005⟩,⟨Z1956,Z7747,Z1956,Z1956⟩,Z2962,Z6089⟩,⟨⟨Z1186,(R Z7271 u74 74),Z1186,Z1186⟩,⟨Z2170,(R (R Z7850 u55 55) u119 119),Z2170,Z2170⟩,Z3163,Z6819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1245 96),(R Z7310 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2238 u75 75),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z330,Z6961,Z330,Z330⟩,⟨(R u96 Z1561 96),Z7491,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2481 112),Z3641⟩,⟨⟨(R u77 Z707 77),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1848,Z7631,Z1848,Z1848⟩,(R u113 Z2726 113),Z3878⟩,⟨⟨Z1040,(R (R Z7182 u74 74) u75 75),Z1040,Z1040⟩,⟨Z2007,(R (R Z7778 u55 55) u119 119),Z2007,Z2007⟩,Z3023,Z6730⟩⟩,⟨⟨⟨Z160,Z6883,Z160,Z160⟩,⟨Z1360,(R Z7334 u75 75),Z1360,Z1360⟩,(R u112 Z2286 112),Z3359⟩,⟨⟨Z378,Z6992,Z378,Z378⟩,⟨(R u96 Z1644 96),Z7529,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2552 113),Z3715⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7098,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1868,Z7659,Z1868,Z1868⟩,Z2775,Z4842⟩,⟨⟨Z1102,(R Z7221 u74 74),Z1102,Z1102⟩,⟨(R u112 Z2061 112),Z7805,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3081,(R Z6757 u74 74)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6910 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),(R Z7362 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2360 48),Z3489⟩,⟨⟨(R u9 Z463 9),Z7010,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1759,(R (R Z7563 u55 55) u119 119),Z1759,Z1759⟩,(R u113 Z2604 113),Z3799⟩,⟨⟨Z980,Z7134,Z980,Z980⟩,⟨Z1924,Z7685,Z1924,Z1924⟩,(R Z2891 u119 119),Z5283⟩,⟨⟨Z1141,(R (R (R Z7253 u55 55) u74 74) u119 119),Z1141,Z1141⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7833 u55 55) u119 119),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3130,Z6794⟩⟩,⟨⟨⟨Z289,(R (R (R Z6928 u55 55) u75 75) u119 119),Z289,Z289⟩,⟨(R u77 Z1512 77),(R Z7383 u75 75),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u112 Z2428 112),Z3536⟩,⟨⟨(R Z616 u75 75),(R (R Z7027 u55 55) u119 119),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1813,Z7595,Z1813,Z1813⟩,Z2677,Z3847⟩,⟨⟨Z1018,Z7157,Z1018,Z1018⟩,⟨Z1960,Z7752,Z1960,Z1960⟩,(R Z2970 u50 50),(R (R (R Z6278 u55 55) u75 75) u119 119)⟩,⟨⟨(R Z1197 u119 119),(R Z7277 u74 74),(R Z1197 u119 119),(R Z1197 u119 119)⟩,(R Z2185 u74 74),Z3189,Z6824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6865 u55 55) u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R (R Z7316 u55 55) u75 75) u119 119),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2243 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z336,Z6966,Z336,Z336⟩,⟨(R u96 Z1600 96),(R (R Z7497 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u49 Z2499 49),Z3647⟩,⟨⟨(R Z775 u75 75),(R Z7056 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1853,Z7646,Z1853,Z1853⟩,Z2743,Z4734⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7202 u74 74),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2018,Z7786,Z2018,Z2018⟩,Z3044,Z6741⟩⟩,⟨⟨⟨Z173,Z6893,Z173,Z173⟩,⟨(R u89 Z1390 89),(R (R (R Z7339 u55 55) u75 75) u119 119),(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2327,Z3376⟩,⟨⟨Z385,Z6996,Z385,Z385⟩,⟨(R u96 Z1652 96),Z7538,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨Z926,Z7108,Z926,Z926⟩,⟨Z1874,Z7664,Z1874,Z1874⟩,Z2783,Z4929⟩,⟨⟨Z1122,(R Z7229 u74 74),Z1122,Z1122⟩,⟨(R u112 Z2070 112),Z7810,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3094,(R Z6761 u74 74)⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R Z6914 u74 74),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1466,(R Z7368 u75 75),Z1466,Z1466⟩,(R u112 Z2375 112),Z3498⟩,⟨⟨Z475,Z7014,Z475,Z475⟩,⟨Z1763,Z7570,Z1763,Z1763⟩,(R u113 Z2617 113),Z3813⟩,⟨⟨(R Z986 u81 81),(R (R Z7141 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1932,(R (R Z7737 u55 55) u119 119),Z1932,Z1932⟩,(R u49 Z2904 49),Z5405⟩,⟨⟨Z1147,(R (R (R Z7261 u55 55) u74 74) u119 119),Z1147,Z1147⟩,⟨Z2152,Z7841,Z2152,Z2152⟩,Z3145,(R (R Z6802 u55 55) u119 119)⟩⟩,⟨⟨⟨Z294,Z6946,Z294,Z294⟩,⟨(R u32 Z1532 32),(R Z7387 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2432 112),Z3586⟩,⟨⟨(R u77 Z660 77),(R (R Z7031 u55 55) u119 119),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1818,Z7606,Z1818,Z1818⟩,Z2681,Z3854⟩,⟨⟨Z1023,Z7161,Z1023,Z1023⟩,⟨Z1968,Z7758,Z1968,Z1968⟩,Z2989,(R Z6715 u75 75)⟩,⟨⟨Z1201,(R Z7282 u74 74),Z1201,Z1201⟩,Z2199,Z3206,Z6828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6872,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z7322 u75 75),Z1327,Z1327⟩,(R u112 Z2269 112),Z3328⟩,⟨⟨Z349,Z6970,Z349,Z349⟩,⟨(R u96 Z1604 96),Z7503,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2509 113),Z3663⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7063 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,Z7650,Z1858,Z1858⟩,(R Z2756 u50 50),Z4757⟩,⟨⟨(R Z1089 u81 81),(R Z7210 u74 74),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z2026 u119 119),(R (R Z7792 u55 55) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3048 u121 121),Z6746⟩⟩,⟨⟨⟨Z189,(R (R Z6897 u55 55) u119 119),Z189,Z189⟩,⟨(R Z1411 u75 75),(R Z7353 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2333,Z3397⟩,⟨⟨Z392,Z7000,Z392,Z392⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2575,Z3767⟩,⟨⟨(R Z933 u81 81),(R (R Z7114 u55 55) u119 119),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1899,(R (R Z7674 u55 55) u119 119),Z1899,Z1899⟩,Z2840,Z5012⟩,⟨⟨Z1128,(R (R (R Z7234 u55 55) u74 74) u119 119),Z1128,Z1128⟩,⟨(R u112 Z2076 112),(R (R Z7814 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3104,(R Z6766 u75 75)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z6919 u75 75),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z7372 u75 75),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R u112 Z2385 112),Z3506⟩,⟨⟨Z519,(R (R Z7018 u55 55) u119 119),Z519,Z519⟩,⟨(R (R Z1788 u3 3) u33 33),Z7575,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z2647,Z3826⟩,⟨⟨Z992,(R (R Z7148 u55 55) u119 119),Z992,Z992⟩,⟨Z1950,Z7743,Z1950,Z1950⟩,Z2949,Z5953⟩,⟨⟨(R Z1173 u55 55),(R Z7265 u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2164,Z7846,Z2164,Z2164⟩,(R Z3154 u121 121),Z6813⟩⟩,⟨⟨⟨Z299,Z6951,Z299,Z299⟩,⟨(R u96 Z1547 96),(R Z7391 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2436 112),Z3613⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z7035,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1822,Z7611,Z1822,Z1822⟩,(R u49 Z2698 49),Z3860⟩,⟨⟨Z1028,Z7165,Z1028,Z1028⟩,⟨Z1973,(R (R Z7764 u55 55) u119 119),Z1973,Z1973⟩,(R Z2994 u121 121),Z6721⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2209,(R Z3236 u55 55),(R (R Z6844 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24190 ok24190)
