import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s15267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141297311465494) (lf 57349) (lf 57349)) (lf 12685058213) (lf 16107798700) (lf 6862900447727854010392)) (node (node (lf 24740957888517) (lf 9127215112) (lf 24740957888517) (lf 24740957888517)) (lf 516129) (lf 115457138711701987074490430) (lf 8855419025868775440412)) (node (node (lf 1237015) (lf 10067230742) (lf 1237015) (lf 1237015)) (lf 7583965257) (lf 3227955) (lf 9371873823335123632168)) (node (node (lf 29140078370853) (lf 7919747142) (lf 29140078370853) (lf 29140078370853)) (lf 1126020867820241098) (lf 3424633) (lf 9298140900131284402234))) (node (node (node (lf 11074084997) (lf 10804936742) (lf 11074084997) (lf 11074084997)) (lf 8120639541) (lf 8389566549) (lf 7526983236581629083676)) (node (node (lf 7527046286980976582788) (lf 76968364294156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 2105505) (lf 3260675) (lf 7527046288075924013086)) (node (node (lf 963870386017198226) (lf 11006165028) (lf 963870386017198226) (lf 963870386017198226)) (lf 1744981) (lf 3293511) (lf 7822239238048180518958)) (node (lf 1324087980348203014) (lf 1826911) (lf 3359103) (lf 9372026971011221946454))) (node (node (node (lf 22541666164741) (lf 17247879218) (lf 22541666164741) (lf 22541666164741)) (lf 16778772667) (lf 2039929) (lf 8043555121041219354652)) (node (node (lf 44531361898509) (lf 9224047654872394416142) (lf 44531361898509) (lf 44531361898509)) (lf 120410416455883) (lf 3457297) (lf 8043699237328807100446)) (node (node (lf 50031738707987) (lf 16778215462) (lf 50031738707987) (lf 50031738707987)) (lf 103367511432038939215052822) (lf 3375445) (lf 9371927869829187059758)) (node (lf 11611185293) (lf 17114587295) (lf 9297861653864642740240) (lf 725162012774154252))) (node (node (node (lf 5033271307) (lf 17247944774) (lf 5033271307) (lf 5033271307)) (lf 8523341883) (lf 138555311210682) (lf 8855274910680699322396)) (node (node (lf 5570453523) (lf 134149948997646) (lf 5570453523) (lf 5570453523)) (lf 61028197556295) (lf 3359007) (lf 9297942731852075089960)) (node (node (lf 86441664369572614550765582) (lf 966726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16711885013) (lf 3211631) (lf 8855392018564662329398)) (node (lf 3288703017) (lf 9445732885817342951584) (lf 9371765723749927010320) (lf 1157536164438687758)))) (node (node (node (node (lf 155659) (lf 17247387674) (lf 155659) (lf 155659)) (lf 30239992635415) (lf 69826572574767) (lf 9297915701458217795608)) (node (node (lf 95117487743115) (lf 9127706632) (lf 95117487743115) (lf 95117487743115)) (lf 1056817) (lf 2105473) (lf 9298239962830412316700)) (node (node (lf 47832447049751) (lf 11006148634) (lf 47832447049751) (lf 47832447049751)) (lf 14027432081) (lf 3391797) (lf 9371900844932887904296)) (node (lf 3557105701) (lf 8389369947) (lf 3219847) (lf 9298086864632337252424))) (node (node (node (lf 1006706695) (lf 2105382) (lf 1006706695) (lf 1006706695)) (lf 16711622837) (lf 139104933028053) (lf 8855148809891132719132)) (node (node (lf 43433863553039) (lf 90169349013516) (lf 43433863553039) (lf 43433863553039)) (lf 1468216364308684806) (lf 3350935) (lf 8043591150937750011934)) (node (node (lf 84628054252200188107210760) (lf 115459727441956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14564368595) (lf 3195211) (lf 9150422825756193669166)) (node (lf 10920724719606218145800) (lf 8523604055) (lf 3473791) (lf 141303619682337))) (node (node (node (lf 40134926082057) (lf 13557309514) (lf 40134926082057) (lf 40134926082057)) (lf 8389107771) (lf 1153058410180837560) (lf 7895990175650529263644)) (node (node (lf 82209907429036952849072136) (lf 90169483231246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 113263389532298) (lf 3277079) (lf 8855392005370522796062)) (node (node (lf 33537051025421) (lf 14093533234) (lf 33537051025421) (lf 33537051025421)) (lf 999917878962176150) (lf 3490133) (lf 9371765743541136310324)) (node (lf 3288719399) (lf 663585) (lf 7822131135164449013776) (lf 10805673996))) (node (node (node (lf 221195) (lf 141300801126474) (lf 221195) (lf 221195)) (lf 4228243487) (lf 14020102025499227619388) (lf 7896107269240841109532)) (node (node (lf 10537345171) (lf 9224281842053018107918) (lf 10537345171) (lf 10537345171)) (lf 100949364644900102929465358) (lf 3211559) (lf 8855256902879259574312)) (node (node (lf 999903581619609742) (lf 134153975529546) (lf 999903581619609742) (lf 999903581619609742)) (lf 67626072694859) (lf 3375473) (lf 9372026953419035902006)) (node (lf 7583703057) (lf 2039977) (lf 8855337954478412857360) (lf 141296774594574)))) (node (node (node (node (lf 1204363) (lf 111061479538714) (lf 1204363) (lf 1204363)) (lf 93696104730989123407757334) (lf 1648386740299874350) (lf 7822320290746845429784)) (node (node (lf 112711552835723) (lf 909801896486158344) (lf 112711552835723) (lf 112711552835723)) (lf 1564833) (lf 1056881) (lf 7379454321087469649950)) (node (node (lf 87421443301523) (lf 13556596762) (lf 87421443301523) (lf 87421443301523)) (lf 1522263958689046546) (lf 3408193) (lf 9298239969427482083368)) (node (lf 3557072901) (lf 6241820701) (lf 3342715) (lf 8855392031758801862734))) (node (node (node (lf 2617368583) (lf 10805428262) (lf 2617368583) (lf 2617368583)) (lf 8254873651) (lf 138555110105268) (lf 6715371533333206204444)) (node (node (lf 81605370723237347941498886) (lf 9395814412) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12101460473106039095304) (lf 3514795) (lf 7527109338470707314718)) (node (node (lf 32437673631771) (lf 409638) (lf 32437673631771) (lf 32437673631771)) (lf 16443482325) (lf 3342667) (lf 9298059828740921819182)) (node (lf 163831125229612) (lf 8523603999) (lf 7822104113566684741648) (lf 141296371286024))) (node (node (node (lf 756688309946753156) (lf 17248977012) (lf 756688309946753156) (lf 756688309946753156)) (lf 8389107757) (lf 68727731871803) (lf 8043591149838238384156)) (node (node (lf 7674638256168252850316) (lf 9529868302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12249052440094493458444) (lf 3424537) (lf 9298140884738121613342)) (node (node (lf 10478164998020239958028) (lf 16778215474) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 8120901719) (lf 3318163) (lf 8043618185729653817398)) (node (lf 7449468943) (lf 2105567) (lf 7600815242275805528080) (lf 725162012908371982))) (node (node (node (lf 13624254603) (lf 141304022384758) (lf 13624254603) (lf 13624254603)) (lf 12819325103) (lf 16980599029) (lf 8043699236229295472668)) (node (node (lf 12147990681) (lf 7453223278585886048278) (lf 12147990681) (lf 12147990681)) (lf 122059751022794) (lf 3326247) (lf 7600959370658021179432)) (node (node (lf 270365) (lf 134154512400466) (lf 270365) (lf 270365)) (lf 104576584825608357357895706) (lf 3482023) (lf 8043699252721969889338)) (node (lf 32439284441139) (lf 16711753897) (lf 9298113855443775946768) (lf 141297310810134)))) (node (node (node (node (lf 2483101701) (lf 17247944730) (lf 2483101701) (lf 2483101701)) (lf 3825655849) (lf 8389599349) (lf 6198817663272125448220)) (node (node (lf 6346382602072256233604) (lf 675616912469835788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1515681) (lf 2105585) (lf 8043537107742221467678)) (node (node (lf 118208171548823) (lf 966682) (lf 118208171548823) (lf 118208171548823)) (lf 120410953375891) (lf 3522881) (lf 8043618180232095678508)) (node (lf 98967590576260) (lf 14832853205) (lf 3441021) (lf 9298239993616737894484))) (node (node (node (lf 4765048839) (lf 141304022384678) (lf 4765048839) (lf 4765048839)) (lf 137451705696443) (lf 66528440148023) (lf 9297915703657241051164)) (node (node (lf 927837191354318991) (lf 9396207628) (lf 927837191354318991) (lf 927837191354318991)) (lf 1663051) (lf 3244303) (lf 9297996769550045495326)) (node (node (lf 50029859659795) (lf 14093533222) (lf 50029859659795) (lf 50029859659795)) (lf 48934106488855) (lf 3227987) (lf 9298113871936450363438)) (node (lf 1417261) (lf 14967070879) (lf 7822122127965194256400) (lf 88519813742600))) (node (node (node (lf 1138699) (lf 16778272890) (lf 1138699) (lf 1138699)) (lf 12685058221) (lf 1702429936633724986) (lf 9297978754052024352796)) (node (node (lf 3422740499) (lf 9530032142) (lf 3422740499) (lf 3422740499)) (lf 14832738445) (lf 3326235) (lf 6715398561528040243240)) (node (node (lf 17044242358287) (lf 13556596806) (lf 17044242358287) (lf 17044242358287)) (lf 8120901705) (lf 3473761) (lf 7822347328837284118582)) (node (lf 104465417232526) (lf 2105561) (lf 8855220860888101011472) (lf 17248141326))) (node (node (node (lf 15944059559941) (lf 82472499068936) (lf 15944059559941) (lf 15944059559941)) (lf 17114325167) (lf 69827243729007) (lf 7896161312436369653788)) (node (node (lf 810733705035399300) (lf 10066739222) (lf 810733705035399300) (lf 810733705035399300)) (lf 5436465229) (lf 3260715) (lf 7822347321140702724136)) (node (node (lf 1319069) (lf 966766) (lf 1319069) (lf 1319069)) (lf 138003407855819) (lf 3252619) (lf 8043735281518988918842)) (node (lf 1378133375436873746) (lf 16174915757) (lf 5829873772398985314328) (lf 909815645481811990))))) (node (node (node (node (node (lf 90117) (lf 10804838426) (lf 90117) (lf 90117)) (lf 16443154597) (lf 16913105068) (lf 8043492068447412797464)) (node (node (lf 42333143932933) (lf 9127378952) (lf 42333143932933) (lf 42333143932933)) (lf 466993) (lf 140204578693311) (lf 9150566931048665137180)) (node (node (lf 30238650343447) (lf 10067296278) (lf 30238650343447) (lf 30238650343447)) (lf 5436416017) (lf 3277107) (lf 7896161319033439420456)) (node (node (lf 24741763391493) (lf 137447141654598) (lf 24741763391493) (lf 24741763391493)) (lf 1126021967331868874) (lf 3449251) (lf 9371927876426256826426))) (node (node (node (lf 1155205) (lf 17247387686) (lf 1155205) (lf 1155205)) (lf 3825541145) (lf 8389566517) (lf 7822131141761518780444)) (node (node (lf 1171471) (lf 9395453964) (lf 1171471) (lf 1171471)) (lf 9445588753034933305504) (lf 3293443) (lf 8043555122140730982430)) (node (node (lf 963870386419851410) (lf 11006263332) (lf 963870386419851410) (lf 963870386419851410)) (lf 64327672045651) (lf 3342663) (lf 7600896323561772761134)) (node (lf 1384489) (lf 8523604059) (lf 3383707) (lf 9372026973210245202010))) (node (node (node (lf 22541666230281) (lf 10805493810) (lf 22541666230281) (lf 22541666230281)) (lf 4094124085) (lf 113643749955258445950812216) (lf 9297933718055750565916)) (node (node (lf 26939175854089) (lf 9529671694) (lf 26939175854089) (lf 26939175854089)) (lf 113813212455051) (lf 3490065) (lf 8855364983772758523934)) (node (node (lf 50031738707979) (lf 7382548518) (lf 50031738707979) (lf 50031738707979)) (lf 119311441748119) (lf 3391829) (lf 9298239972726016966702)) (node (lf 12684992653) (lf 778333) (lf 6198817656675055681552) (lf 1157507577001721868))) (node (node (node (lf 1812062219) (lf 141304022384710) (lf 1812062219) (lf 1812062219)) (lf 4228309039) (lf 139654822838458) (lf 9150422815860589019164)) (node (node (lf 1237139) (lf 9530425358) (lf 1237139) (lf 1237139)) (lf 43435743043599) (lf 3408159) (lf 9371729708147047514152)) (node (node (lf 122608365592719) (lf 16778215494) (lf 122608365592719) (lf 122608365592719)) (lf 1794139) (lf 3244399) (lf 9298113876334496874550)) (node (lf 3288702993) (lf 958501) (lf 8043618164838932889616) (lf 88520216395790)))) (node (node (node (node (lf 1161938600137375748) (lf 1318938) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 65424633258023) (lf 62129856700463) (lf 7600842268271616311320)) (node (node (lf 112709673787531) (lf 134149546344456) (lf 112709673787531) (lf 112709673787531)) (lf 96718788214909369626001440) (lf 1056895) (lf 9372026939125384740892)) (node (node (lf 84022336846697872777953286) (lf 311322) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14027399313) (lf 3359031) (lf 8855401018067335692328)) (node (lf 2751766533) (lf 6241869853) (lf 3244411) (lf 9298113886230101524552))) (node (node (node (lf 2617319431) (lf 17247551526) (lf 2617319431) (lf 2617319431)) (lf 1531963) (lf 139104933028021) (lf 9150296715071022415900)) (node (node (lf 43432789794827) (lf 9224110704167666089996) (lf 43432789794827) (lf 43432789794827)) (lf 1468220762355195910) (lf 3416479) (lf 7379517371482252951582)) (node (node (lf 10330573028833030774792) (lf 11006754852) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14832804051) (lf 3244363) (lf 9297996778346138517550)) (node (lf 11342749833) (lf 6376054815) (lf 3506559) (lf 725156514947497992))) (node (node (node (lf 92919001391241) (lf 14094180434) (lf 92919001391241) (lf 92919001391241)) (lf 4094074909) (lf 2056315) (lf 8855220867485170778140)) (node (node (lf 82209907429036952849055752) (lf 738668411596603406) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 119860459298954) (lf 3293463) (lf 9298113863140357341214)) (node (node (lf 51129237069837) (lf 901170) (lf 51129237069837) (lf 51129237069837)) (lf 122060287959190) (lf 3539285) (lf 8043618184630142189620)) (node (lf 26941189316623) (lf 106390194915959185433296928) (lf 8043492064049366286352) (lf 88520081850380))) (node (node (node (lf 5033385995) (lf 1157562556744679498) (lf 5033385995) (lf 5033385995)) (lf 8523341871) (lf 114852675792889672658288700) (lf 8855337961075482624028)) (node (node (lf 12147957907) (lf 1125977980356378638) (lf 12147957907) (lf 12147957907)) (lf 100949364644900102929432590) (lf 3227943) (lf 9297978760649094119464)) (node (node (lf 8191210140627843072142) (lf 13556957258) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 50033349713947) (lf 3408241) (lf 9372062982216054931510)) (node (lf 11879702701) (lf 1646761) (lf 9298059812248247402512) (lf 1157562552718147598)))) (node (node (node (node (lf 9799024772) (lf 141300800765978) (lf 9799024772) (lf 9799024772)) (lf 104465954168982) (lf 13577380161132323012656) (lf 9298059816646293913624)) (node (node (lf 112711552868493) (lf 74774173237256) (lf 112711552868493) (lf 112711552868493)) (lf 2105535) (lf 2105599) (lf 7600815249972386922526)) (node (node (lf 100615582834835) (lf 14093533210) (lf 100615582834835) (lf 100615582834835)) (lf 1522266157712302098) (lf 3440961) (lf 9372026945722454507560)) (node (lf 99517413531813) (lf 8389369933) (lf 3375485) (lf 9298239990318203011150))) (node (node (node (lf 4764852231) (lf 17247879206) (lf 4764852231) (lf 4764852231)) (lf 67623924949019) (lf 138554908508340) (lf 7600815248872875294748)) (node (node (lf 81605370723245044522893318) (lf 111060070252556) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1477229061658451976) (lf 3547567) (lf 8043618172535514284062)) (node (node (lf 50029859676187) (lf 4698030118) (lf 50029859676187) (lf 50029859676187)) (lf 1098999269854716114) (lf 3391821) (lf 8043708253324154880046)) (node (lf 163830319906826) (lf 14967070935) (lf 5829873768000938803216) (lf 88519813251080))) (node (node (node (lf 900803498022609028) (lf 966689) (lf 900803498022609028) (lf 900803498022609028)) (lf 8389107741) (lf 69827243499579) (lf 7379517370382741323804)) (node (node (lf 7674638256168252833928) (lf 78070023602190) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 14027432139) (lf 3490073) (lf 9371927861033094037534)) (node (node (lf 14832345229) (lf 111055641034802) (lf 14832345229) (lf 14832345229)) (lf 5973385289) (lf 3375457) (lf 8855274924974350483510)) (node (lf 61026049777679) (lf 1826977) (lf 8855193839290336739344) (lf 141296773840910))) (node (node (node (lf 13624270987) (lf 76974940848136) (lf 13624270987) (lf 13624270987)) (lf 12819325087) (lf 16980598973) (lf 7822347314543632957468)) (node (node (lf 14295474329) (lf 10066640918) (lf 14295474329) (lf 14295474329)) (lf 999913480378728590) (lf 3522857) (lf 7896107275837910876200)) (node (node (lf 270361) (lf 14093828178) (lf 270361) (lf 270361)) (lf 138003542139091) (lf 3506545) (lf 8043708259921224646714)) (node (lf 11289668611578937106450) (lf 136355549610152) (lf 9298122862643030704144) (lf 88520752775190)))) (node (node (node (node (lf 2483134469) (lf 137449758998554) (lf 2483134469) (lf 2483134469)) (lf 3825655833) (lf 68727597867093) (lf 6346391615862070296604)) (node (node (lf 7526974222789667537028) (lf 82472767504396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 2105529) (lf 3195139) (lf 8855193846986918133790)) (node (node (lf 118209782161559) (lf 16778215450) (lf 118209782161559) (lf 118209782161559)) (lf 117661972979858) (lf 3547567) (lf 9372026947921477763116)) (node (lf 30239724216359) (lf 14832853197) (lf 3473789) (lf 9372026969911710318676))) (node (node (node (lf 1122313) (lf 1318962) (lf 1122313) (lf 1122313)) (lf 137451705696443) (lf 69826975031351) (lf 9371702679952213475356)) (node (node (lf 927837191354310794) (lf 137448349712396) (lf 927837191354310794) (lf 927837191354310794)) (lf 1486230763086635018) (lf 3293455) (lf 9371783745845017919518)) (node (node (lf 32437673615371) (lf 901158) (lf 32437673615371) (lf 32437673615371)) (lf 65426781003847) (lf 3277139) (lf 9371900848231422787630)) (node (lf 4094009381) (lf 14967038159) (lf 7895909104260166680592) (lf 88519813808136))) (node (node (node (lf 1006739467) (lf 111061479538758) (lf 1006739467) (lf 1006739467)) (lf 12684992669) (lf 140204578660539) (lf 9371765730346996776988)) (node (node (lf 5570224147) (lf 111060204470286) (lf 5570224147) (lf 5570224147)) (lf 990906280989769868) (lf 3375389) (lf 7379481348182792060968)) (node (node (lf 52228882915351) (lf 14093533254) (lf 52228882915351) (lf 52228882915351)) (lf 5973286937) (lf 3490145) (lf 9298086854736732602422)) (node (lf 1450033) (lf 1777825) (lf 9297942718657935556624) (lf 88520216068110))) (node (node (node (lf 42332338626565) (lf 9127018504) (lf 42332338626565) (lf 42332338626565)) (lf 17114325151) (lf 69827243728991) (lf 8043735265026314502172)) (node (node (lf 954848893111255172) (lf 10066903062) (lf 954848893111255172) (lf 954848893111255172)) (lf 5436465225) (lf 3309867) (lf 7896134297435675148328)) (node (node (lf 1319065) (lf 16778215534) (lf 1319065) (lf 1319065)) (lf 999920078253867210) (lf 3277175) (lf 9371909862027747311674)) (node (lf 1482805) (lf 16980222125) (lf 6862891440528599253016) (lf 141297311399958))))) (node (node (node (node (node (lf 155653) (lf 17247289370) (lf 155653) (lf 155653)) (lf 1098981675520925860) (lf 138554572898476) (lf 6715371531134182948888)) (node (node (lf 42334217674757) (lf 111059801817096) (lf 42334217674757) (lf 42334217674757)) (lf 1056825) (lf 1153061709118423230) (lf 9298140883638609985564)) (node (node (lf 47830836387863) (lf 137449020801046) (lf 47830836387863) (lf 47830836387863)) (lf 7583965201) (lf 3309875) (lf 8855392010868080934952)) (node (node (lf 3020234789) (lf 1098989367672602698) (lf 3020234789) (lf 3020234789)) (lf 6241869909) (lf 3473785) (lf 9372026955618059157562))) (node (node (node (lf 11074117765) (lf 1318950) (lf 11074117765) (lf 11074117765)) (lf 8120639529) (lf 68727329169461) (lf 7895918118056491204636)) (node (node (lf 25840603766799) (lf 945832893064888332) (lf 25840603766799) (lf 25840603766799)) (lf 47834058006599) (lf 3318163) (lf 6862972508620426952734)) (node (node (lf 1253401) (lf 11006427172) (lf 1253401) (lf 1253401)) (lf 12544308438262711230546) (lf 3490121) (lf 8043618181331607306286)) (node (lf 31338833174565) (lf 6376087583) (lf 3408255) (lf 9372063014101892137072))) (node (node (node (lf 40133852274697) (lf 141304022384690) (lf 40133852274697) (lf 40133852274697)) (lf 4094124077) (lf 13872528070710125068344) (lf 7600842270470639566876)) (node (node (lf 44531361898505) (lf 945833992576516110) (lf 44531361898505) (lf 44531361898505)) (lf 120410282221707) (lf 3522833) (lf 9371873817837565493278)) (node (node (lf 85232590957988797898440714) (lf 573490) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 122609976631447) (lf 3424597) (lf 9372026949020989390894)) (node (lf 846773498580074636) (lf 778329) (lf 6715326490739862650896) (lf 88520081489932))) (node (node (node (lf 122891) (lf 111061479833674) (lf 122891) (lf 122891)) (lf 4228309023) (lf 2072701) (lf 9297996768450533867548)) (node (node (lf 1728659) (lf 137448483930126) (lf 1728659) (lf 1728659)) (lf 61028197556239) (lf 3490079) (lf 7379517376979811090472)) (node (node (lf 855771900802154638) (lf 115462277578826) (lf 855771900802154638) (lf 855771900802154638)) (lf 67626206978075) (lf 3285391) (lf 9371900852629469298742)) (node (lf 3288670225) (lf 2040049) (lf 7822320286348798918672) (lf 141296774529038)))) (node (node (node (node (lf 1138821) (lf 1056794) (lf 1138821) (lf 1138821)) (lf 65424633258007) (lf 69826438094895) (lf 9371765728147973521432)) (node (node (lf 95118293049483) (lf 9127772168) (lf 95118293049483) (lf 95118293049483)) (lf 1564861) (lf 1056893) (lf 9372080982320913285148)) (node (node (lf 84023517546404981246148614) (lf 409626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16174948497) (lf 3424567) (lf 9298122875837170237480)) (node (lf 3557138469) (lf 6241820749) (lf 3277179) (lf 9298239987019668127816))) (node (node (node (lf 4764803079) (lf 111061479538726) (lf 4764803079) (lf 4764803079)) (lf 67624059232283) (lf 139104664330421) (lf 9297870667660967264284)) (node (node (lf 43433863667727) (lf 9395552268) (lf 43433863667727) (lf 43433863667727)) (lf 1468220762757849094) (lf 3449251) (lf 7527091324072197799966)) (node (node (lf 10268893321) (lf 11006820388) (lf 10268893321) (lf 10268893321)) (lf 16443416787) (lf 3260747) (lf 9371783754641110941742)) (node (lf 828759099802157192) (lf 8523604047) (lf 3539327) (lf 1157502079175065608))) (node (node (node (lf 110511187435657) (lf 2105454) (lf 110511187435657) (lf 110511187435657)) (lf 8389107765) (lf 69827377979483) (lf 9297942725255005323292)) (node (node (lf 114908697059465) (lf 9529769998) (lf 114908697059465) (lf 114908697059465)) (lf 119860593516682) (lf 3326231) (lf 8855419026968287068190)) (node (node (lf 51131384569883) (lf 16375513138) (lf 51131384569883) (lf 51131384569883)) (lf 5973401685) (lf 3359063) (lf 9372026952319524274228)) (node (lf 3154436111) (lf 1827037) (lf 6715371526736136437776) (lf 88520082178060))) (node (node (node (lf 614411) (lf 17247944814) (lf 614411) (lf 614411)) (lf 8523341855) (lf 14020102025499227422780) (lf 9298059818845317169180)) (node (node (lf 14295441555) (lf 10066542614) (lf 14295441555) (lf 14295441555)) (lf 114912858300559) (lf 3260711) (lf 9371765736944066543656)) (node (node (lf 1318945) (lf 137452510462026) (lf 1318945) (lf 1318945)) (lf 67626072694811) (lf 3441009) (lf 9372080996614564446262)) (node (lf 11879686289) (lf 16712081609) (lf 9298086833846011674640) (lf 88520752578582)))) (node (node (node (node (lf 1089541) (lf 17247879194) (lf 1089541) (lf 1089541)) (lf 12752191671) (lf 1657395039200477232) (lf 9298239960631389061144)) (node (node (lf 112711552835717) (lf 5534662810227242549260) (lf 112711552835717) (lf 112711552835717)) (lf 1548449) (lf 2105597) (lf 7822176178857304195102)) (node (node (lf 118207768879251) (lf 901146) (lf 118207768879251) (lf 118207768879251)) (lf 1522266157846519826) (lf 3473729) (lf 9372080988917983051816)) (node (lf 94569275629700) (lf 6241755165) (lf 3391869) (lf 8855401042256591503444))) (node (node (node (lf 2617434119) (lf 10805493798) (lf 2617434119) (lf 2617434119)) (lf 8254873627) (lf 1135043461982617780) (lf 7822176177757792567324)) (node (node (lf 783713206245908618) (lf 115458116829196) (lf 783713206245908618) (lf 783713206245908618)) (lf 14027399305) (lf 3383707) (lf 8855274911780210950174)) (node (node (lf 50031738724379) (lf 573478) (lf 50031738724379) (lf 50031738724379)) (lf 1761367) (lf 3359055) (lf 9298086850338686091310)) (node (lf 163831125213194) (lf 14967070927) (lf 6715317483540607893520) (lf 10805641224))) (node (node (node (lf 900812294652502148) (lf 2105462) (lf 900812294652502148) (lf 900812294652502148)) (lf 12685107381) (lf 1702429936701104186) (lf 7822239228152575868956)) (node (node (lf 1204243) (lf 909805195020877838) (lf 1204243) (lf 1204243)) (lf 14832738507) (lf 3277083) (lf 9298239963929923944478)) (node (node (lf 990895282853224588) (lf 7382548530) (lf 990895282853224588) (lf 990895282853224588)) (lf 8120901717) (lf 3408225) (lf 9297996782744185028662)) (node (lf 104465417232526) (lf 2105565) (lf 6862963493724590800912) (lf 88520215805966))) (node (node (node (lf 111060205011083) (lf 78074452492296) (lf 111060205011083) (lf 111060205011083)) (lf 17114325179) (lf 9445872513900345000124) (lf 7896134290838605381660)) (node (node (lf 14295441541) (lf 909809593067290646) (lf 14295441541) (lf 14295441541)) (lf 122059751022734) (lf 3195179) (lf 8855337967672552390696)) (node (node (lf 270353) (lf 137453047332946) (lf 270353) (lf 270353)) (lf 138003676356819) (lf 3539313) (lf 9298086856935755857978)) (node (lf 1378131176279400466) (lf 16980517069) (lf 9298239956233342550032) (lf 10805755926)))) (node (node (node (node (lf 9463472261) (lf 141304022384666) (lf 9463472261) (lf 9463472261)) (lf 8120639543) (lf 68727597867061) (lf 6715326497336932417564)) (node (node (lf 7527046286980976582794) (lf 7453160222693544607756) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1450145) (lf 3219847) (lf 9297915704756752678942)) (node (node (lf 819742003801809042) (lf 115456640434202) (lf 819742003801809042) (lf 819742003801809042)) (lf 119860996235410) (lf 3211591) (lf 6863008546213539004462)) (node (lf 1324083581899038726) (lf 14832804045) (lf 3506557) (lf 9372081013107238862932))) (node (node (node (lf 13745036271621) (lf 2105394) (lf 13745036271621) (lf 13745036271621)) (lf 137451705696443) (lf 1684412239320891446) (lf 6862963500321660567580)) (node (node (lf 9346855575561) (lf 909804095509413900) (lf 9346855575561) (lf 9346855575561)) (lf 1486237360156401674) (lf 3408145) (lf 8855337962174994251806)) (node (node (lf 50029859659787) (lf 16375513126) (lf 50029859659787) (lf 50029859659787)) (lf 47834326425623) (lf 3293523) (lf 9298122879135705120814)) (node (lf 3020201997) (lf 17114587351) (lf 8043483056850111528976) (lf 1125988426656464904))) (node (node (node (lf 1812045835) (lf 10805428294) (lf 1812045835) (lf 1812045835)) (lf 1564735) (lf 139654890217690) (lf 7527109337371195686940)) (node (node (lf 3422773267) (lf 115458251046926) (lf 3422773267) (lf 3422773267)) (lf 1695823) (lf 3391773) (lf 7822203205952626606120)) (node (node (lf 52231030431771) (lf 901190) (lf 52231030431771) (lf 52231030431771)) (lf 8120901657) (lf 3514795) (lf 9371873831031705026614)) (node (lf 3288719401) (lf 2105553) (lf 7379517363785671557136) (lf 141296774201358))) (node (node (node (lf 42333143965709) (lf 90169080578056) (lf 42333143965709) (lf 42333143965709)) (lf 516153) (lf 115457138711704186634616894) (lf 8855392004271011168284)) (node (node (lf 954862087519273106) (lf 111060741341206) (lf 954862087519273106) (lf 954862087519273106)) (lf 7583965263) (lf 3326251) (lf 8855364989270316662824)) (node (node (lf 1319057) (lf 137455329034356) (lf 1319057) (lf 1319057)) (lf 1126021967399051474) (lf 3342711) (lf 8855419042361449857082)) (node (lf 64324987412517) (lf 16913400012) (lf 8043483061248158040088) (lf 1157559254720086038))))) (node (node (node (node (node (lf 90119) (lf 10804936730) (lf 90119) (lf 90119)) (lf 1499191) (lf 69826572574799) (lf 8855193843688383250456)) (node (node (lf 42334217805837) (lf 115457848393736) (lf 42334217805837) (lf 42334217805837)) (lf 401441) (lf 140754602934462) (lf 9371927859933582409756)) (node (node (lf 30238650327047) (lf 9224281846451064619030) (lf 30238650327047) (lf 30238650327047)) (lf 14027448525) (lf 3326259) (lf 9298113868637915480104)) (node (node (lf 29139809902597) (lf 115456640663634) (lf 29139809902597) (lf 29139809902597)) (lf 6241869901) (lf 3506553) (lf 9372062984415078187066))) (node (node (node (lf 1351813) (lf 1056806) (lf 1351813) (lf 1351813)) (lf 8120639513) (lf 7852433461) (lf 8043492070646436053020)) (node (node (lf 43432789811215) (lf 1125976880844062732) (lf 43432789811215) (lf 43432789811215)) (lf 47834057990151) (lf 3326211) (lf 7600842271570151194654)) (node (node (lf 10330573028833030774806) (lf 111061680865316) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1531287651155116117) (lf 3539273) (lf 8855274920576303972398)) (node (lf 22542605918217) (lf 6376054863) (lf 3441023) (lf 9372081028500401651824))) (node (node (node (lf 40134926016521) (lf 1318982) (lf 40134926016521) (lf 40134926016521)) (lf 4094124061) (lf 16712114393) (lf 7822203199355556839452)) (node (node (lf 82209907429036952849072140) (lf 78072707760142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 119860593524939) (lf 3211543) (lf 7896161313535881281566)) (node (node (lf 85232590957989897410068490) (lf 13556596786) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 122060287959250) (lf 3473749) (lf 9372080992216517935150)) (node (lf 1433647) (lf 778273) (lf 6862900443329807499280) (lf 88520081588236))) (node (node (node (lf 5033287691) (lf 141300801060938) (lf 5033287691) (lf 5033287691)) (lf 8523341879) (lf 14020102025499227619420) (lf 9371783744745506291740)) (node (node (lf 14161207443) (lf 78072708120590) (lf 14161207443) (lf 14161207443)) (lf 61028197523471) (lf 3522847) (lf 7822239234749645635624)) (node (node (lf 999903581619609750) (lf 13556891722) (lf 999903581619609750) (lf 999903581619609750)) (lf 67626341195803) (lf 3342703) (lf 9298239977124063477814)) (node (lf 7583703081) (lf 2040009) (lf 8043681215233716191248) (lf 1157559254183215118)))) (node (node (node (node (lf 1204357) (lf 17247551514) (lf 1204357) (lf 1204357)) (lf 65424633159703) (lf 1648379043718479918) (lf 8043618169236979400728)) (node (node (lf 112710479093899) (lf 137448081276936) (lf 112710479093899) (lf 112710479093899)) (lf 1564849) (lf 1056889) (lf 6420223629252828135454)) (node (node (lf 84023517546408279781031942) (lf 573466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1728595) (lf 3350935) (lf 9371909852132142661672)) (node (lf 3020201989) (lf 8389369941) (lf 3309947) (lf 9372026963314640552008))) (node (node (node (lf 1543626759) (lf 141300800765990) (lf 1543626759) (lf 1543626759)) (lf 3959840795) (lf 138555110105300) (lf 9371657643955939688476)) (node (node (lf 81605370651179753903570950) (lf 9395650572) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1646665) (lf 3482023) (lf 7822239229252087496734)) (node (node (lf 7969822190145161576584) (lf 137449960325156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443449557) (lf 3293515) (lf 8855337970971087274030)) (node (lf 1342104577880981514) (lf 6375989279) (lf 6715299469142098378768) (lf 88519813054472))) (node (node (node (lf 110512261243017) (lf 16375881844) (lf 110512261243017) (lf 110512261243017)) (lf 4094009373) (lf 69827377979451) (lf 9371729701549977747484)) (node (node (lf 114908697043081) (lf 78072707858446) (lf 114908697043081) (lf 114908697043081)) (lf 1679437) (lf 3408153) (lf 9150566932148176764958)) (node (node (lf 10478164998020239958042) (lf 966706) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5973401673) (lf 3359067) (lf 7600896327959819272246)) (node (lf 7449468967) (lf 1827025) (lf 7379454313390888255504) (lf 1125988426924900364))) (node (node (node (lf 9597722763) (lf 141304022384750) (lf 9597722763) (lf 9597722763)) (lf 12819325111) (lf 14020102025498824769596) (lf 9371846795140289593372)) (node (node (lf 12147990675) (lf 90170020102166) (lf 12147990675) (lf 12147990675)) (lf 122609439694991) (lf 3309863) (lf 8043618178033072422952)) (node (node (lf 270367) (lf 14093762642) (lf 270367) (lf 270367)) (lf 67626072629275) (lf 3457393) (lf 8043681238323460374586)) (node (lf 16174686353) (lf 16712081577) (lf 8855391997673941401616) (lf 88520752676886)))) (node (node (node (node (lf 872488965) (lf 141303619682330) (lf 872488965) (lf 872488965)) (lf 104465954168982) (lf 2007157) (lf 9372026936926361485336)) (node (node (lf 112711552966797) (lf 78074720927756) (lf 112711552966797) (lf 112711552966797)) (lf 2105533) (lf 2105593) (lf 7895963155152276619294)) (node (node (lf 100615985504407) (lf 16375513114) (lf 100615985504407) (lf 100615985504407)) (lf 120410953392339) (lf 3506497) (lf 7527109346167288709164)) (node (lf 98967322140804) (lf 8389369885) (lf 3416479) (lf 9298122900026426048596))) (node (node (node (lf 4764917767) (lf 17247944742) (lf 4764917767) (lf 4764917767)) (lf 12752224443) (lf 69827109511223) (lf 8043537106642709839900)) (node (node (lf 927828394321764490) (lf 9396142092) (lf 927828394321764490) (lf 927828394321764490)) (lf 118761216090248) (lf 3211535) (lf 9150422816960100646942)) (node (node (lf 32437673615379) (lf 13556596774) (lf 32437673615379) (lf 32437673615379)) (lf 48934106587207) (lf 3195219) (lf 9371873826633658515502)) (node (lf 163831125229578) (lf 17114587355) (lf 6862891436130552741904) (lf 909815644542287880))) (node (node (node (lf 900812294652559497) (lf 16778535034) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107373) (lf 1702428837122097210) (lf 8855256896282189807644)) (node (node (lf 1812127763) (lf 78072707956750) (lf 1812127763) (lf 1812127763)) (lf 13758980237) (lf 3293467) (lf 9372026940224896368670)) (node (node (lf 1302559) (lf 111058056986674) (lf 1302559) (lf 1302559)) (lf 5973385241) (lf 3440993) (lf 9371846809433940754486)) (node (lf 12752126127) (lf 1810593) (lf 7600842263873569800208) (lf 10805690382))) (node (node (node (lf 1155085) (lf 675614713446580232) (lf 1155085) (lf 1155085)) (lf 17114325175) (lf 2089087) (lf 8855364982673246896156)) (node (node (lf 14295670937) (lf 1125982378402299926) (lf 14295670937) (lf 14295670937)) (lf 1712209) (lf 3244331) (lf 9298059825442386935848)) (node (node (lf 1319071) (lf 16375513198) (lf 1319071) (lf 1319071)) (lf 138003676356811) (lf 3211639) (lf 9371873833230728282170)) (node (lf 1378133375302656018) (lf 16980517037) (lf 9372026932528314974224) (lf 17248206870)))) (node (node (node (node (lf 1122437) (lf 11007172644) (lf 1122437) (lf 1122437)) (lf 3825639449) (lf 8121131093) (lf 6862900449926877265948)) (node (node (lf 7527046286980775231620) (lf 675616917301673996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 2105521) (lf 3227907) (lf 6862963501421172195358)) (node (node (lf 963857191877664914) (lf 137447141720090) (lf 963857191877664914) (lf 963857191877664914)) (lf 119861130453138) (lf 3227975) (lf 7379517380278345973806)) (node (lf 1324087979945549830) (lf 14832738461) (lf 3539325) (lf 9298239994716249522262))) (node (node (node (lf 22541129293829) (lf 10805428274) (lf 22541129293829) (lf 22541129293829)) (lf 16778756283) (lf 1684415537855774774) (lf 7527046286976412385308)) (node (node (lf 26939175854093) (lf 82472901722126) (lf 26939175854093) (lf 26939175854093)) (lf 1486237360290619402) (lf 3440913) (lf 9298059819944828796958)) (node (node (lf 50031738740763) (lf 966694) (lf 50031738740763) (lf 50031738740763)) (lf 65426780905495) (lf 3342675) (lf 8855419035764380090414)) (node (lf 11879686285) (lf 17114587343) (lf 8855139796094808195088) (lf 725157614727577612))) (node (node (node (lf 106507) (lf 17247879238) (lf 106507) (lf 106507)) (lf 4228341791) (lf 139654890217658) (lf 8043618171436002656284)) (node (node (lf 5570256915) (lf 9530359822) (lf 5570256915) (lf 5570256915)) (lf 44535523106831) (lf 3490077) (lf 7895990182247599030312)) (node (node (lf 52231030431759) (lf 16375513158) (lf 52231030431759) (lf 52231030431759)) (lf 14564384981) (lf 3539297) (lf 7896161326730020814902)) (node (lf 7583703087) (lf 1712289) (lf 9297978747454954586128) (lf 909815644944941070))) (node (node (node (lf 42334217707533) (lf 9127116808) (lf 42334217707533) (lf 42334217707533)) (lf 516145) (lf 115457138711704186097745982) (lf 9371900838335818137628)) (node (node (lf 954862087519273092) (lf 115458787917846) (lf 954862087519273092) (lf 954862087519273092)) (lf 5436448785) (lf 3195187) (lf 9298086847040151207976)) (node (node (lf 1351717) (lf 16778215542) (lf 1351717) (lf 1351717)) (lf 1126021967399051466) (lf 3408249) (lf 9150566947541339553850)) (node (lf 11363716799950966136882) (lf 16913399980) (lf 8855139800492854706200) (lf 88520753332246))))))
set_option maxRecDepth 524288 in
private def p15267 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30a05fc1210ff9013e24c849307b20a6c13f81e5017e1c4c0b0804f0dae046409740c38926126424b87a5035a0d643c783510f420f14267816b0c2e088428884e3092a1e9c1298171011212243e1811902361b5c0788265051605840f280c30e26013c3d641ad8926126424b87a5044212543d3841d0ead05ae110817106ba049a08ac493092e12643d283d907a220041a48a2081d7160c268408f8a260a2a045c23b0f09022604781ad139a126424a849305420a7c149806f02d6075450387450dae02942fb808b01121012047c4930932023c30b81150932124c1e882a105360a4c07541ad87ba0f6414f829b004a00740d682b7143105ae24a849309321e9c1ea83d1052e0a4c0378071138a08f41bf87eb0f0a11443d14115822a0a4c14f81d6822b1fc424984990ff61d12089c4d10b0612fa075c1670dae040c10980f081d312c42a4408f80ee03ac07480230932124c24a87a70912004c047868b02e20e5c129815109be12c42ce846f0223125424984990f4e125c3d2841b083a1e6c07b874c81d3126424984970f4a0444074811502261b5c34587a101e210e440c8131135e1e120afc5a30a1503ae14f829b052e0a4c0758a00811f125424c808e81d7007403b815f00260a8424a849309321e9c24b87a509120f541e8829301ca03b407580e902ce1e6c3a684350d161b5c1c7841b049a1ea40a8881709be04cc25887a30b3a0df4225846a82bf0a8424a849309320f44149806f02d61b5c0af868b011f023c046840482bf05bc03b8495092612643d384970f4a122414b839704a6054426e84ab0a2212f438d815f0e2608940f0828b04ca097c07889fd0f09057e249849709321e94027804b0f1e17dc0f1815e897b02442f0415f8932124c24a87a7072e0c0c244835902e215541e583ab0f42144425e825307b20a6c06580c7007601140af8617051604bc10e811b01e1134e2ae84d29447077c20a484d9056073c42f4829909a073c414485580e6004a0a8c25302a120f6072831a8aa713842a944c189a2160c2ab44af895e13023fbc56909c3168c270476d887e15de27f85890aed04860908495092e10ba321c4ed137607d2090c643065a0f641e8829b05260d1c10a80f10eda04b407181208edb20f43fb88548c870f641ee82b70932125c24a83f30c861db23fbc20d0fed288621c87a094370f2c222839f0aad286624c849707e51db614f829b03591dae25984c48b030a2c28984ad0b0211123abc4890afe11123a4c203004e0662376c4dd0b2e133a306c4af0add178624a849907f913ce25984f28adb0d5422240f18926125c3b5849507b20f5450c80f106aa0d743b2860d066603dc21840f19432125424984970ed61db41ec83d501e2105c20d83330ec903c624984970ed612643b484950eda12241ee82a1053e03c432d8171072e094c50f846f0506089411385950b3a1bb430684ab096215ac26f841502a20c0418280770eae178402780d281e3126424a83fd07fe124c24b876b0ed2122451084450afe16042c384ab095a12c42ca856d09a603c43068173025600ec50d85e101e707a4182841481e31254249876d091203cc07887650e920e3c126846e9443089c110860d01e21d2250fc253072e1114237857f143b165c2ca4a1b87ba0a8414f809301a5286624984970ed612543b689bd0832214250bc1e70829285609a84511039284e0a78a1189be12c42ce846e941f019c15d4a0d90c60b8443749cb81c2272a505c3150a77002c29d8565094128261b483128c87080c21843bf89260efc1f0425184a20924122864284a318f41288664940f0a4c1e881688a870f2c2a1832693d707344f54a05873a0b6a501c51105151b6611881f88abf12cc2af439f895a1602135c6ed04d61b6204bc179073e025c0aa45438aaa165c2a1455b8962156c1e545a18b461682263c589098d14262cb8508940305ec09783d9054527fe1dc837a93fb09bc11b49fb8aca13e2097c17b025d05960bb827302c927e64fa851e93e7094c4f949f7816613ac4fac57909711206245848093e712341cb828b02a214442cb84dc8a2b0a2c2b785710a2927c629c858b8af2162a2a6c5a30a9927be2b485358b4614d24f6c9ad136527ae4f289e9936a13d2264c565099114862a8852093cf0afc4d681b693cb01940e681b6895312a427e49e389f6129600584a3894a128a4d1c9a3055113c625484f093c313c415684a90a4512de2c484b6893b12740d049df804e004a4eec315055a14742c4853693b7082c0fc49d984160cec4e549d783ee2724189453d8aa214f24eac5650a75274e16083fc93a300e40cf49cf839e06ca4e6c0e30025272e18a81f9139314f42a88504938f00c40e981a090c321b41708860938b125424989af08bd270e0cf849d89d2127427f81f8938313fc2c4803509d2067a4dfc99109fd07f60fe81f6937b125c24a832d085d26ee2b2850293730af4295c00b0a5626de2bc849e936b26440ce49b380da0af24d8c9ab057d26be14b8293046d26b627d89ab8aa214ba4d4c06b057d269e17089a5857e0ab44d1c9990a5126860378012933f264c0db499d80d206da4cdc4fb036d26662c4851c89ef15e427b4997839e26344cac1a1132713d44c8c58909d1263e17082ac8ff7073c3fd498d80d2073c0db498b81be0c524c4c0390341) (ReplayFast.packedGroup 6 0x1d52044c0c307aa0f441bf8297052608f4046886b10ce0a7c14981d7011221a2046c10507aa0f441bf8297052608f424983dd053e0bc40a7808d03ae2184392872d08f20dc20a7c297052608f414f8359046a075c40c808988f20222082c06d093212541fe83ff059e06e40d984fb0aa214bc50682ba8187071c14b8293047a126424a810500da0ff41ff82cf012e06e4202852f0aa213ec0da8359039e030a082c867039e20ba046c49509261dcc3bb844d0ee9012e4e2804a8113124c0a7874108a21cb2025c499092a012c1ff404f8c7a01f42ea404b86aa028c24c849500960b0c179404b858a0a5c149823d05420d540518a07053e076424a83d5009601c40aa808d0112107402783510e6a1ccc0828722883b125443783590839013e0448499009e101c39f408d88120d52025c297052608f414f83550146076421a886700ea023402542c5893212541ea83d106fe0b141fe4435893212541ff835500b2126424a81b907fa0b3c2218435141d110e1aa82e505c6217a21ac52f0aa213ec0d9840983a207344194105889e04121aac40900e60f741aa83d105e110261aa8409093212543f082c385860ff2204c3dd07a20ae417842f387ba0f44179435586aa10244e2807310ce0f5414b82a100de055414f8293047a075c025c81310d608d41ea83d106fe012c23c8868883b1c94226872a8097124c025808908161dda204c3550fca1f843e982a1140e0f5414b807102aa126424a849305260ff4162845d0fd608f406284790fd10d5624c849507fe2714204806f0fa60ae41ea83d1052e0a4c11e837f0fd60d5411a836f0ee510260dc80590932125424983fd059e102422f845d04560d8c20dc9ed0369102614f829303ae0f5414b8293047a0a840aa8499092a0ff416781b900b21014297855109f603b40da440585720f541e8837f13660aec1b8804f809e0fce206840b0095013e24c8089080e1c9c3258453009d0dc640a836f10dd0d6640a823510dd0d563f282e10fb90d4624c84930d8a1b0c20486a68693037c189432781ae056401782b78166002c4db84b88567124450b427f83da034213ec3b7090d09361de8346844b264c0d842218922104a10ec25308d903fe1e0827b090d03f607f800f01f9085e0b782f9015a07861e5855302c106b6013819682d70394196831c82a30f2c2608126829f124c24a829f0526075c4148746825f0acc090c4c50a36149a08dc573022f1574261411583d20c14063411182e2094c1cb8a1102a1031606286870cce04fc31740c5818a1aec099878281db03b411a822f1089041609f881c81eb12cc27340ed903a08c440440d38a2a1052062c13502621b4a044c4930112193a061c839100a030611a81b48113125424987470e822854396404f826a2072025c49309320a8404483d5052e012c0aa868a80971784249849709321e941ee8089009e12543d3804b083628143cd404b8926125c24c87a5053e0a4c14b829b009604040608a010c2e089c1ae84950f4e122450f40c18926126401d80d30f36031430b84950f4e0e5c12980c1092e1e941ae80c2818b030424a849309321e9c129839702e2122406240c1809e012c080849909260f541e882a10526059c36b81330f460dec0608617022226f442840d3809e012c0808495092612643d38253072e125c3d2848907aa0f44150829308360d5406981670dae04cc3d1837f06f6112c187846b017f166425680be81a7124c24b84990f4a12543d3841b04a60e5c0b884891425030e0b8822702561bb40a7408b838a0ffa027c2b90932124c02787a30926126414983d10096040415081670dae0e9409984950f4e094c1cb8171052e053c26d84b50a9e0dc422584510115013e24a849309321e9c129839702e2122402780c30c2e03160888a128187124c24c829307a2012c08082a102ce1b5c08180f105360a4c10b40bf8a8a0c92027c49309320a4c1e8804b02020a840b386d7052e04c43c280bf0f36013c225823c817f124c24c829307a2012c08082a102ce1b5c060861702b2044407a80bf00e604843f340bf817e004a060c49309320a4c1e8804b02020a840b386d707b204143d08317069102fe249849905260f4402581010542059c36b81310f0a0f6414b823b08960de4027879b01da185c08283490f41013e24a849309321e9c1298397092e1e94244841b06aa11ac2cc804d895a1514193404b8932124c24a87a704a6012c2558595072e1224236844b09ba05c414b82930472053c11a87848097124c24c8171092e1e94267804b0c2e0d7411381268097012c14d81110ffa0a4c10b80f1137a0452025c0890926125c24c83dd05420a7c02785f701a6012c02683f2809f124c24b84990f4a013c3d083510aaa138c24a87a7072e05c40448489017e09f410e80f1022e04b436b83ab0796058406280c10f5902fe2bf84930932125c3d2804f0f420d4405f8511092a1e9c129817109120a5c149828b0222110c21c80f1022e1b5c12f82370f0902fe1418493092e12643d2848902221112027c4930932013c3a6857f092e1e94244811b01e2087408880f70ada1e6a027c51109c6133c24a849309321e9c12981710112125c3d2848907ba0a8414f841d044205ac30b81ad078a0d441ac87a10f1e02fc08c811b0dae03c4132828b02c2028c06885f7009e)) (q (ReplayFast.packedGroup 6 0x1a0c09886ce8c3704c41cb86d08c0705dc0bc817b0c0604c42fe444f82ee05e4229844f0aa111360bb8179089a157e2af86b88c2f073c25d44ad80ca12b2207c1d1081d17de0708a0a8bc301a400545d58072002a265c4cb036d16a6238846086bf14c415f41eb860e07ac18f835f0639168e00e89a08b3b0c4c4f884568b2f05f40bc85948587002400382c28b1b0cf410489ca816f05f40bb80b68b17163402c806900be1f140be817905ae162c04d45138a2601943ef451380ce0f6c1e983df07ae144a2cac0230135163603680691021162e01187c88b1302840fc458382fa05ec0d1804300ae1eaa185c0250382066213fc05100aa0c2c13f441d83d20c14110411382260322052c0a504d205820b4c2ff071a10720b2c16504e605a41a283b9063d15ee19e83108af315e41e0c3c105ca0b9c4a943c192ae0b8c4aa427b84f60f040b4457991ae234c17088d488eb11d4298457186d20c522b7c379063d15b617282be8acb0194005446d821e0ab4236852286bf0d7c1dd828c87c30de4165416784e60ee40b3439d84120364078819e86eb01cc16541eb87360e7418e404b809607aa151c04b06e90a3602583e08483012c151423f847e0a34120441188761042154c0330551158e1b182dd0599158629e83128aa31544368455f826619920d8c4fd0361146628c82208abb1c5c31f81310d41156630d86a3026a1a7a2abc209006a12722aac58b08ad154e11a81b68aa31e0409886848163019405844cb899602ca2a7c2e30066268c50745498416030a2a2c06d13cd14ce07089d6898701b426144e38346138a261c4c3057514be0ac80b2811302240db452b83a600c40ce4527803e004a292ca1d082514764d884fa8a37017c1ec45198c1a16a228bc07105ae0b2228ac05f03650f2e02f823107b10a0e0ba83cb083a12bc07580c9050604aa289c7d70fb20f82288c02b006a21e2287c0e7063512ee06e822f0975139607084e48a1b2874501450b93c606d2283c0a90191140e10680d903f113f60dc84aa89d3080c0cb41eb84b207ac15144e793c606ca272c20b03e9138e0fd819686e30dc4276439f873e111226fc035033d137601289a0893f037424f44c3898614c2050c9bb052d0276050800d013909de230845f04ee09f226dc1b509b30bd40fb44d781ba08bc4ed44d5827e02ca268c3bd0456118a195c0e506560c72267c363066a0c7a266c8c3045e23421bac37306ea0f82265c0ed09f5131610780350341130e25481b2898307440d944bf805a21da25ec4c7021d12ee105832688ef0dc423b44b9839a00c40d044b5932a06ca155c039055512ce00c887e896313dc0d944ad839a06ca255c1a30329129e01484a48947129428281f4811f077c04744a1838e06ca24fc22f03ee06d424dc1fb0372066210bc269042d125e019849689330dac4c5449785c60ab223bc43f062a11dc1b184628927123450f40ab806e02aa07fc49301fd12560b889f2843b123410e44898922288a222c48f088911f6245847c88ff122c23f4469891a11a2065c1750195031e0ba80c6882b124420a412b82e604aa093c173024d04a60b9812888d71234235446f891a11ba233c48d08cd121e2ae8524890b1574272400b8a1e002a23dc50f0a0d11d628784d888db143c26644598aa2135a224c5510995110e2c185448873160c28644378b2e14ca21ac56509a90f2e2ac83ca883b155c1e544138aaa0f2a145c5170515002e253800a8813126c00540c982ea03220b0c16f02c10c0618082b284fb124c13e427f82fa09fa08ac175022903ce24880f281a305f4068416782ee059a202c493090d0fce24b844882d305dc0b443dd8926121212dc49508e9025e12d809687b307e417a81b487a30a2c1e5855f0a310d66145851b0a310c9e0fc81b705eb27ec28142f381c22762162c063064d0a8618283cb0ab215c42b780f2853f00cc4d242978942002a05ec0bd01610a4e4cc84fe83ab27dc0d040ed8aa212ea055c33f0559012e4e28297052608e4025840907a20f7405182f5053e075424c8497092603b439187270e521cb4162804b08120bcc01881a109d2162427a80ab10c60b9c43740ab852e0a4c11e82a10146281c0558359046a0b9c40740ab88120a7c14980a303aa1a9405581b687ab127c00543718aca15ea1aac5650b190bce41582e710650a6e156899909e9076629582be839301ac1b782be820b0684078c00b094613ba061c0390185023623c85790ac61042045c1bd0369012e4e2804a811313f422c850f0b21012e14f829303ae0a5c11e80890572012c24c8497092a124c1ec83d10536085407681d903920b741798105109a02344198805104611e403480dd0f0e03c421c820d0ef61fc41a380e7002600541a8802d0f62008400e808a86a30ab4005851d0b12126a179c499092a124c396872b089a274c392408d85260a6c10a8499092a04140e788410416274c04641c985260a6c10a849305e604140e4883308f20fcc3bb42f38932125c24987230e5a1ca4393871d058b10dc203886c83930a4c14d82150932122408281cf0392210410580f10ea61d3c23d82fd082627bc17441d99072218c0ec8039103a21c442280dd0587082c24e41d990de073c41c415588f210420a7c5890ac1041643681cf106d030e4f081a0811b12540788751089a) (q (ReplayFast.packedGroup 6 0x43a150c20d0ed9087e1b5806b043d097e01a825e84db01a443d4261867a00dc156425f839e139a04cc17902fa0262128c33d006e2772077c9c90621027e077809e82a7008c16c8153013d03e60bd817901f1070e0e181bf0481093e1b5834884970dac15e424981b615ea123c98b0ac60ab2122c3430635090e1568563062907ae1bc83e103d60b32116c36b00d626e2113c069045e02840fe422386fa0132110c3790595087e29d8312843b01a424f41ff89220a82069c17501a5078e03284ca83bf00d41ce416d806e11b20b4c069097505360348616822b07a408a407f83be01fa0a5c06d083505260718526826b00e40ce4133872e0872098c2e703a6030a08ac305018e046c1e840fd87060f341c040c5804a07040ca407f8816088202bc39708dd0136405817d02ee05b40bc817b07e6105c2d4805700fe146424780fd02621acc30785e308a20d7406283b1022a093c125814d04a61c643a58781085a0fec3bc8771009a05a208ac07f02ee04c4359817910160fcc2d48451018a09b402b851902f6183c113835d02fa178c247841702da045438c81e30b01045603f813102da202c0bb86b302fa178c07e817b0c1e015c28c848f044e05e41f985a908a20314136835d022a1df41d8841707ee0fe42a88771072e11bc17f8524826303f402b807f0a320fcc20b880b0c060d74113813109261542098c80b00fe05b402b851901fa091c301822702fa05dc09885cb02f20fcc2d48451018a0984099814b07ea0fdc360809d00fa08d43e74133891e034e0f4830501a503f602b807f0a32123c1f985a9082e202c0be817702da05e40bd865f0b7a17f4313835d044e114406283b101fa091412482430c821a1432883fb085a19c433d839f02d103f6099817702f201fc313880b07e616a422880c50762197c12f80570a3205ec2fe822706ba05f42de848f082e05b409a81e303d203f4320814b0aa20fe42348671143a0bfc1c98412826b123c0b68580826705dc0bc880b07e616a403f8451018a197c313825f00ae14640bd85fd044e0d74247841702da08b4227858101fb05e40be85bd0cbe202c0f181e90c820fdc0a5407f87e616a440583d302ee05e4148807f01fa114c09940fd901601fc09a817702f605e409f85f900ae18ac113835d091e05f42d983f30b52105c1e9816d052203f431082ff070e11142c3855b074604ce1ee80c481fb05dc0bd81790bf218ac113835d082e11140bc817d02ee16cc2bf8585143a18340a4862d07ea03cc314407f80ae0fcc20b880b02fa05e42fd860106ba089c03f85b701fa04cc32e84450afe161450e860d01e619841fa855f02930e24233413382ee05e430f83a502fa16dc2fd822706ba123c0b682ff070e286a07ec17702f201fc30f83a502fa16dc40585fb00ae1804113835d091e0fcc20b816d06ca03f432e82ff143503f6405836502ee05e403f861f074a05f42db85fb00ae18041ae848f07e6105c0b680fd0afe161c50e855b060a19841fa83f90abe094423740fd901617ec02b8601044e0d7421483f280ff202c2fd80570c02089c1ae848f02fa05dc0b681330716171c07e855f00fe0dbc1b381490d620fd415086b482930bfc03e8413086e0b4203fc17702fa171c1f985a9082e202c0bc84450b0a183407986b507ea0fdc04e86b10ab201fc3e740fd901617ec02b8601044e0d741f984170925015e1f985a9101605dc0bc80570292114406280fd089a215a0a4c5a9082e202c0be817702f205ec09a813f0b6617e422880c508a603f4316824908d2166c30680f30c520fbc1f6863d0c3103f60bd817901f9015e1f985a910160f4c0be817702f20a440a4860300ae052c24883dd018a098410f85bd03d203cc0ff85750ad628741f882490486088c342421f8922202c301841702fa05dc0b68131048e172c0f480f30aea15ac1ac8a1d043e1aa421585510c3611ba1f8c41702da05e423483590d0a087c111c42b0ca107fe0bb8179101616a422880c50c4e097c301841702da08b422782330856194410f8a030a1207fa02bc14907e616a402b414b82ee05e434081310d99015e0bb817910160f4c14883dd018a180c0be817b07de0fb402b814b0a92010c02485e6829705dc0bc863702621a620a4c3f30b52202c0bb817908a203140a4864b0ef905260bb86b302f2202c1f985a908a203141d8848b0c7e05f42f1817b0c1e197c0b681e9060a03cc2b98575022e052437783f10ede01141ad80cb0296156a0a4c0430446032c0a483588c9705f42f1817b0c1e0fbc1f686ef0c7b015c02185498f7a1eec23c87b888a30f4c14883dc87e70a541eb854904b6213c228855108320fcc28cc80b0a321dfa1f9c29907b60fca2a8c80b02ee05e42a84451852a0f5c2a4825b101618f422888568c7b213c14a83d70a92096c40583db0532157c20c83f30c0115261e98291080a118a28cc17702f218f2269c1c701710f460f48220859701c416b82ca851706ac0ca415d867615220adc2e503a2130a093c51908fd04560ad830503d20f44145814b022e134c08a8159024d056e0f4815d02b60a2c26981268c7f05dc359817904da03141e98291080910a620b844481fb10ac21480fc88a305dc0bc813f026a1144316460182ee05e435b81330cc5157e0bb81790abd17ee0bb817902f617ec09986008c7b) (ReplayFast.packedGroup 6 0xf4013881f008210f4102409d82fa05e401e809c816f0f94217402180420a2a05ac073016d025604a81d6810712944cd407b82fa05e4041807b0b69020605e83d4808302d408381d71076036402083d7052a020412d884f1016032c40f802701f2100c0fd81b908dd032e0de80ca808303940204081808202d4040810782fa05e43e480710b2902060728295052208e441d880b044601342c5836303ae215c12f8081057e115a040c0d90b1e164422c84a908f605140da81070102129212fc077052a0a7425e81c4847b08bc1b24223845e08c440d41d7807e1fd20d9c03f10161f5c1c587f483270cf4193417b807203c409a41698dc21bfc056869c8207040c4f2411f852a0a441bc83c8812307340b4403f8122039c01f409181c60f6c1e9817702f60d1c08f407d86c60f22028c0a103ed01061e98222807b06e403e8059008200f441087ef01b220d410683d9045e200a020c07d002200fe14c8177052205ec10a811c807b01f40dc803d0fe61ffc105815b0fa201bc3f687c101ba0aea01ec07d0022003407c82990522084c01f803d041e210a01ec03f00fa00340bd817d0122064c02887b300b206e401e880701ae097c41f403f80fa02440c981fb0372082406c800d02f605f40288059073e00f423787ae807b05f40bd803f0b9a00f4302403f82fa05ec020803f0b5d056e2568103932612e203ec09103820f4c1ef82f1016e144c14e829103ae06e40be81790206056c0d9885d10621f8c3e682e3039a01f20d9c15b053a0a440eb817d02f208f40d987d50f7e073c03ec64500fa175a0d9c29d0522075c0be817902f607440d986450c16175c27a807d133226443e387cb026a160c15782a882070f4c1ef82f110ca040c06a89de82b7123c3ed815b10b9040e0be817702f6216c41687df05ce074c1ae860b0bae1a9c1e3803d02061edc0a487f8857708bc28d423d85c20b943ed40fb8a3a06ca048c091053a0a540e281b90b2e0034008806f0fae124c40583d307ae0dec07d881f02fa05ec11e80190f6a014c1f58050847b0d7441240fb82ee05e40bd80d70fea047c18b80fa840b0f8c42740b587a60f5c1bf823c812b035c4054091853a0a540e28091012a0b3c05a87b5109201b4412817d02f6014c15788470072153c15d87d705ba02da05ac29d052a071404a8205109201b440f8091037205f40bb8019104a00ac1ae84a50fae13ec25080b4840b20ec14c8179052a05ec06a80e1109603e407d832d04090e2e06b838a897b009c10180f8897701242d844b1839a04d211ec04d052a0a4411e449f93c603021cfc0d9073d124e14a82910791123e24787e30faa073c17084c2891f0b8c0ad84c3039a20c21e4c23700990f1e001800109690ac61b1816a850f01cc05d4281854a0ac2093c3c9050e0a041e38407024d12060388012861b07b40e241ef861a07ba23ac071029111be11784d9055911b606f84a4833b073c0ce439988e216a422f83b707320dea226c22f09f61414156818d831a07da220c4d700d2028213fc01f025a09fa214c0e1002e0d721c0c199032a07ec0d1838082ab053c0aa41ef83de034205ec9f501790c9e291853f0485089e06e8226842f0ebc10b429f80ce0a7a065c0dd019507fe0ba81fe81a712440694111891a044203fc2fd00fd0c460e6832684af08bc0e6855683fb095c11b414388e2117209ec209089904ee01b833d01c20824188813b028604f40fe4311841200dc19e80e1052e17dc1888428873f00d41cf41ad835606b221ec471080510ce10584b8813f003c008809e8623132409f810e827700dc19e813b131507c6219842f03f611040fa8577087903be19d80ef062214dc29f899108f607c42724469841207d40f881f888cb00e40e781b083e307ec0f8819703462742077c33b01de276a0d8c22503f607dc27f8501132213dc0d8819c844b065c0cc81a3037208940ce410b82de05cc08544558916123422a40c180d20302229c1ab01891146277852a889f0dac4d4409f85ae070404f830a889b0c2c06281fb034627040fa444580d208bc214443781e2271a1f8c47107e216a2216c471086510ae0188564885300d41048588820f07e40838146883707440db4387806a08241c3440580da08c42c4438784620e1a15fc465080508ee03682be84470a441eb82950476088a1fcc1cf09610fde034855286bb01941ae438b80c600bc0ac838b052d0fd627184e4843b13ec10e40f58902058407a85ac87bb14e41ee853e87e7073c0d984fd03390876282821c87e311741f7c27508090fb629889b287bb13dc1e8c47b04390e8e01a822f0412265a082c035041204121aec03106b90e7e10484a2873b01b44d98475028d0d76252835c8727074427342d1805e0b421c5c435028d0e26117898c870f073c24e435f81c623e2125c06b04950b6603582e305b20d7a14fc2e3053d0bfe2be843c85eb038c07288fe83fb0bfc0fc41cb867a1262065c22f055a0bd40fe40af82b202cc05781cb01950e0e087813f03f10ab603482ac854f0a9c24c42bb93460aea0d4c1a909e615d21c0c643033d0df6072894886cf0cfc106816c86cb00dc17381d102b2078a1aec4fb09590d26019806309490d0e48d822f12a10bfe25e84fe85b300cc168c06300150ab611781b4848f148c29f8246827714dc4e584c70276)))) (q (q (ReplayFast.packedGroup 6 0x1143744127889603fc13c83bd00c20d2c17b83090202025c079c127078603cc2b58a1d08ce1bfc1d7869c81e704a41d785d101e61bf2094c69b09121a3a093c1270c661bc42e886fd0df21bfc1cb835303fd049e09481270e221b8403f869c82531a5436e807f0e09049e0b782d705a2164c1a984e10d221b6c05285ce812b11c421783e708e210bc22383fd055210b411482cf024e0b4c0308377012a16a414781fc824f11c4216842f045207a41fe82a9082e112c0b3817305ee0c24093827902de04a437d86970de61c0c38683af03e104a609483a707561a4a094c17505e21bfc38886f70dc205a4152812882eb1b9c34a86dd0df20b14382416f82de05d42e1412782e60bdc0b38471085a10bc11481e907fa0aa420b844b08be012c04b8263024e09ac182820d091a085421d86310dca0bac373421586261c22093c6fb0e1e1bcc381870d0e16049c1d681f186a60b420b9c16703e211c41fe82cf085a10bc11481e9088e0aa420b844b00c20e841db845f012e012c131830505b601dc04980b9042a1bec34b86df0e1615e40b9807e842b0834088863b087618c2106c71508761baa0f8c47107fa0b3c216842f04520aa40a185a907e209d41e782c082cf11c41fe80ff08be050c15f850f02cd07a613b826f0429012e138804a83c301dc16d41c58ca610ec3374173841a03640f8416181ba11ba0afc34d05ae164c2d084e102be153423e81c503c205bc084816105a20d040b982df0e6d0786246862f0dae078436241c5891a1d7432d81e10ed104ae0f4812a818f0b5c088859b0cea19242dd86250cd212bc05681dd0606031a047c2590452013c12e8417011e071436387970f2a1d7c33c816f091a015c0f3821904a61432047c31704320c7423e867f0e761e743cd825302e610e40b8808e863b16942d38a1d087205cc32381330e710c5e3b286af0e4203d43ac41c584b208a4027825d082e080c0e2807701260c5c32a81110ec50c5e08482190b92188c36586c903d21252182c3170e061b9c34a810906090c5e189847d0b4a16ac50e848505ae1c34375869d02d21bfc084811a86271c3c38a87010e2618ec1a6848d03c30bf40f043058e121a5436e80f50df10bc61a682d085d70d4c0f042d7871e119a168c48d071e104c50e8466851b05d41a7828c859f0f341cd83f0858b042403f427984f2012a160c07d05b504ae10c819b02550afe0a1839b13fd0aee1cd83b300c102560a185a909060252154c471016e0ffa151c379058d0a8617284d500cd055611c81d102aa13d214fc1b90041027e0388025013e004a0cfc039033d0a760e684ad006227a214cc02d002e129214ac0650a56264c260419f833a264c108412d8416067a006c12d00190a4e19d89dc85230064253428d8606104a029c6550cf210ec33f400d801a014a07ac26901e9010e0ee80430a0d09ae1d383a90e01098e135826704c61b8a145c28b09761792145c04700861842144c07300790a161b1829e850708bc2a2425f800a000c12ac23109b5019e033856c8247055c19a8122817f02fc2354251876a0c1c030424580e200f2120c49b017908e6032841a84470b8c15440ab81560a4c281421386520912108c1cf0a29081601384e883d706e40ad41a986f20c720bcc0df00ba005c14b41738432066c108415182e60e440a8412b8602011c0d440f5876202b420680f480ff01fc056826902f104a617e840b00fe27bc175411b84ca0ebc0b04045808a086c1ad8128816b107408d80b482270a0c1428289022604aa0f1c32d1079015e129805683c305c41cb85250265075e118896283930ebc0f0408f8922023a05ac3050169070e07089bb13aa0d540fb8313084a115a0d9c2e1039e15120bec06d096905ee150850282f31fdc0b04177845e08c448f411f867a240a083c1a7003205ea07cc1bd0036278c28a40bd81c207da05ac1e90191027601884c502b227da044c2350111026e01881cd03c502664f08134812b0954027403d807a07aa03ec03d0385012e01e804a80f700f41514079807a0efa030c03d0519013e01e8240809b11ec193404185c2072201fc20f13a100f601e8363092500f601f87c900821f5c037804d007a0182020c03f0f92010416b80411092013c16781d71016035c16883ec809f01e43eb804f101501e60208015007e1f24037809905ae00f2027c00500820b3c0eb8159009a212403d839c809b013c01fc07d109601040eb803f053205f40bb817907be0f5c148807705b6202c02680151076039442a87d7104a084c0ac82090c3a01e42e2404d908e0f5c1ef804100ee0b6c0eb8037012a202c02e84a509f601f4425880b008205f40bb8295052220ec11b811f0446013442b81b30582134c1fb407d9016211c0eb807b10761634412407b845e20ea030c0230131013e3e482d70083075c0be8179009e202c02087d700c21f24038809b0592005416e82c5039a2092030c295052201f40eb880b00821f5c0ac803f053205dc148883b00c22094109820900f61ab2030c041101608bc0d94041809e025402081d700e602d41ba83e1108e0b741b182511095013e01e80bd013a1f2441d884902fa05dc0bc8295052201844058237045e013c2ae4061837a207c03081d71076036414a8291101608dc117821d009a11644d58363057a021e0438144817b) (q (ReplayFast.packedGroup 6 0x2574116c945029a2582114c0310229087e4aa89810122239a10dc0e5051108661f1895e842b069c14884508427275423b406181ce0182106c023139901de0b5807703c5024e0e782e100da00e404941fd922207f44858919122a243c486891b041602320fec91103fa24244858919122a243c489803905c201b40e7833b0127263c049851f030a0fe20ffc06d01f7073c07d41fd92120f8c48b81f5865a010a03bc33500ed07ce070890c83e30d4426781d883db0b844c781e9899e08ea0f3c373065507960fb81e18a661404210855483bb0624251414388f2050a046c039039e0b840d0808d09d5076e11880bc839300c421b41c58462270a0dfc18f0322097a0cfc1d10105066e095808282eb038421184270b3905ce0de829c82e301b40db411185da04420b7c9db137e04b20b4c20b07950096012848082cf06740e7899307ed050e0e7814282cb254423c894a80f70ecc1dd82c680c3018403d8345063d058e16a82d300c1057e1a18151846a08c44864143841e13141b8843e827b04f400d801710f904f6454801910e504ce0328069118504ae0328069118904a646881cd1261049e00a8195032e06e40fd825e8243082c117804e823700cc173829b0471046619d8326822f0cd4142410f867a043a08ac065039a26d4204411392122484495892d029a248a088c2ef00c1042611a8154805f018c017852e820b006443c4097820a025c4664105839a074449d40f980be03e2080c399008503fe06e844081f7036408240f581ae1112044c06901110276031809c81e7037c11640ef81be087a05ac0dd016903ae06c838681d303840fa40d181ca084a057c035015d032606e8382818f036423440bf81c203ba05cc0d9027902de03681d8816b08bc0f940a980d22432053c0691231029606e822f0105026608e834a812f073c46f409580da03ea049c0390131023e239830c80ff06f40cf407d86c20cca03cc321008501de1b189a680af01a4070803908da1132029c0dd01c22472027c0650621012e03d831e8087010c23880b6808b227c44a82951131010e21682a904b211c42178229082e112c1fe8447059e015c1f4804507ce07a4021846108be025407f827904fa0184049825d05ee01dc126834b061e040404b804b009e0e44029812100f20c942a0854709c2183415986d50ece046c05385f480f30f141a986bf0f1a01fc3984053872205c402982530266086405f8593078a0d4c27085dd0d56029438f407788e210bc1fe82cf088e010c04a806105a601dc2304053891a094c099859b0b3e18341ac82b303ba07942ec404f815204cc2c9859b09c21834159807c8097023c05a866d0b821a24326812b0cb1011e1de83ee8087014c0218143077a0fc2021c05308e210bc2168229055209641fe8447059e015c025809303d20f9c1f48045082e112c15d83b308b6025c17b834706960c3c18c8101008e013c09080a9072201e408c80b9064a152c2a3876b0c1a0acc2fa87430086185205cc35706a6184a03cc0b900f102a63c587990ec617c4095873880f305c420b8391018e079c03c857301d20c941a98731015217aa063c6d50f1a17d43a187a704d2029c1a9848b0391013e08083970266164c2cc859b09c2110c306804f056601f419283c506a617a439780a50d7901f63c886c90ec201f42f7404f84e607f2023c101082e031c08c827302ca013c05181db019219dc344868b0cd616fc33e85ff075a0d4c023838f0225032620a85690ae615ac2d08117143a032416b80d1024103262dc828b01910346346865904ce0eb4203847e818f105c05c808f016a04842e086890152193205ac46705ae0f0c33e86730c8e01fc311408f8b26166c270860d056619dc32b86290b7e01f6053811a80a711c41fe82cf00a60b4c1e783f100ef20f41bd405388e210bc2168229055209641fe8447059e015c0258093016a07a41f383e9008a105c22580610742034407583b706ee025c16d807700fa06fc12e8053011e057c06340538222123402982d7071e031c2cd8a1d038a1834180828d0b7d03ae23883fd085e111c16780610286120c0fe82a881a303fc1dc814281270c240f6809301a2018402782db02c60a1a05ac42d08e210bc11482a9009607a41f383fd088e0b3c02b83e9008a048405a8061074203aa05ac47107fa10bc22382cf00ae10b415483e9008a0f9c11481e90096048417b83cf05a60fc40b3845b017202d43cf87430ece1b543d38109087603d205ac1e7022a10542b9848701e602a620580a9016a233c10181a7119504863c4875b0e6a17b4095879281d711c421783e707fa111c167805707d20114075878d0bea1e7c3cc874306a60bec02381e501520a0409080c881d711c4216842f045207a41f383fd088e0b3c02b83e9008a03ac08ac5eb0be6177c2ed82a50336102c4a140eb83ce01e42b984870ad214d417e80eb01e71ce439e8731069a011c14040eb85fa102c05482e9022a0ae40f0409588c20edc22f407985fa105202bc30704a201e40a1404588e210bc22383fd085a0aa412c8229082e112c04a83e703d20b3c093845f0286012c04b82bb07660bdc184834b020203cc08c8273009e076c02280570e0e1c5437b86eb0c721824245835304361bfc1d6815080af0b5c02b8634808b16642cd80eb0c1a105437a86070ba6) (ReplayFast.packedGroup 6 0x8ac10940618046251a02bc1a70032077a006c1df03120e7a005c023001607f402b806100fe006400d80030002033400680671109003600580610036008c0fe805700fe168c006889b115e0e8c45b40cd9106168c458407f822a2522031c039016101860768063004607f4005806101ba035c47c800d00eb22040d380cf115e01fc4a540618072008c005806100d601344a580ff12f1018603a80690072129427780610b4622140d3819d12cd018603484a509f622cc0de821112cd00360f380d100c2052406682b5001903b6031803900ae008c0fe8965129201ac05940cf80de0832059c0dd01631294226406380c60f8c0fa895e80c7015c4ad404788ba011c230405780ae018c057c023011f04540fe405780c6008c0fe8057011e018c01181fd013b08641b580df008611341908560811f018c01181fd00ae008c4ac406380c6002c00d8019010722bc2d1888080c7008c0fe8945128e01a406f85d50a62012c4a5403f8676047a005c02303fa002c072803e80970b84227400b809600e4005803f010601ac031408380160402031c1ef00ee237a026c2e103e1012e46c800b804600fc025800b00320134031888480f305ac08b81e280c7018c018806784ba01dc444404d8016012c00c8882801701340338023001601d606e894680cf0b8c041404d8016012c011804d034e25644ae80630062074c17280670a550136026889280cf13bc07689ab016604e4033404d91220b94041400b809600fc00580630062008c04e804c8017012c011800b00c60136442821512cd012e01f8023011e0134067801b01ba00ec031811b05c601d403c890302b208240b6833506720c6c194804b05ee062c26f84ef0a4203b4111812f015d01e617180790162240208dc09112c1033e01f808f009a018c06e8031013a258403180dd006202de20489910416077409640b181ba02da03cc2e304160374031803103a612740ea8079027e14a4033409d85c607c2026c08f01ba008c026408f928a00fc011894705c601d409488f9013a253a041c0630062020a005c03100c60f5427b8409096e002c29881cd02e20a8410f4083839a023c08d8083027e076203ac1e70292034403a8061056a033c006403f816200fc08ac18f03220582058c0b111a1040601188da816f05641b340b1816e02c401f8005024225ca05bc949016300fc01180b1016d00be01789f904c103be0c7818b053902c607780b105c60dac0e6828281df251c09482e306d6025411d81830a52264425840d387c6253205bc22d043d02c6002804d928e04844b5403f809a237401f80dd009a2522047c1cd011e12dc059813702721512047c4f50a52023c4f2403f807e008c026896500720b8c0e680b7023604fc0cd407983a60b8c4cc8991029e125c20889c6809b00fc026802311b600e41f180ef00f22382026c023007e034c06f83490a0a13ec0318039039a02c408a8101007201344ab4101820208ac0d78181017a255a069c0df06d60b62047c141047500fe4ad88d9004600fa026c4d7044e261201fc0df12b20dac0318031001614c40e6823b014a0f02011c113007e086c011403f809a0884011c03f0046244a026c0231186013401188a300620de40de812301aa0c7c19a890f04d22452026c03f0046243445288c5037a2474105815a807f01340f9804d0256023c01c8517059600fc48c40b185ce073c018806506ba046c2158115081207240dd82650ace069425b840f01a602c2095c12b009a2422095c04d1146013400d808f007206f402f890d01c20f5427b82111229048e00d81bd00be094c25284fb0422231a08dc0650062073415b408f809a243a038c065033d0136026812b00e601c4011808f1259026e173811b0246026a095c07101ba008c4648121125901c6011892280bb14f4290833b048501364928023809a088402e8023046a04ac00c8887009a01c4011805d0b460bd41d1896e825700e407f897280e30134038812b01ca00f2095c235009a008c02e80dd0256006446e8257027504ae06e80390256129427d80ff0712261a09dc8ff08ea221a02ec023009a0df41228948807f0b741b182928047013411a803f00e2008c04789cd00ba240a047c03904ce11ec26b405d81be00e409d8209067a0c9c278847b09be061c074403f846a023c026807100ba00fc4a7405d867a037c038803900b9023e02680710046273447c403f831600fa02ec5e1048d0136047807300ba013445788b5007a039c45b83a31135013602e808f00e608d401c80df115e08bc0b9813d0292226c104833d009a07e20b9c057115d01760478235007205cc02e80d501ba0a244a4405d837a017400d84a509f60844156894a82e7023c11a803900e6006c02e80df0baa099c23684fb037a0ab44a7403f8072099c278803e811f08d401c808f112e234400d80ff11c5023e04788af01ba09ba047c23504d600e40b9824d01aa037406b894911f200f42b781a90652023c440426b81be09ac457826f824222e2135c1cd01be00e407c4173834e05ca134c03905ce0a6c108408f86f20cac1a2806102c60ad4047800c84cf0cec1234263805600c443a425d87c6222a0f7c3e311c1023e0f78401011e0ff212cc01b1161094e0de835c84a300d447d418589f606740c289ce849b073407c423980620d740c28114846b))) (q (ReplayFast.packedGroup 6 0xe41284031825200c401a820902420e040f588e48063241408b88be8057144401381b1039e02e44804025804e06c40e78901025a017c45b4005802e009c0718855017e009c00080e3002e2154012826301c204a4015800511ca0a5c1ea8231137613dc097402b81c200c411888bb01ae02844474017808e1d240e080631292011c03187490372080c45a81ad110e00ac00b810f1225018e0238203035a1d240dc806f00c601ec076806d110200ac042890c80f70da40368417046203840a581b507b213ec27c820b135614f41aa823b0ae2282422a82f9074e0e341a688530a85018e0008951008e080c0d6806f000222ec447807b00c6246a037c965008e1d240dc8203000206b4459894712da221402f823101c200ac00b850a808f030c023806f0382031401081a3110e25240158231017227ac47f80cf11b901be0618047004e07040378021129a222c0708231005606c40e7897680df011c1858201018a068c0fd81c10132030c1b48001017a01bc0a9825b02be03f411f8781083210843bf807d0ef102f6010800104c6057c4f588d103c202f2061c00112ea011c01381c10042223c4a8802b01c203344bf4099808e00044b68965061602644a38501017208c427b88fd13ca033c46d409983f6076c4a3408581be127a023c047128a011c4af88b1010a256a048c02b02c9021602f802701c201ec118895906d2070c27c81b5037206640fd81e480f700044b140478002011c4be894d12e225a41b48231036625da023c0470002057c4a38949000225441b4804b8366252a023c001004e011c45a88bb01c208c423288b6808f011c063800112ea08c4013846512dd011e01c805f01c2012c023800110b2012c013807b02e6246a03dc001004e03c40e7897a809704c44b3404786d208c40ba81c309b614b414b808502b100f64a2890f02d62362000c00100960394144803d0122251201ec03900020394025856f06f2011c01e805903520ca41448027012e11cc09d80f70186081c04c8463045608dc13981b7023a13d41a5899100f604d41fd84aa81330ef413d809881870cd41bc8989018613ac16e84f7054606dc2688162827705542668224816b06ac0b6404b809600fe01f8944809700040728027024602d44a3804b129502d609180b5009624544bc81018416040205ac91112ce05344b5404b807202d429089ab03d9000602580011291012e09d8001128a00e40368027129602d44d5804b121904ee0008027027625144a7894700720cec03989cd11f2036c107832709e204e44a5413b800225144a78947013e0004468813b017e008447c81b9041e056a09dc0ed029e019419d813b129505560cb8155033104a6032805f112d02560e782e10129031e06e891280030004102820308e20fa4218409191b22584048890e817f00840d5847504fd0006000803f92ba25840a6890e8003000401f896f12e60534489403f8072009c01f80c712ee02fc4bc40c781c2009c0e78465045e04c4170815c807f038401c802700e6273401f832709e211ec09480c7120505ce03680e100720dac1ee821d045e12641278459135606c40a383370646113c10b82bc826303840138465045e2442000c13111b201940004131804e04c401c88e111ba238c05fc20b017e0cec094841f05fd04c609889730122244a098c1730416024419d8131122905ce013816b123100064ad800112c105760ae8918814302842144171895213c402f83f2820308bc06e8039020105b613f819482d70374117803082cb005c10e80dd094905661b489b282ab06e40d1829c81a303444974063845e018a0a7c94901be2432026c0e5009901ae03589ab0a7a11b4153844e816701a4059414381c2244a088c4a50a1614140c6405b8036016a068c01b1175010e021832f066203441bb8110828305944a7410f80d203744f182ac80b7017c4f1805a8117036c087405b80be022a014c02900b5039e0738854810301ac0a0405b80b602020a0c36b134d047e19f811e827b00544d0813c827f0b9c0aa413b80660b9c1a840f38462047a031c36b01be00b4036801702f20a64079843509f6018a017c2e703a200ba040c017010104460398111059904e60e78988826f0cfc0a1410985ce0422068c0730222058c16440b781a202da08bc231006100060708000806300c408b4121846204b2078c209024100060188433000203c2097c241036904b61048035020104ae25483d0825311ec27883f50259048e03680691221048606c8035070206e40be411f88f205ea038c23100e1046e478800b11e9045e0e681b0820b0414477410187b206e41c040ff90fe005c4564005912e005c43a4001802a0014000820b03d60e02076c881002e22ba06bc88f002e22ea069c88d002e22e2068c0050002082c0c581910c8604b2066c20b070102d627784fb07e502be06e88ec814b0d74050c4fd045102760698922801705fc005408781ba113203fc0690149019e49083e31279018e04381b480c3028405a400b801602bc033400b80fe019c030800b004607f406a806b00c501fe011807f03f9024e20484a51322061203fc00b01ca0184033809d12b5019e00580e512922514005806106be0cf4049894a80c3002c011806101ca2592030c023001601844ac8967039e25ac01c80d50676082c4c4849d09da) (q (ReplayFast.packedGroup 6 0x244068800d0225008e00a89350022008c49d8231023e24fa011c2b9015a2334485823d1275006e059890a8023006c00889348037004400a8209006a006c011803d011200142028958807b002c1048019110601ec017c00503ae00ba011c0010022249200dc015006a08240088005007a006c25280490a0a1b6400080991305006e00082591249004600880230002044c0058015041200dc0028051003601b4027800d008601ec06840438016005400280570472010c47440578016045448d4043801608e402188ea809f01b411880b50809008e011801100ce012e43f8021835a00840fd81b902c2242a011c015006e24dc036804a8023005401b8011004601b4022804b80ee24ea022c00100ae044a011c0150022008c00080151276242c170822f015624fa018c0270061008e0338113003201b40064011802224dc00a801b80c2008c4b3401591f6005405188f30002044c08280b311d9005648088fb009601f40578113031e06440c5825f002a013c48340158036005404580450142088407788f6815b24dc10d894081430284460407d800a02b405880bb00660a7c03e40bb80022332058c005022623cc11c88be815b007c03d804b0116227448880b1015a043a058c1bd0022044a056c039126d012e05788fb000a23cc036803911de002c48282310222063c0c8804a800b001406e80011215001606e890f02260374002800b1215001606e891b01ba242c06e891904620374004820b000a2452042c085008d0186493800b12d900be49a802f11b1004e02e810f00d20824030400f801e004a023c00f008d026e007813c812b003c04d408b801e2152040c00f09b901ee00785a280df07d449e4055812a053a027c0110235012607d805c808707fc02e402f809e0172011c0eb00b900460008936801f003c05e806f004624ec024833d00222504079893e8023003c03780490022008c19e80371276242c0178081119a0f8c49b804312790046037804900460cf401b800f1276004402a89368023003c0378049022602f401180d5002201ec058890a80ab02044854049926a003e007805509da26ec0244055817a008c10480350342073c007895c8093243c05e80230412035411781f8801f02f40118209000201bc06a80bf13122744007850501d207e40c4822f1211003e0d181c7004601bc19e80bd041200d400780d50022148422482ab04c2022c08682af05ba055c0568125009202ec02a8874817f008c037833d017a082401a80d509de13b429084490a7a26ec15582610216022c124831501d203241a982fb074a0e14213880d0a8502f602e893080c301840c081de80c301a403040b9845e2672037c0e500dd020e08a808280df24e403789131292008c10480d50016057c07a8069016b063c1ec402381c6008a058c00f0255008e01180af800223ca011c8fb004602bc03688fc815f23e406a88ef11e6240c054c039016d008e47688fb05ea23e44798001004624141b6823305e6240a052c0011269028e2888037097d010602e8932803b01044d680c08027007400940a1919a027600080998016044a04ac0dd028502460008022811b06f40b4805c81130004492800b12c502160198564810701a4058407d80ca0e4a03dc037032501d6479814910fd01be000892880bb000402e811311a225140058951129e2434084894a80c703bc11c405d80ba01ec4a280a90072002c06a894b00c6062c049405d80de01ec4a4894500fa01cc4a7805d01b6149c03a88f880bb01cc01c805d09de252c0e7819d01f2069c041407d829e25240058951128e0da403680391296024c0c7809480f70004491403d80da00f2037c00100de248c0058951129605040e7890d05620222037c0010139018e4a8894b02ce2432028c88f10f203ac444404b80da0952023c2e30a4614c40f48496807b017c45e4031846200ae028849b0a150096034805f114500160e7899f027100060128001128a00840d681b903f605844874001806200144a3800112a200ac48640058062009c012800501ca21540008951017e253c47c8137129500c601284530072009400280e50002009c018803d0a4e01640af806f008e23b403d8905043a06ac09384a4808f00840d68047037207ec0b0403d8002009c09488e5046201bc05a88be8063000401380a3035606540b681b90062056c06c820b12050096012803d11f200044a88945129604dc4a7403d804a00f40028001004e039c4a28951121a251c015c15f06de012a012c00100c600940af807b0055009600080630a22057c012807b81b202ba037c0d90259018e01e8005004e039c067812300c6220c48780911161018e0028027019e039c0918039008e037410e810101a61292023c001004e0014073891112362464105808d122900f6000803d128a2544468894f02be04fc4a5403d8002009c0af8133007a011c461810111c5011e013816b0206082c48c4017806a08244e14005802e00144a4800112ea009c0238073139a23fc075896e808f252401388dd02d6244a002c017004e001402388f901b601bc468809f00c622bc010894503720cf4134894a80df036c01a802700e6251404f894b067a22bc0b8832680c7234404f80ed0149011e0028017004e038c42a88d1017e027c076814f0149001600b80e1000a027c000815f004a) (ReplayFast.packedGroup 5 0x5000202f400180070012002c02a80b68017000c05e800b00a602f400380010012004c088400b817a00340bb4009800a00e40054007817a00040028003001e002400a8007014e082c00881a7110e02f400280150462029c00480070246002c4ed847b00b20462007c059002e003c094401780f6009200ac00d00d2246a008c0bd038a0012006c09d000b0034000c113017a000c0008015013e24dc036830b03f6209c49c80e1002207dc002850508b226ac29e890b014a01b41b5824f0932051c0a2844f0496072c1a68395042d005600080150076012c49840158002005400880bc802b000c000887f01fe22b402f8939004e24c4070802b005a002a008c22f12150036005800d126e004405e8017119a01cc0708015005a00dc03a401781c200cc00ac0831215004e0c7819109b500360068011800624e2006c93102fe0ae40478931001605fc15c81fd00d6021a005c03f1269001626c81b6800700340528003001a0104002800b12c622c44928935011a2582001c00d0082000c005893512c2082c067802e801b0044006805c8017002c000893500230034498400b8226002c1f1806e801b00340898011002621fc01680190035004e0068113001600e40098011013600544bd81cf00fe246a00ac00d0026004404d8113000a08c401c8015111222340e782c30125005601c80b3046200140d3816f1231004e008800d02260014009800b002a21d404b88e5020e08c416188e2802b00340898013000a018a009c011001a044c466803300262334002893b0966025c07c8071115a08844a04013919a00440068113000a24dc25980848023004400988cd006600340898003000a025c07c88ad08ea24dc1f180791279004e0088003001a044c002800b012e057c01c849d040e082c471809512f1004600681130022002c01c807b000a00940af80a900b622e2008c00d022624ec00f807b115a06f4045893703fa032c00e893d03ea2502006c00100420004006806500be01a4466808111410036000800510fe00b400689410022020407f8030802300044a082311276233409f893e801b000443f802d1276001400688cd012e0b9c01488ad044224dc02384a90172242a006c44b0002001404080ad01fe0132001c0230022005400181330002044c0488209000a00340af810311c9003600681510316005a001c0110046005401e809100f6000c0228050800700f403d80010226024401a80050006010c009891a80870004089800502a209b40d38016807b009401e8043037e0032021c001022500f6048803500020014068803d0086017c00988a68087017c455403d8002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15267 : (runProg 6 (evenMask 217) (s15267,get4 s15267 0) p15267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s15267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6288 u123 123),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u74 Z1350 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4926⟩,⟨⟨Z264,(R (R (R Z6829 u34 34) u89 89) u98 98),Z264,Z264⟩,(R u32 Z1630 32),Z3236,Z5183⟩,⟨⟨Z512,(R (R (R Z7358 u34 34) u98 98) u119 119),Z512,Z512⟩,(R u48 Z2047 48),Z3557,Z5396⟩,⟨⟨Z894,(R (R (R Z7792 u99 99) u119 119) u123 123),Z894,Z894⟩,(R Z2346 u77 77),Z3860,Z5745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6406 u83 83) u89 89),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1426 32),(R u50 Z2963 50),Z5064⟩,⟨⟨Z299,(R (R Z6933 u77 77) u83 83),Z299,Z299⟩,(R u96 Z1657 96),Z3323,Z5213⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7491 u34 34) u83 83) u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,Z2136,Z3649,Z5525⟩,⟨(R (R Z962 u17 17) u51 51),Z2401,Z3880,Z5859⟩⟩,⟨⟨⟨Z155,(R (R Z6520 u89 89) u119 119),Z155,Z155⟩,(R (R (R Z1518 u77 77) u85 85) u89 89),Z3052,Z5097⟩,⟨⟨Z357,Z7067,Z357,Z357⟩,Z1899,Z3395,Z5280⟩,⟨⟨Z637,(R (R (R Z7596 u34 34) u83 83) u98 98),Z637,Z637⟩,Z2214,Z3707,Z5580⟩,⟨(R u118 Z1140 118),(R u112 Z2437 112),Z4766,Z6038⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6596 u99 99) u123 123),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1576 32),(R (R Z3156 u117 117) u121 121),Z5144⟩,⟨⟨(R u1 Z426 1),(R (R Z7134 u34 34) u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1989,Z3460,Z5338⟩,⟨⟨Z749,(R (R (R (R Z7739 u34 34) u98 98) u99 99) u123 123),Z749,Z749⟩,(R u112 Z2280 112),Z3820,Z5689⟩,⟨(R u32 Z1212 32),(R u112 Z2487 112),Z4848,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6308 u77 77) u89 89),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1374,Z2796,Z4950⟩,⟨⟨Z276,(R (R (R Z6844 u34 34) u98 98) u119 119),Z276,Z276⟩,(R u32 Z1640 32),Z3264,Z5188⟩,⟨⟨Z531,(R (R (R Z7401 u34 34) u77 77) u98 98),Z531,Z531⟩,(R u112 Z2071 112),Z3564,Z5402⟩,⟨(R u50 Z898 50),(R u48 Z2351 48),Z3868,Z5766⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6412 u34 34) u83 83) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1452 96),Z2984,Z5069⟩,⟨⟨Z310,(R (R Z6949 u34 34) u98 98),Z310,Z310⟩,(R (R Z1788 u33 33) u51 51),Z3328,Z5242⟩,⟨⟨Z590,(R (R Z7524 u34 34) u98 98),Z590,Z590⟩,(R u74 Z2166 74),Z3663,Z5539⟩,⟨(R Z1014 u52 52),(R u48 Z2407 48),Z3884,Z5942⟩⟩,⟨⟨⟨Z161,(R (R Z6538 u34 34) u98 98),Z161,Z161⟩,(R u32 Z1523 32),(R Z3101 u123 123),Z5109⟩,⟨⟨Z378,(R (R Z7085 u34 34) u98 98),Z378,Z378⟩,(R (R Z1920 u97 97) u117 117),Z3427,Z5294⟩,⟨⟨Z679,(R (R (R Z7690 u34 34) u89 89) u98 98),Z679,Z679⟩,(R Z2238 u123 123),Z3713,Z5597⟩,⟨(R u21 Z1149 21),(R u48 Z2469 48),Z4777,(R (R Z6062 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6624 u123 123),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u32 Z1580 32),(R Z3180 u54 54),Z5151⟩,⟨⟨(R u74 Z486 74),Z7151,(R u74 Z486 74),(R u74 Z486 74)⟩,Z2001,Z3500,Z5359⟩,⟨⟨(R Z774 u77 77),(R (R Z7745 u34 34) u98 98),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2312,Z3826,Z5704⟩,⟨(R u32 Z1221 32),(R u116 (R u115 Z2663 115) 116),Z4864,(R Z6164 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6318 u77 77),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1385,(R (R Z2813 u51 51) u53 53),Z5014⟩,⟨⟨Z283,(R Z6848 u99 99),Z283,Z283⟩,(R u96 Z1646 96),(R u48 (R u32 Z3284 32) 48),Z5198⟩,⟨⟨Z539,(R (R (R Z7445 u34 34) u77 77) u98 98),Z539,Z539⟩,(R (R Z2107 u33 33) u57 57),Z3615,Z5413⟩,⟨(R u50 Z903 50),(R u48 Z2361 48),Z3872,Z5819⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6434 u83 83) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1484 21),(R (R Z2994 u114 114) u121 121),Z5076⟩,⟨⟨Z323,(R (R (R Z6992 u34 34) u98 98) u99 99),Z323,Z323⟩,(R Z1843 u52 52),Z3337,Z5259⟩,⟨⟨Z621,(R (R (R (R Z7578 u34 34) u83 83) u89 89) u98 98),Z621,Z621⟩,(R u74 Z2181 74),Z3670,Z5549⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R u48 Z2411 48),Z4744,(R Z5980 u83 83)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z6560 u34 34) u98 98),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1534 32),Z3115,Z5122⟩,⟨⟨Z403,(R (R (R Z7118 u34 34) u89 89) u98 98),Z403,Z403⟩,(R Z1948 u54 54),Z3434,Z5305⟩,⟨⟨(R Z697 u10 10),(R (R (R Z7696 u34 34) u89 89) u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2248 48),Z3756,Z5658⟩,⟨(R u21 Z1164 21),(R u112 Z2475 112),Z4791,Z6106⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6712 u123 123),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1600 96),(R u118 Z3189 118),Z5160⟩,⟨⟨(R u74 Z497 74),Z7312,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z2024 u99 99) u119 119),Z3506,Z5374⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7751 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2319,Z3830,Z5720⟩,⟨Z1255,(R u116 Z2674 116),Z4887,(R Z6244 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6344 u77 77) u123 123),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1418 32),(R u50 Z2957 50),Z5057⟩,⟨⟨Z294,(R Z6919 u83 83),Z294,Z294⟩,(R u96 Z1653 96),(R u112 (R u96 Z3310 96) 112),Z5203⟩,⟨⟨Z545,(R (R (R (R Z7451 u34 34) u77 77) u98 98) u123 123),Z545,Z545⟩,Z2122,Z3619,Z5459⟩,⟨(R (R Z934 u81 81) u114 114),(R u112 Z2375 112),Z3876,Z5848⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6448 u83 83),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1514 u85 85) u89 89),Z3009,Z5086⟩,⟨⟨(R Z351 u67 67),(R (R (R Z6999 u34 34) u98 98) u123 123),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1871,Z3385,Z5266⟩,⟨⟨Z631,(R (R (R Z7590 u34 34) u83 83) u98 98),Z631,Z631⟩,Z2198,Z3701,Z5570⟩,⟨Z1095,(R u112 Z2431 112),Z4761,(R Z6014 u119 119)⟩⟩,⟨⟨⟨Z194,(R (R Z6567 u34 34) u98 98),Z194,Z194⟩,(R u96 Z1556 96),(R (R Z3131 u53 53) u57 57),Z5136⟩,⟨⟨(R u1 Z420 1),(R (R (R Z7128 u34 34) u98 98) u99 99),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u118 Z1970 118),Z3449,Z5328⟩,⟨⟨Z735,(R (R (R Z7733 u34 34) u98 98) u99 99),Z735,Z735⟩,(R u48 Z2259 48),Z3761,Z5680⟩,⟨(R (R Z1198 u85 85) u119 119),(R u112 Z2482 112),Z4822,(R (R Z6132 u34 34) u98 98)⟩⟩,⟨⟨⟨Z258,(R (R Z6769 u34 34) u98 98),Z258,Z258⟩,(R u96 Z1607 96),Z3222,Z5172⟩,⟨⟨(R u74 Z506 74),(R (R (R Z7343 u34 34) u89 89) u98 98),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u48 Z2032 48),Z3522,Z5390⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R (R Z7764 u34 34) u98 98) u119 119) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2338,Z3854,Z5733⟩,⟨(R (R Z1280 u17 17) u57 57),(R u118 Z2776 118),Z4904,Z6262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6298 u77 77) u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u74 Z1353 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4932⟩,⟨⟨Z265,(R (R (R Z6839 u34 34) u98 98) u99 99),Z265,Z265⟩,(R u32 Z1636 32),Z3253,Z5184⟩,⟨⟨Z518,(R (R (R Z7360 u34 34) u98 98) u123 123),Z518,Z518⟩,(R u48 Z2048 48),Z3559,Z5397⟩,⟨⟨Z895,(R (R Z7793 u99 99) u119 119),Z895,Z895⟩,(R Z2347 u77 77),Z3861,Z5746⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6408 u83 83) u89 89),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u32 Z1430 32),(R u50 Z2964 50),Z5066⟩,⟨⟨Z300,(R (R (R Z6936 u34 34) u77 77) u98 98),Z300,Z300⟩,(R u96 Z1658 96),Z3325,Z5217⟩,⟨⟨(R Z564 u67 67),(R (R (R Z7512 u34 34) u89 89) u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,Z2142,Z3651,Z5534⟩,⟨Z989,(R u48 Z2404 48),Z3881,Z5865⟩⟩,⟨⟨⟨Z158,(R (R Z6526 u89 89) u123 123),Z158,Z158⟩,(R u32 Z1520 32),Z3075,Z5100⟩,⟨⟨Z359,(R (R (R Z7072 u34 34) u77 77) u98 98),Z359,Z359⟩,Z1901,Z3397,Z5288⟩,⟨⟨Z638,(R (R (R Z7601 u83 83) u99 99) u119 119),Z638,Z638⟩,Z2219,Z3708,Z5582⟩,⟨(R u118 Z1141 118),(R u48 Z2456 48),Z4768,Z6040⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6600 u99 99),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1577 32),(R (R Z3157 u117 117) u121 121),Z5145⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z7135 u34 34) u98 98) u123 123),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1990,Z3462,Z5339⟩,⟨⟨Z770,(R (R (R Z7740 u34 34) u98 98) u99 99),Z770,Z770⟩,Z2295,Z3821,Z5691⟩,⟨(R u32 Z1215 32),(R u50 (R u49 Z2531 49) 50),Z4854,(R Z6154 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z6310 u34 34) u77 77) u98 98),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1375,Z2797,Z4971⟩,⟨⟨Z277,(R (R Z6845 u34 34) u98 98),Z277,Z277⟩,(R u32 Z1642 32),(R u48 (R u32 Z3274 32) 48),Z5189⟩,⟨⟨Z533,(R (R (R (R Z7413 u34 34) u77 77) u83 83) u98 98),Z533,Z533⟩,(R u112 Z2074 112),Z3572,Z5404⟩,⟨(R u50 Z899 50),(R u48 Z2352 48),Z3869,Z5772⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6416 u83 83) u99 99),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1466,Z2985,Z5070⟩,⟨⟨Z315,Z6958,Z315,Z315⟩,(R (R Z1789 u33 33) u51 51),Z3331,Z5248⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7527 u34 34) u98 98) u119 119),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u74 Z2169 74),Z3665,Z5540⟩,⟨(R u116 Z1031 116),(R u48 Z2408 48),Z3885,Z5954⟩⟩,⟨⟨⟨Z184,(R (R Z6542 u34 34) u98 98),Z184,Z184⟩,(R u32 Z1531 32),Z3105,Z5111⟩,⟨⟨Z379,(R Z7091 u119 119),Z379,Z379⟩,(R (R Z1922 u97 97) u117 117),Z3428,Z5296⟩,⟨⟨Z680,(R (R (R (R Z7693 u34 34) u89 89) u98 98) u119 119),Z680,Z680⟩,(R (R Z2240 u99 99) u123 123),Z3715,Z5603⟩,⟨Z1154,(R u48 Z2471 48),Z4779,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6628,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1581 32),Z3181,Z5153⟩,⟨⟨(R u74 Z488 74),(R Z7169 u119 119),(R u74 Z488 74),(R u74 Z488 74)⟩,Z2002,Z3501,Z5361⟩,⟨⟨Z775,(R (R (R Z7746 u34 34) u98 98) u123 123),Z775,Z775⟩,Z2313,Z3827,Z5706⟩,⟨(R u96 Z1229 96),(R u116 (R u115 Z2664 115) 116),Z4866,Z6168⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R Z6320 u77 77),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R (R Z1407 u83 83) u89 89),(R Z2865 u52 52),Z5019⟩,⟨⟨Z289,(R (R Z6852 u99 99) u119 119),Z289,Z289⟩,(R u96 Z1647 96),(R u112 (R u96 Z3300 96) 112),Z5200⟩,⟨⟨Z541,(R (R (R Z7446 u34 34) u77 77) u98 98),Z541,Z541⟩,(R (R Z2108 u33 33) u57 57),Z3616,Z5414⟩,⟨Z920,(R u48 Z2362 48),Z3873,Z5833⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6436 u83 83) u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1485,(R (R Z2997 u114 114) u121 121),Z5080⟩,⟨⟨Z326,(R (R Z6993 u34 34) u98 98),Z326,Z326⟩,(R (R Z1844 u34 34) u52 52),Z3339,Z5263⟩,⟨⟨Z622,(R (R (R Z7579 u83 83) u89 89) u99 99),Z622,Z622⟩,(R Z2183 u98 98),Z3672,Z5561⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u112 Z2428 112),Z4751,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6561 u34 34) u98 98) u123 123),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1535 32),Z3121,Z5128⟩,⟨⟨Z405,(R (R Z7119 u89 89) u99 99),Z405,Z405⟩,(R u118 Z1953 118),Z3437,Z5306⟩,⟨⟨(R u74 Z715 74),(R (R Z7697 u89 89) u99 99),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u48 Z2253 48),Z3758,Z5659⟩,⟨Z1167,(R u112 Z2476 112),Z4795,(R Z6112 u77 77)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6721 u34 34) u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1601 96),(R u118 Z3193 118),Z5165⟩,⟨⟨(R u74 Z498 74),(R (R (R Z7322 u34 34) u83 83) u98 98),(R u74 Z498 74),(R u74 Z498 74)⟩,(R Z2027 u119 119),Z3515,Z5376⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7752 u34 34) u98 98) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2327,Z3831,Z5727⟩,⟨(R Z1275 u17 17),(R u116 (R Z2680 u114 114) 116),Z4892,(R Z6250 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6346 u77 77),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1419 32),Z2958,Z5058⟩,⟨⟨Z295,(R (R Z6922 u34 34) u98 98),Z295,Z295⟩,(R u96 Z1654 96),Z3319,Z5204⟩,⟨⟨Z548,(R (R (R Z7452 u34 34) u77 77) u98 98),Z548,Z548⟩,(R (R Z2133 u97 97) u121 121),Z3620,Z5505⟩,⟨Z941,(R u112 Z2376 112),Z3877,Z5849⟩⟩,⟨⟨⟨Z141,(R (R (R Z6494 u34 34) u89 89) u98 98),Z141,Z141⟩,(R (R Z1515 u77 77) u89 89),Z3018,Z5087⟩,⟨⟨(R Z352 u67 67),(R (R Z7000 u34 34) u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1894 u33 33) u53 53),Z3388,Z5267⟩,⟨⟨Z632,(R (R (R (R Z7593 u34 34) u83 83) u98 98) u119 119),Z632,Z632⟩,Z2203,Z3703,Z5571⟩,⟨(R u21 Z1100 21),(R u112 Z2432 112),Z4762,(R Z6022 u123 123)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6570 u99 99),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1559 96),Z3147,Z5137⟩,⟨⟨(R u1 Z421 1),(R (R Z7129 u34 34) u98 98),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1972 u98 98),Z3451,Z5330⟩,⟨⟨Z737,(R (R (R Z7734 u34 34) u98 98) u99 99),Z737,Z737⟩,(R u48 Z2260 48),Z3762,Z5685⟩,⟨Z1201,(R u112 Z2483 112),Z4824,(R Z6134 u99 99)⟩⟩,⟨⟨⟨Z260,(R (R (R Z6783 u34 34) u77 77) u98 98),Z260,Z260⟩,(R u96 Z1608 96),Z3223,Z5173⟩,⟨⟨(R u74 Z507 74),(R (R (R Z7353 u34 34) u98 98) u99 99),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u48 Z2035 48),Z3524,Z5391⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7765 u34 34) u98 98) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2343 u77 77),Z3855,Z5742⟩,⟨Z1307,(R u118 Z2780 118),Z4910,(R Z6280 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6300 u77 77) u83 83),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1355 u89 89),(R u118 (R Z2786 u114 114) 118),Z4940⟩,⟨⟨Z266,(R (R Z6840 u34 34) u98 98),Z266,Z266⟩,(R u32 Z1638 32),(R Z3260 u123 123),Z5185⟩,⟨⟨Z519,(R (R Z7361 u34 34) u98 98),Z519,Z519⟩,(R u48 Z2050 48),Z3560,Z5399⟩,⟨⟨(R u50 Z896 50),(R Z7815 u123 123),(R u50 Z896 50),(R u50 Z896 50)⟩,(R u48 Z2349 48),Z3862,Z5749⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z6410 u34 34) u83 83) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1431 32),Z2965,Z5067⟩,⟨⟨Z308,(R Z6939 u77 77),Z308,Z308⟩,Z1770,Z3326,Z5224⟩,⟨⟨Z565,(R (R (R Z7522 u34 34) u98 98) u99 99),Z565,Z565⟩,(R Z2159 u10 10),Z3658,Z5537⟩,⟨Z991,(R u48 Z2405 48),Z3882,Z5870⟩⟩,⟨⟨⟨Z159,(R Z6532 u89 89),Z159,Z159⟩,(R u32 Z1521 32),(R Z3078 u52 52),Z5107⟩,⟨⟨Z360,(R Z7075 u77 77),Z360,Z360⟩,Z1906,Z3399,Z5291⟩,⟨⟨Z643,(R (R (R (R Z7688 u34 34) u89 89) u98 98) u99 99),Z643,Z643⟩,Z2228,Z3710,Z5583⟩,⟨(R Z1142 u85 85),(R u48 Z2457 48),Z4772,(R Z6042 u77 77)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6614 u119 119),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1578 32),Z3158,Z5146⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7136 u34 34) u98 98),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1993,Z3465,Z5353⟩,⟨⟨(R Z771 u77 77),(R (R Z7741 u34 34) u98 98),(R Z771 u77 77),(R Z771 u77 77)⟩,Z2305,Z3823,Z5692⟩,⟨(R u32 Z1218 32),(R u116 (R u115 Z2659 115) 116),Z4861,(R Z6156 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6311 u34 34) u77 77) u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1376,Z2807,Z5001⟩,⟨⟨Z281,(R (R (R Z6846 u34 34) u98 98) u123 123),Z281,Z281⟩,(R u96 Z1643 96),(R u48 (R u32 Z3280 32) 48),Z5192⟩,⟨⟨Z536,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),Z536,Z536⟩,(R u112 Z2076 112),Z3575,Z5406⟩,⟨(R u50 Z901 50),(R u48 Z2359 48),Z3870,Z5784⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6418 u83 83),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1476,Z2991,Z5071⟩,⟨⟨Z320,(R (R (R Z6961 u34 34) u83 83) u98 98),Z320,Z320⟩,(R (R Z1791 u33 33) u51 51),Z3333,Z5249⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7529 u34 34) u98 98) u123 123),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u74 Z2172 74),Z3666,Z5541⟩,⟨(R Z1036 u83 83),(R u48 Z2409 48),Z3886,Z5956⟩⟩,⟨⟨⟨Z185,(R (R (R Z6556 u34 34) u98 98) u119 119),Z185,Z185⟩,(R u32 Z1532 32),Z3108,Z5113⟩,⟨⟨Z386,(R (R (R Z7097 u34 34) u83 83) u98 98),Z386,Z386⟩,(R (R Z1923 u97 97) u117 117),Z3430,Z5303⟩,⟨⟨Z681,(R (R (R Z7694 u34 34) u89 89) u98 98),Z681,Z681⟩,(R u48 Z2243 48),Z3716,Z5649⟩,⟨(R u21 Z1160 21),(R u112 Z2472 112),Z4787,(R Z6086 u119 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z6696 u119 119) u123 123),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R u32 Z1582 32),(R Z3182 u54 54),Z5155⟩,⟨⟨(R u74 Z489 74),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u74 Z489 74),(R u74 Z489 74)⟩,Z2007,Z3503,Z5362⟩,⟨⟨Z777,(R (R Z7747 u34 34) u98 98),Z777,Z777⟩,Z2314,Z3828,Z5707⟩,⟨(R u96 Z1241 96),(R u116 Z2671 116),Z4881,(R Z6234 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6336 u77 77) u119 119),Z35,Z35⟩,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R Z2866 u52 52) u54 54),Z5052⟩,⟨⟨Z292,Z6885,Z292,Z292⟩,(R u96 Z1650 96),(R u112 (R u96 Z3306 96) 112),Z5201⟩,⟨⟨Z542,(R (R (R (R Z7449 u34 34) u77 77) u98 98) u119 119),Z542,Z542⟩,(R (R Z2109 u33 33) u57 57),Z3617,Z5417⟩,⟨(R (R Z932 u81 81) u114 114),(R u48 Z2363 48),Z3874,Z5839⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6442 u83 83) u123 123),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1486 21),(R Z2998 u114 114),Z5081⟩,⟨⟨(R Z347 u67 67),(R (R Z6994 u34 34) u98 98),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u116 Z1863 116),Z3341,Z5264⟩,⟨⟨Z628,(R (R (R (R Z7588 u34 34) u83 83) u98 98) u99 99),Z628,Z628⟩,Z2189,Z3680,Z5564⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R u112 Z2429 112),Z4756,(R (R Z5990 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z6564 u34 34) u98 98) u123 123),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1546 96),(R (R Z3127 u53 53) u57 57),Z5131⟩,⟨⟨Z406,(R Z7120 u89 89),Z406,Z406⟩,(R u118 Z1958 118),Z3446,Z5308⟩,⟨⟨(R Z721 u77 77),(R (R (R Z7701 u89 89) u99 99) u119 119),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u48 Z2254 48),Z3759,Z5661⟩,⟨(R (R Z1195 u83 83) u85 85),(R u112 Z2479 112),Z4802,(R Z6118 u83 83)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z6738 u34 34) u98 98),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R u96 Z1602 96),Z3207,Z5166⟩,⟨⟨(R u74 Z500 74),(R Z7324 u83 83),(R u74 Z500 74),(R u74 Z500 74)⟩,(R (R Z2028 u99 99) u119 119),Z3519,Z5378⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7753 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2333,Z3832,Z5730⟩,⟨(R (R Z1278 u17 17) u57 57),(R u118 Z2774 118),Z4899,(R (R Z6254 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6348 u77 77),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1420 32),Z2959,Z5061⟩,⟨⟨Z297,Z6924,Z297,Z297⟩,(R u96 Z1655 96),Z3320,Z5206⟩,⟨⟨(R Z559 u67 67),(R (R Z7472 u77 77) u123 123),(R Z559 u67 67),(R Z559 u67 67)⟩,(R (R Z2134 u97 97) u121 121),Z3644,Z5521⟩,⟨(R (R Z959 u17 17) u51 51),(R u112 Z2385 112),Z3878,Z5852⟩⟩,⟨⟨⟨Z152,(R (R (R Z6496 u34 34) u89 89) u98 98),Z152,Z152⟩,(R (R Z1516 u77 77) u85 85),(R (R Z3023 u51 51) u57 57),Z5091⟩,⟨⟨Z354,(R Z7001 u99 99),Z354,Z354⟩,(R (R Z1896 u33 33) u53 53),Z3393,Z5273⟩,⟨⟨Z633,(R (R (R Z7594 u34 34) u83 83) u98 98),Z633,Z633⟩,Z2204,Z3704,Z5575⟩,⟨(R u21 Z1101 21),(R u112 Z2433 112),Z4763,Z6026⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6586 u99 99) u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1572,(R (R Z3152 u117 117) u121 121),Z5139⟩,⟨⟨(R u1 Z423 1),(R (R Z7130 u34 34) u98 98),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1977,Z3452,Z5333⟩,⟨⟨Z740,(R (R (R (R Z7737 u34 34) u98 98) u99 99) u119 119),Z740,Z740⟩,(R u48 Z2261 48),Z3763,Z5686⟩,⟨(R u32 Z1206 32),(R u112 Z2484 112),Z4839,(R Z6136 u99 99)⟩⟩,⟨⟨⟨Z262,(R (R Z6796 u34 34) u98 98),Z262,Z262⟩,(R u32 Z1628 32),Z3234,Z5174⟩,⟨⟨(R u74 Z508 74),(R (R Z7354 u34 34) u98 98),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u48 Z2038 48),Z3525,Z5393⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7767 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2344 u77 77),Z3857,Z5743⟩,⟨Z1316,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4916,Z6284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6306 u77 77) u89 89),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1360,Z2795,Z4948⟩,⟨⟨Z267,(R (R Z6841 u34 34) u98 98),Z267,Z267⟩,(R u32 Z1639 32),(R (R Z3262 u119 119) u123 123),Z5186⟩,⟨⟨Z529,Z7376,Z529,Z529⟩,(R u112 Z2058 112),Z3561,Z5401⟩,⟨⟨Z897,(R (R Z7828 u119 119) u123 123),Z897,Z897⟩,(R u48 Z2350 48),Z3863,Z5751⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z6411 u34 34) u83 83) u98 98),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1432 32),(R u50 Z2966 50),Z5068⟩,⟨⟨Z309,(R Z6945 u77 77),Z309,Z309⟩,Z1783,Z3327,Z5227⟩,⟨⟨(R Z588 u10 10),(R (R Z7523 u34 34) u98 98),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z2162 u10 10) u34 34),Z3660,Z5538⟩,⟨Z992,(R u48 Z2406 48),Z3883,Z5871⟩⟩,⟨⟨⟨Z160,(R (R (R Z6534 u34 34) u98 98) u99 99),Z160,Z160⟩,(R u32 Z1522 32),(R u116 Z3092 116),Z5108⟩,⟨⟨Z377,(R (R Z7078 u77 77) u119 119),Z377,Z377⟩,(R (R Z1918 u97 97) u117 117),Z3424,Z5292⟩,⟨⟨Z644,(R (R (R Z7689 u34 34) u89 89) u98 98),Z644,Z644⟩,(R (R Z2236 u99 99) u123 123),Z3712,Z5586⟩,⟨Z1148,(R u48 Z2460 48),Z4773,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6616 u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1579 32),(R Z3179 u54 54),Z5147⟩,⟨⟨(R u65 Z447 65),(R (R Z7141 u99 99) u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1996,Z3467,Z5356⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7744 u34 34) u98 98) u119 119),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2311,Z3825,Z5703⟩,⟨(R u32 Z1219 32),(R u116 (R u115 Z2662 115) 116),Z4863,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6316 u77 77) u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1380,(R (R Z2810 u51 51) u53 53),Z5007⟩,⟨⟨Z282,(R (R Z6847 u34 34) u98 98),Z282,Z282⟩,(R u96 Z1645 96),(R u48 (R u32 Z3283 32) 48),Z5194⟩,⟨⟨Z538,(R (R (R (R Z7444 u34 34) u77 77) u98 98) u99 99),Z538,Z538⟩,Z2083,Z3613,Z5407⟩,⟨(R u50 Z902 50),(R u48 Z2360 48),Z3871,Z5785⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6420 u83 83),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1483 21),(R (R Z2993 u114 114) u121 121),Z5072⟩,⟨⟨Z322,(R (R (R Z6982 u34 34) u89 89) u98 98),Z322,Z322⟩,Z1818,Z3335,Z5251⟩,⟨⟨Z616,(R (R Z7530 u34 34) u98 98),Z616,Z616⟩,(R u74 Z2178 74),Z3668,Z5547⟩,⟨(R u21 (R Z1063 u17 17) 21),(R u48 Z2410 48),Z4739,(R Z5970 u77 77)⟩⟩,⟨⟨⟨Z187,(R (R Z6558 u34 34) u98 98),Z187,Z187⟩,(R u32 Z1533 32),Z3109,Z5114⟩,⟨⟨Z392,(R (R Z7103 u83 83) u119 119),Z392,Z392⟩,Z1924,Z3433,Z5304⟩,⟨⟨(R Z694 u10 10),(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2247 48),Z3733,Z5655⟩,⟨(R u21 Z1161 21),(R u112 Z2474 112),Z4789,Z6098⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6700 u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1599 96),(R Z3184 u54 54),Z5156⟩,⟨⟨(R u74 Z491 74),(R (R Z7310 u34 34) u98 98),(R u74 Z491 74),(R u74 Z491 74)⟩,Z2018,Z3505,Z5368⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7750 u34 34) u98 98) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2315,Z3829,Z5712⟩,⟨(R u96 Z1247 96),(R u116 Z2672 116),Z4885,(R Z6242 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6340 u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1409 u89 89) u123 123),Z2946,Z5053⟩,⟨⟨Z293,(R (R Z6891 u34 34) u98 98),Z293,Z293⟩,(R u96 Z1651 96),(R u112 (R u96 Z3309 96) 112),Z5202⟩,⟨⟨Z544,(R (R (R Z7450 u34 34) u77 77) u98 98),Z544,Z544⟩,Z2110,Z3618,Z5455⟩,⟨(R (R Z933 u81 81) u114 114),(R u48 Z2364 48),Z3875,Z5841⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6444 u83 83) u123 123),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1513 u77 77) u85 85) u89 89),Z3006,Z5083⟩,⟨⟨(R Z348 u67 67),(R (R (R Z6997 u34 34) u98 98) u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1866 u98 98) u99 99),Z3384,Z5265⟩,⟨⟨Z630,(R (R (R Z7589 u34 34) u83 83) u98 98),Z630,Z630⟩,Z2191,Z3699,Z5565⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R u112 Z2430 112),Z4757,Z5998⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6566 u34 34) u98 98),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1547 96),(R (R Z3130 u53 53) u57 57),Z5134⟩,⟨⟨(R u1 Z417 1),(R (R Z7124 u89 89) u119 119),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u118 Z1960 118),Z3447,Z5309⟩,⟨⟨Z724,(R (R Z7708 u89 89) u119 119),Z724,Z724⟩,(R u48 Z2255 48),Z3760,Z5671⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u112 Z2480 112),Z4818,(R (R Z6130 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R Z6766 u83 83),Z247,Z247⟩,(R u96 Z1605 96),Z3211,Z5168⟩,⟨⟨(R u74 Z501 74),(R Z7331 u83 83),(R u74 Z501 74),(R u74 Z501 74)⟩,Z2030,Z3521,Z5380⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7763 u34 34) u98 98) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2335,Z3852,Z5731⟩,⟨(R (R Z1279 u17 17) u57 57),(R u118 Z2775 118),Z4900,(R (R Z6256 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6362 u34 34) u98 98),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u32 Z1425 32),(R u50 Z2960 50),Z5062⟩,⟨⟨Z298,(R Z6928 u119 119),Z298,Z298⟩,(R u96 Z1656 96),Z3321,Z5211⟩,⟨⟨(R Z560 u67 67),(R (R Z7488 u77 77) u123 123),(R Z560 u67 67),(R Z560 u67 67)⟩,(R (R Z2135 u97 97) u121 121),Z3645,Z5522⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2389 112),Z3879,Z5858⟩⟩,⟨⟨⟨Z153,(R (R Z6518 u89 89) u119 119),Z153,Z153⟩,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z3025 u51 51) u57 57),Z5093⟩,⟨⟨Z356,(R (R Z7058 u34 34) u98 98),Z356,Z356⟩,(R (R Z1897 u33 33) u53 53),Z3394,Z5275⟩,⟨⟨Z634,(R (R (R (R Z7595 u34 34) u83 83) u98 98) u123 123),Z634,Z634⟩,Z2209,Z3706,Z5577⟩,⟨(R u118 Z1137 118),(R u112 Z2435 112),Z4764,Z6030⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R Z6588 u99 99) u119 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u32 Z1575 32),(R (R Z3153 u117 117) u121 121),Z5143⟩,⟨⟨(R u1 Z424 1),(R (R (R Z7133 u34 34) u98 98) u119 119),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1984,Z3456,Z5334⟩,⟨⟨Z744,(R (R (R Z7738 u34 34) u98 98) u99 99),Z744,Z744⟩,(R u112 Z2269 112),Z3764,Z5687⟩,⟨(R u32 Z1210 32),(R u112 Z2485 112),Z4847,Z6138⟩⟩,⟨⟨⟨Z263,(R (R (R Z6808 u34 34) u83 83) u98 98),Z263,Z263⟩,(R u32 Z1629 32),Z3235,Z5177⟩,⟨⟨(R u74 Z511 74),(R (R Z7355 u34 34) u98 98),(R u74 Z511 74),(R u74 Z511 74)⟩,(R u48 Z2045 48),Z3555,Z5395⟩,⟨⟨Z883,(R (R (R Z7768 u34 34) u98 98) u123 123),Z883,Z883⟩,(R Z2345 u77 77),Z3859,Z5744⟩,⟨(R Z1330 u10 10),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4917,(R Z6286 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15267 ok15267)
